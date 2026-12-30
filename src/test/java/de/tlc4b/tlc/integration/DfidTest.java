package de.tlc4b.tlc.integration;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

import de.tlc4b.TLC4B;
import de.tlc4b.TLC4BOption;
import de.tlc4b.exceptions.TLC4BIOException;
import de.tlc4b.tlc.TLCResults;
import de.tlc4b.tlc.TLCResults.TLCResult;

import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertThrows;
import static org.junit.Assert.assertTrue;

public class DfidTest {
	private static final String DIR = "./src/test/resources/dfid/";

	@Rule
	public final TemporaryFolder outputDir = new TemporaryFolder();

	/** Run TLC4B in this JVM, with a fresh output directory for each run. */
	private TLCResults run(String machine, String... options) throws Exception {
		// TLC names its metadir after the current time (seconds), avoid a collision between runs
		Thread.sleep(1100);
		List<String> args = new ArrayList<>();
		args.add(DIR + machine);
		args.add(TLC4BOption.NOTRACE.cliArg());
		args.add(TLC4BOption.OUTPUT.cliArg());
		args.add(outputDir.newFolder().getPath());
		args.addAll(Arrays.asList(options));
		return TLC4B.run(args.toArray(new String[0]));
	}

	private TLCResults runDfid(String machine, int depth) throws Exception {
		return run(machine, TLC4BOption.DFID.cliArg(), Integer.toString(depth));
	}

	@Test(timeout = 60000)
	public void testRepeatedRunsInSameJVM() throws Exception {
		// TLC's static DFID level must be reset, otherwise the second run does not terminate
		for (int i = 0; i < 3; i++) {
			TLCResults results = runDfid("Branching.mch", 100);
			assertEquals(TLCResult.NoError, results.getTLCResult());
			assertEquals(217, results.getNumberOfDistinctStates());
		}
	}

	@Test
	public void testDepthLimitReached() throws Exception {
		for (int depth : new int[] { 0, 1, 5 }) {
			TLCResults results = runDfid("Counter.mch", depth);
			assertEquals(TLCResult.DepthLimitReached, results.getTLCResult());
			assertEquals(Math.max(depth, 1), results.getNumberOfDistinctStates());
		}
	}

	@Test
	public void testErrorWithinDepthLimit() throws Exception {
		assertEquals(TLCResult.Deadlock, runDfid("Counter.mch", 20).getTLCResult());
	}

	@Test
	public void testMultipleWorkersAreRejected() throws Exception {
		assertThrows(TLC4BIOException.class, () -> run("Counter.mch",
			TLC4BOption.DFID.cliArg(), "20", TLC4BOption.WORKERS.cliArg(), "2"));
		assertEquals(TLCResult.Deadlock, run("Counter.mch",
			TLC4BOption.DFID.cliArg(), "20", TLC4BOption.WORKERS.cliArg(), "1").getTLCResult());
	}

	@Test
	public void testSafetyLTLFormula() throws Exception {
		// TLC checks these formulas as invariants, which is possible with DFID
		assertEquals(TLCResult.TemporalPropertyViolation, run("Counter.mch",
			TLC4BOption.DFID.cliArg(), "20", TLC4BOption.LTLFORMULA.cliArg(), "G {x < 7}").getTLCResult());
	}

	@Test
	public void testLivenessLTLFormulaIsReported() throws Exception {
		TLCResults results = run("Counter.mch",
			TLC4BOption.DFID.cliArg(), "20", TLC4BOption.LTLFORMULA.cliArg(), "F {x = 7}");
		assertEquals(TLCResult.TLCError, results.getTLCResult());
		assertTrue(results.getTLCErrorMessage(), results.getTLCErrorMessage().contains("liveness"));
	}

	@Test
	public void testInvalidDepthIsRejected() {
		for (String depth : new String[] { "-3", "abc", "99999999999" }) {
			assertThrows(depth, TLC4BIOException.class, () -> run("Counter.mch", TLC4BOption.DFID.cliArg(), depth));
		}
	}

	@Test
	public void testSameStatisticsAsBreadthFirstSearch() throws Exception {
		for (String machine : new String[] { "Branching.mch", "MultipleInit.mch", "Counter.mch" }) {
			TLCResults bfs = run(machine, TLC4BOption.NODEAD.cliArg());
			TLCResults dfid = run(machine, TLC4BOption.NODEAD.cliArg(), TLC4BOption.DFID.cliArg(), "100");
			assertEquals(machine, TLCResult.NoError, bfs.getTLCResult());
			assertEquals(machine, TLCResult.NoError, dfid.getTLCResult());
			assertEquals(machine, bfs.getNumberOfDistinctStates(), dfid.getNumberOfDistinctStates());
			assertEquals(machine, bfs.getNumberOfTransitions(), dfid.getNumberOfTransitions());
		}
	}

	@Test
	public void testStatisticsAtDepthLimit() throws Exception {
		TLCResults results = runDfid("Counter.mch", 5);
		assertEquals(5, results.getNumberOfDistinctStates());
		assertEquals(5, results.getNumberOfTransitions());
	}
}
