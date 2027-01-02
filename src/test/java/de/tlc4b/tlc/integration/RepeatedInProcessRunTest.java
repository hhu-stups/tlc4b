package de.tlc4b.tlc.integration;

import de.tlc4b.TLC4B;
import de.tlc4b.TLC4BGlobals;
import de.tlc4b.TLC4BOption;
import de.tlc4b.tlc.TLCResults;

import org.junit.Test;

import tlc2.TLCGlobals;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

public class RepeatedInProcessRunTest {

	@Test
	public void testDifferentMachinesInSameJVM() throws Exception {
		// running TLC for several different machines in the same JVM (as ProB2-UI does) must not
        // reuse stale definition locations stored in TLC's static UniqueString intern table.
		String[] machines = {
			"./src/test/resources/basics/Minus.mch",
			"./src/test/resources/basics/NumbersTest.mch",
			"./src/test/resources/basics/SetsTest.mch",
		};
		for (String machine : machines) {
			// TLC names its metadir after the current time (seconds), avoid a collision between runs
			Thread.sleep(1100);
			TLC4BGlobals.resetGlobals();
			TLCResults results = TLC4B.run(new String[] { machine, TLC4BOption.NOTRACE.cliArg() });
			assertNotNull(machine, results);
			assertEquals(machine, TLCResults.TLCResult.NoError, results.getTLCResult());
		}
	}

	@Test
	public void testCoverageIsOnlyUsedInOneRun() throws Exception {
		// without LTL formulas: liveness checking is not reliable for repeated runs in the same JVM before TLA Tools 1.8.0
		String machine = "./src/test/resources/basics/ELSEIF.mch";

		Thread.sleep(1100); // see above
		TLC4B.run(new String[] { machine, TLC4BOption.COVERAGE.cliArg() });
		assertTrue(TLCGlobals.isCoverageEnabled());
		assertFalse(TLCGlobals.warn);

		Thread.sleep(1100);
		TLC4B.run(new String[] { machine });
		assertFalse(TLCGlobals.isCoverageEnabled());
		assertTrue(TLCGlobals.warn);
	}
}
