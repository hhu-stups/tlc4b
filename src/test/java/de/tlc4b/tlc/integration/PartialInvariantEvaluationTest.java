package de.tlc4b.tlc.integration;

import java.io.File;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;

import de.tlc4b.TLC4B;
import de.tlc4b.TLC4BGlobals;
import de.tlc4b.TLC4BOption;
import de.tlc4b.tlc.TLCResults.TLCResult;

import org.junit.After;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

import static org.junit.Assert.assertEquals;

public class PartialInvariantEvaluationTest {
	@Rule
	public final TemporaryFolder folder = new TemporaryFolder();

	@After
	public void resetOptions() {
		TLC4BGlobals.resetGlobals();
	}

	private void check(TLCResult expected, String invariant) throws Exception {
		String machine = "MACHINE Test\nVARIABLES v, w\nINVARIANT v : 0..9 & w : 0..9 & (" + invariant + ")\n"
			+ "INITIALISATION v,w := 0,0\n"
			+ "OPERATIONS op1 = SELECT v < 3 THEN v := v + 1 END; op2 = w := v\nEND";
		File file = new File(folder.newFolder(), "Test.mch");
		Files.write(file.toPath(), machine.getBytes(StandardCharsets.UTF_8));
		assertEquals(expected, TLC4B.run(new String[] { file.getPath(), TLC4BOption.NOTRACE.cliArg(),
			TLC4BOption.PARINVEVAL.cliArg() }).getTLCResult());
	}

	@Test
	public void testPartialInvariantEvaluation() throws Exception {
		check(TLCResult.NoError, "w <= v");
		check(TLCResult.NoError, "v = 1 => v < 2"); // op2 preserves this invariant
		check(TLCResult.InvariantViolation, "v < 3");
		check(TLCResult.InvariantViolation, "w = 3 => v = 0");
	}
}
