package de.tlc4b.tlc.integration;

import de.tlc4b.TLC4B;
import de.tlc4b.TLC4BGlobals;
import de.tlc4b.TLC4BOption;
import de.tlc4b.tlc.TLCResults;

import org.junit.Test;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNotNull;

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
}
