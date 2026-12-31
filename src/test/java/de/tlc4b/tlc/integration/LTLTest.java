package de.tlc4b.tlc.integration;

import de.tlc4b.TLC4BGlobals;
import de.tlc4b.tlc.TLCResults;
import de.tlc4b.tlc.TLCResults.TLCResult;
import de.tlc4b.util.TestUtil;

import org.junit.BeforeClass;
import org.junit.Test;

import static de.tlc4b.tlc.TLCResults.TLCResult.NoError;
import static de.tlc4b.tlc.TLCResults.TLCResult.TemporalPropertyViolation;
import static org.junit.Assert.assertEquals;

/**
 * If the result is not correctly detected in the TLC output, @see de.tlc4b.tlc.TLCResult .
 */
public class LTLTest {

	@BeforeClass
	public static void onlyOnce() {
		TLC4BGlobals.setDeleteOnExit(true);
	}

	@Test
	public void testCounterLTL() throws Exception {
		String[] a = new String[] { "src/test/resources/ltl/CounterLTL.mch" };
		assertEquals(TLCResults.TLCResult.NoError, TestUtil.test(a));
	}
	
	@Test
	public void testCounterError() throws Exception {
		String[] a = new String[] { "src/test/resources/ltl/CounterError.mch" };
		assertEquals(TLCResults.TLCResult.TemporalPropertyViolation, TestUtil.test(a));
	}

	@Test
	public void testFairnessCounterLTL() throws Exception {
		String[] a = new String[] { "src/test/resources/ltl/FairnessCounter.mch" };
		assertEquals(TLCResults.TLCResult.NoError, TestUtil.test(a));
	}

	@Test
	public void testUniversalQuantificaitonLTL() throws Exception {
		String[] a = new String[] { "src/test/resources/ltl/UniveralQuatification.mch" };
		assertEquals(TLCResults.TLCResult.TemporalPropertyViolation, TestUtil.test(a));
	}

	@Test
	public void testExistentialQuantificationLTL() throws Exception {
		String[] a = new String[] { "src/test/resources/ltl/ExistentialQuantification.mch" };
		assertEquals(TLCResults.TLCResult.NoError, TestUtil.test(a));
	}

	@Test
	public void testFairnessParameter() throws Exception {
		String[] a = new String[] { "src/test/resources/ltl/Fairness_Parameter.mch" };
		assertEquals(TLCResults.TLCResult.NoError, TestUtil.test(a));
	}
	
	@Test
	public void testLTLStatePropertyViolation() throws Exception{
		String[] a = new String[] { "src/test/resources/ltl/StatePropertyViolation.mch" };
		assertEquals(TLCResults.TLCResult.TemporalPropertyViolation, TestUtil.test(a));
	}

	private static void checkFormula(TLCResult expected, String formula) throws Exception {
		String machine = "MACHINE Test\nDEFINITIONS ASSERT_LTL == \"" + formula + "\"\nVARIABLES x\nINVARIANT x : 0..2\n"
			+ "INITIALISATION x := 0\nOPERATIONS inc = SELECT x < 2 THEN x := x + 1 END; res = SELECT x = 2 THEN x := 0 END\nEND";
		assertEquals(formula, expected, TestUtil.testString(machine));
	}

	@Test
	public void testViolationOfPartOfFormula() throws Exception {
		checkFormula(TemporalPropertyViolation, "G({x < 2}) & G(F({x = 0}))");
		checkFormula(TemporalPropertyViolation, "{x = 1}");
	}
}
