package de.tlc4b.tlc.integration;

import de.tlc4b.tlc.TLCResults.TLCResult;
import de.tlc4b.util.TestUtil;

import org.junit.Test;

import static org.junit.Assert.assertEquals;

/**
 * Machines with parameters.
 */
public class ParameterTest {

	private static void check(TLCResult expected, String parameters, String constraints, String invariant) throws Exception {
		String machine = "MACHINE Test(" + parameters + ")\nCONSTRAINTS " + constraints + "\nVARIABLES x\nINVARIANT "
			+ invariant + "\nINITIALISATION x := 1\nOPERATIONS op = skip\nEND";
		assertEquals(constraints, expected, TestUtil.testString(machine));
	}

	@Test
	public void testCardinalityOfSetParameter() throws Exception {
		check(TLCResult.NoError, "S", "card(S) = 2", "x : 0..9 & card(S) = 2");
	}
}
