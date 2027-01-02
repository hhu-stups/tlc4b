package de.tlc4b.tlc.integration;

import de.tlc4b.tlc.TLCResults;
import de.tlc4b.util.TestUtil;

import org.junit.Test;

import static org.junit.Assert.assertEquals;

public class ArithmeticTest {

	@Test
	public void testModulo() throws Exception {
		String machine = 
				"MACHINE Test\n" 
				+ "PROPERTIES \n"
				+ "3 mod 3 = 0 & 6 mod 3 = 0 & 4 mod 3 = 1 & 3 mod 6 = 3  \n" 
				+ "END";
		assertEquals(TLCResults.TLCResult.NoError, TestUtil.testString(machine));
	}
	
	@Test
	public void testModuloErrorFirstOperandIsNegative() throws Exception {
		String machine = "MACHINE Test\n" + "PROPERTIES -1 mod 1 = 0 \n" + "END";
		assertEquals(TLCResults.TLCResult.WellDefinednessError, TestUtil.testString(machine));
	}
	
	@Test
	public void testModuloErrorSecondOperandIsNegative() throws Exception {
		String machine = "MACHINE Test\n" + "PROPERTIES 1 mod -1 = 0 \n" + "END";
		assertEquals(TLCResults.TLCResult.WellDefinednessError, TestUtil.testString(machine));
	}
	
	@Test
	public void testModuloErrorSecondOperandIsZero() throws Exception {
		String machine = "MACHINE Test\n" + "PROPERTIES 1 mod 0 = 0 \n" + "END";
		assertEquals(TLCResults.TLCResult.WellDefinednessError, TestUtil.testString(machine));
	}
	
	@Test
	public void testDivision() throws Exception {
		String machine = 
				"MACHINE Test\n" 
				+ "PROPERTIES \n"
				+ "3 / 3 = 1 & 4 / 3 = 1 & 0 / 3 = 0 & \n" 
				+ "-1/3 = 0 & 1/-3 = 0 &  -1/-3 = 0 \n" 
				+ "END";
		assertEquals(TLCResults.TLCResult.NoError, TestUtil.testString(machine));
	}
	
	@Test
	public void testDivisionErrorDivisionByZero() throws Exception {
		String machine = "MACHINE Test\n" + "PROPERTIES 1 / 0 = 0 \n" + "END";
		assertEquals(TLCResults.TLCResult.WellDefinednessError, TestUtil.testString(machine));
	}

	@Test
	public void testInvalidNumberOfSequenceElements() throws Exception {
		for (String expression : new String[] {"[1,2] /|\\ 3", "[1,2] \\|/ 3"}) {
			String machine = "MACHINE Test\nPROPERTIES " + expression + " = [1]\nEND";
			assertEquals(expression, TLCResults.TLCResult.WellDefinednessError, TestUtil.testString(machine));
		}
	}

	@Test
	public void testLastFrontAndTailOfEmptySequence() throws Exception {
		for (String expression : new String[] {"front([])", "last([[1]] \\|/ 1)", "front({x| x : {(1,1)} & 1 = 2})", "tail({x| x : {(1,1)} & 1 = 2})"}) {
			String machine = "MACHINE Test\nPROPERTIES " + expression + " = {}\nEND";
			assertEquals(expression, TLCResults.TLCResult.WellDefinednessError, TestUtil.testString(machine));
		}
	}

	@Test
	public void testOtherWellDefinednessErrors() throws Exception {
		for (String predicate : new String[] {"max({}) = 1", "min({}) = 1", "first([]) = 1", "last([]) = 1",
				"[1,2](3) = 1", "tail([]) = []", "2 ** (-1) = 1", "iterate({(1,2)},-1) = {}"}) {
			String machine = "MACHINE Test\nPROPERTIES " + predicate + "\nEND";
			assertEquals(predicate, TLCResults.TLCResult.WellDefinednessError, TestUtil.testString(machine));
		}
	}

	@Test
	public void testCardinalityOfInfiniteSet() throws Exception {
		String machine = "MACHINE Test\nASSERTIONS card(NATURAL) > 2\nEND";
		assertEquals(TLCResults.TLCResult.EnumerationError, TestUtil.testString(machine));
	}
}
