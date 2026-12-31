package de.tlc4b.tlc.integration;

import de.tlc4b.util.TestUtil;

import org.junit.Test;

import static de.tlc4b.tlc.TLCResults.TLCResult.NoError;
import static org.junit.Assert.assertEquals;

public class PredicatesTest {

	private static void check(String predicate) throws Exception {
		assertEquals(predicate, NoError, TestUtil.testString("MACHINE Test\nASSERTIONS " + predicate + "\nEND"));
	}

	@Test
	public void testBracketsAroundSubtrahend() throws Exception {
		check("5-(3-1) = 3 & 5-3-1 = 1 & 5-(3+1) = 1 & 5-(4-(3-1)) = 3");
	}

	@Test
	public void testUnaryMinus() throws Exception {
		check("-(3-1) = -2 & -(2+3)*2 = -10 & #x.(x : {1} & -x = -1)");
	}

	@Test
	public void testEmptyProductIsOne() throws Exception {
		check("PI(x).(x : {1,2} & x > 5 | x) = 1");
	}

	@Test
	public void testDifferenceOfFunctions() throws Exception {
		check("{(1,2)} - {(3,4)} = {(1,2)}");
	}

	@Test
	public void testDomainOfSetComprehensionWithOneVariable() throws Exception {
		check("dom({x | x : {({0},1),({2},3)} & x /= ({0},1)}) = {{2}}");
	}
}
