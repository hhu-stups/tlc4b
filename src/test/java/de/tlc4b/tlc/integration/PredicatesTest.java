package de.tlc4b.tlc.integration;

import de.tlc4b.util.TestUtil;

import org.junit.Test;

import static de.tlc4b.tlc.TLCResults.TLCResult.InvariantViolation;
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
	public void testTotalAndSurjectiveRelations() throws Exception {
		check("card(1..2 <<-> 1..2) = 9 & {1|->1} /: 1..2 <<-> 1..2");
		check("card(1..2 <->> 1..2) = 9 & {1|->1} /: 1..2 <->> 1..2");
		check("card(1..2 <<->> 1..2) = 7 & {1|->1, 2|->2} : 1..2 <<->> 1..2");
	}

	@Test
	public void testSymbolicExpressions() throws Exception {
		check("/*@symbolic*/ {x| x : 1..3} = 1..3");
		check("(/*@symbolic*/ %x.(x : 1..3 | x+1))(2) = 3");
		check("/*@symbolic*/ UNION(x).(x : 1..3 | {x}) = 1..3");
	}

	@Test
	public void testProjectionsWithoutTypes() throws Exception {
		check("prj1((1,TRUE)) = 1 & prj2((1,TRUE)) = TRUE & prj1(((1,2),3)) = (1,2)");
		check("prj2(prj1(((1,2),3))) = 2 & -prj1((1,2)) = -1 & prj1(({1|->2},3))(1) = 2");
		check("{x| x : (1..2)*(3..4) & prj2(x) = 3} = {(1,3), (2,3)}");
	}

	@Test
	public void testEmptyProductIsOne() throws Exception {
		check("PI(x).(x : {1,2} & x > 5 | x) = 1");
	}

	@Test
	public void testAppendWithoutOtherSequenceOperators() throws Exception {
		check("([2] <- 3) = [2,3]");
	}

	@Test
	public void testDifferenceOfFunctions() throws Exception {
		check("{(1,2)} - {(3,4)} = {(1,2)}");
	}

	@Test
	public void testDomainOfSetComprehensionWithOneVariable() throws Exception {
		check("dom({x | x : {({0},1),({2},3)} & x /= ({0},1)}) = {{2}}");
	}

	@Test
	public void testReflexiveClosureContainsAllElementsOfTheType() throws Exception {
		check("closure({(TRUE,TRUE)}) = id(BOOL) & iterate({(TRUE,TRUE)},0) = id(BOOL)");
		check("closure({(1,2),(2,3)}) = {(1,1),(2,2),(3,3),(1,2),(2,3),(1,3)}"); // INTEGER is infinite
	}

	@Test
	public void testConstantPartialFunction() throws Exception {
		String machine = "MACHINE Test\nCONSTANTS k, j\nPROPERTIES k : 0..1 +-> BOOL & j : 0..1 & j = j\n"
			+ "VARIABLES v\nINVARIANT v /= %s\nINITIALISATION v := card(k)\nOPERATIONS op = skip\nEND";
		assertEquals(NoError, TestUtil.testString(String.format(machine, "3")));
		assertEquals(InvariantViolation, TestUtil.testString(String.format(machine, "2")));
	}

	@Test
	public void testCartesianProductOfGeneralUnion() throws Exception {
		check("union({{1},{2}}) * {3} = {(1,3),(2,3)}");
		check("UNION(x).(x : 1..2 | {x}) * {3} = {(1,3),(2,3)}");
	}
}
