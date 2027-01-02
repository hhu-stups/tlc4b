package de.tlc4b.tlc.integration;

import de.tlc4b.tlc.TLCResults.TLCResult;
import de.tlc4b.util.TestUtil;

import org.junit.Test;

import static de.tlc4b.tlc.TLCResults.TLCResult.InvariantViolation;
import static de.tlc4b.tlc.TLCResults.TLCResult.NoError;
import static de.tlc4b.tlc.TLCResults.TLCResult.WellDefinednessError;
import static org.junit.Assert.assertEquals;

/**
 * Small machines that check whether operations have the correct behaviour.
 */
public class OperationsTest {

	private static void check(TLCResult expected, String invariant, String operation) throws Exception {
		String machine = "MACHINE Test\nVARIABLES v,w\nINVARIANT v : 0..9 & w : 0..9 & " + invariant
			+ "\nINITIALISATION v,w := 0,0\nOPERATIONS\n" + operation + "\nEND";
		assertEquals(expected, TestUtil.testString(machine));
	}

	@Test
	public void testElseOfSelectIsOnlyEnabledIfNoOtherBranchIsEnabled() throws Exception {
		check(NoError, "(w = 1 => v = 2)", "op = SELECT v = 0 THEN v := 1 WHEN v = 1 THEN v := 2 ELSE w := 1 END");
		check(InvariantViolation, "w /= 1", "op = SELECT v = 0 THEN v := 1 WHEN v = 1 THEN v := 2 ELSE w := 1 END");
	}

	@Test
	public void testSelectWithElseAndWithoutWhen() throws Exception {
		check(NoError, "(w = 1 => v = 1)", "op = SELECT v = 0 THEN v := 1 ELSE w := 1 END");
	}

	@Test
	public void testIfWithElsifAndWithoutElse() throws Exception {
		check(NoError, "1 = 1", "op(p) = PRE p : 1..3 THEN IF p = 1 THEN v := 5 ELSIF p = 2 THEN w := p END END");
		check(NoError, "1 = 1", "op = BEGIN v := 1 || IF v = 1 THEN skip END END");
	}

	@Test
	public void testCase() throws Exception {
		String operation = "op(p) = PRE p : 1..4 THEN CASE p OF EITHER 1,2 THEN v := p OR 3 THEN w := p ELSE v := 9 END END END";
		check(NoError, "v : {0,1,2,9} & w : {0,3}", operation);
		check(InvariantViolation, "v /= 2", operation);
		check(InvariantViolation, "v /= 9", operation);
		check(InvariantViolation, "w /= 3", operation);
		// without ELSE: nothing is changed if no case matches
		check(NoError, "v : 0..1 & w = 0", "op = CASE v OF EITHER 0 THEN v := 1 OR 5 THEN w := 3 END END");
	}

	@Test
	public void testAssert() throws Exception {
		check(WellDefinednessError, "1 = 1", "op = ASSERT v = 0 THEN v := 1 END");
		check(NoError, "1 = 1", "op = ASSERT v : 0..1 THEN v := 1 END");
	}

	@Test
	public void testConstantInvariant() throws Exception {
		check(InvariantViolation, "1 = 2", "op = skip");
	}

	@Test
	public void testRecordFieldAssignment() throws Exception {
		String machine = "MACHINE Test\nVARIABLES r\nINVARIANT r : struct(a:0..2,n:struct(b:0..2)) & r'n'b /= 2\n"
			+ "INITIALISATION r := rec(a:0,n:rec(b:0))\nOPERATIONS op1 = r'a := 1; op2 = SELECT r'a = 1 THEN r'n'b := %s END\nEND";
		assertEquals(NoError, TestUtil.testString(String.format(machine, "r'a")));
		assertEquals(InvariantViolation, TestUtil.testString(String.format(machine, "r'a + 1")));
	}
}
