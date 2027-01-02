package de.tlc4b.typechecking;

import de.be4.classicalb.core.parser.exceptions.BException;
import de.tlc4b.exceptions.TypeErrorException;
import de.tlc4b.util.TestUtil;

import org.junit.Test;

import static org.junit.Assert.assertTrue;
import static org.junit.Assert.fail;

public class TypeErrosTest {
	
	@Test (expected = TypeErrorException.class)
	public void test1() throws BException {
		String machine = "MACHINE test\n"
				+ "CONSTANTS k \n"
				+ "PROPERTIES k : k \n"
				+ "END";
		new TestTypechecker(machine);
	}
	
	@Test (expected = TypeErrorException.class)
	public void test2() throws BException {
		String machine = "MACHINE test\n"
				+ "CONSTANTS k \n"
				+ "PROPERTIES {k} : {k} \n"
				+ "END";
		new TestTypechecker(machine);
	}
	
	@Test (expected = TypeErrorException.class)
	public void test3() throws BException {
		String machine = "MACHINE test\n"
				+ "CONSTANTS k \n"
				+ "PROPERTIES {k} : {{k}} \n"
				+ "END";
		new TestTypechecker(machine);
	}

	@Test
	public void testLocalVariableWithoutType() throws Exception {
		for (String predicate : new String[] { "#x.(x = x)", "card({x| x = x}) = 0", "#(x,y,z).(x = y-z)" }) {
			try {
				TestUtil.translate("MACHINE Test\nASSERTIONS " + predicate + "\nEND");
				fail(predicate);
			} catch (TypeErrorException e) {
				assertTrue(e.getMessage(), e.getMessage().contains("local variable"));
			}
		}
	}
}
