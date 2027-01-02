package de.tlc4b.tlc.integration;

import de.tlc4b.tlc.TLCResults.TLCResult;
import de.tlc4b.util.TestUtil;

import org.junit.Test;

import static org.junit.Assert.assertEquals;

public class PragmaTest {

	@Test
	public void testPragmasAreIgnored() throws Exception {
		assertEquals(TLCResult.NoError, TestUtil.test(new String[] { "./src/test/resources/composition/pragmas/Main.mch" }));
	}
}
