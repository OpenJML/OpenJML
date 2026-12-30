// JUnit 4 assertEquals of Objects: null arguments, with a frame that names a field of the first one (#1257)
import static org.junit.Assert.assertEquals;
public class TestJava {
    //@ public normal_behavior
    //@   assignable \nothing;
    public static void nulls() { assertEquals((Object)null, (Object)null); assertEquals("x", (Object)null, (Object)null); }
    //@ public normal_behavior
    //@   assignable o.privateState;
    public static void same(Object o) { assertEquals(o, o); assertEquals("x", o, o); }
    public static void wrong1(Object o) { assertEquals((Object)null, o); } // ERROR
    public static void wrong2(Object o) { assertEquals(o, (Object)null); } // ERROR
}
