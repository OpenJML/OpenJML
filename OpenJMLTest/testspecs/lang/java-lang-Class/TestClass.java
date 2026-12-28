@org.jmlspecs.annotation.NullableByDefault
public class TestClass {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        test();
        wrong_test_1();
        wrong_test_2();
        //@ print "END";
    }

    public static void test() {
        //@ check int.class.isPrimitive();
        //@ check void.class.isPrimitive(); // Checking that void is also considered primitive, despite the ambiguous language in javadocs
    }

    public static void wrong_test_1() {
        //@ check !int.class.isPrimitive();
    }

    public static void wrong_test_2() {
        //@ check !void.class.isPrimitive();
    }
}
