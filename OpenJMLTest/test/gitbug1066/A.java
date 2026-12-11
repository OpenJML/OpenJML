// A null argument is allowed when an overridden method's formal is nullable;
// otherwise the report names the first null non-null formal (#1066)
public class A {
    public void m(/*@ nullable */ Object o) {}

    public static void n(/*@ non_null */ Object o, /*@ nullable */ Object p, /*@ non_null */ Object q) {}

    public static void main(String... args) {
        A a = new B();
        a.m(null); // allowed by A.m
        new B().m(null); // allowed by A.m
        n("x", null, null); // reported, naming q
        System.out.println("END");
    }
}

class B extends A {
    @Override
    public void m(/*@ non_null */ Object o) {}
}
