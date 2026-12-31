import java.io.ObjectStreamField;

public class TestObjectStreamField {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        wrong_construct_4();
        exceptions();
        getSetOffset(5);
        type(String.class);
        typeOfPrimitive(1);
        compareSelf(String.class);
        comparePrimitive();
        wrong_isPrimitive(String.class);
        System.out.println("DONE");
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() {
        compareOther(null, null);
    }

    static class OffsetField extends ObjectStreamField {
        //@ public normal_behavior
        //@   ensures getOffset() == 0;
        //@ pure
        public OffsetField() { super("a", int.class); }
        //@ public normal_behavior
        //@   ensures getOffset() == n;
        public void set(int n) { setOffset(n); }
    }

    public static void construct() {
        ObjectStreamField f = new ObjectStreamField("count", int.class);
        //@ check f.getName() == "count";
        //@ check !f.isUnshared();
        ObjectStreamField g = new ObjectStreamField("next", Object.class, true);
        //@ check g.getName() == "next";
        //@ check g.isUnshared();
    }

    public static void exceptions() {
        try {
            new ObjectStreamField(null, int.class);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void wrong_construct_1() {
        ObjectStreamField f = new ObjectStreamField("count", int.class);
        //@ check f.getName() != "count";
    }

    public static void wrong_construct_2() {
        ObjectStreamField f = new ObjectStreamField("count", int.class);
        //@ check f.isUnshared();
    }

    public static void wrong_construct_3() {
        ObjectStreamField g = new ObjectStreamField("next", Object.class, true);
        //@ check g.getName() != "next";
    }

    public static void wrong_construct_4() {
        ObjectStreamField g = new ObjectStreamField("next", Object.class, true);
        //@ check !g.isUnshared();
    }

    public static void getSetOffset(int n) {
        OffsetField f = new OffsetField();
        int a = f.getOffset();
        f.set(n);
        int b = f.getOffset();
        f.set(7);
        int c = f.getOffset();
        //@ check a == 0 & b == n & c == 7;
    }

    public static void type(Class<?> t) {
        ObjectStreamField f = new ObjectStreamField("a", t), g = new ObjectStreamField("a", int.class, true);
        Class<?> c = f.getType(), d = g.getType();
        //@ check c == t & d == int.class;
    }

    public static void typeOfPrimitive(int n) {
        ObjectStreamField f = new ObjectStreamField("a", int.class);
        char c = f.getTypeCode();
        /*@ nullable */ String s = f.getTypeString();
        boolean b = f.isPrimitive();
        //@ check b == (c != 'L' & c != '[') & b == (s == null);
        String t = f.toString();
    }

    public static void compareSelf(Class<?> t) {
        ObjectStreamField f = new ObjectStreamField("a", t);
        int i = f.compareTo(f);
        //@ check i == 0;
    }

    public static void comparePrimitive() {
        ObjectStreamField f = new ObjectStreamField("b", int.class), g = new ObjectStreamField("a", String.class);
        boolean p = f.isPrimitive(), q = g.isPrimitive();
        int i = f.compareTo(g), j = g.compareTo(f);
        //@ check p & !q & i < 0 & j > 0;
    }

    public static void wrong_isPrimitive(Class<?> t) {
        ObjectStreamField f = new ObjectStreamField("a", t);
        boolean b = f.isPrimitive();
        //@ check b;
    }

    public static void compareOther(ObjectStreamField f, String s) {
        boolean t = false;
        try { int i = f.compareTo(s); } catch (ClassCastException e) { t = true; }
        //@ check t;
    }
}
