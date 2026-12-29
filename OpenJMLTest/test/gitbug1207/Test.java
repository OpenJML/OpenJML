// Different declarations whose names could become the same SMT name. Every assert here is false, so ESC (and RAC) must report each
public class Test {

    public static class Out {
        public static class In {
            public static final int c = Integer.max(6, 6);

            //@ ensures \result == 6;
            //@ pure
            public static int m() { return 6; }
        }
    }

    public static class Out_In {
        public static final int c = Integer.max(7, 7);

        //@ ensures \result == 7;
        //@ pure
        public static int m() { return 7; }
    }

    public static class A {
        public static final int b_c = Integer.max(8, 8);
        public static int b_s = 8;
        public final int b_f = Integer.max(8, 8);

        //@ ensures \result == 8;
        //@ pure
        public static int b_m() { return 8; }
    }

    public static class A_b {
        public static final int c = Integer.max(9, 9);
        public static int s = 9;
        public final int f = Integer.max(9, 9);

        //@ ensures \result == 9;
        //@ pure
        public static int m() { return 9; }
    }

    // Names longer than 40 characters, whose tails have the same hashCode
    public static final int aVeryLongNameThatHasMoreThanFortyCharacters_Aa = Integer.max(10, 10);
    public static final int aVeryLongNameThatHasMoreThanFortyCharacters_BB = Integer.max(11, 11);

    //@ ensures \result == 12;
    //@ pure
    public static int over(short i) { return 12; }

    //@ ensures \result == 13;
    //@ pure
    public static int over(byte i) { return 13; }

    // Package names
    public static void packageFinal() {
        //@ assert p.q.C.c == p_q.C.c;
    }

    public static void packageStatic() {
        //@ assert p.q.C.s == p_q.C.s;
    }

    public static void packageMethod() {
        //@ assert p.q.C.m() == p_q.C.m();
    }

    public static void packageField(p.q.C a, p_q.C b) {
        //@ assert a.f == b.f;
    }

    public static void packageType(Object o) {
        //@ assert o instanceof p.q.C ==> o instanceof p_q.C;
    }

    // The same simple name in two packages
    public static void simpleName() {
        //@ assert p.q.C.c == r.C.c;
    }

    public static void simpleNameMethod() {
        //@ assert p.q.C.m() == r.C.m();
    }

    public static void simpleNameType(Object o) {
        //@ assert o instanceof p.q.C ==> o instanceof r.C;
    }

    // Package and class names
    public static void classFinal() {
        //@ assert p.q_C.D.c == p.q.C_D.c;
    }

    public static void classMethod() {
        //@ assert p.q_C.D.m() == p.q.C_D.m();
    }

    public static void classType(Object o) {
        //@ assert o instanceof p.q_C.D ==> o instanceof p.q.C_D;
    }

    // Nested classes
    public static void nestedFinal() {
        //@ assert Out.In.c == Out_In.c;
    }

    public static void nestedMethod() {
        //@ assert Out.In.m() == Out_In.m();
    }

    public static void nestedType(Object o) {
        //@ assert o instanceof Out.In ==> o instanceof Out_In;
    }

    // Class and member names
    public static void memberFinal() {
        //@ assert A.b_c == A_b.c;
    }

    public static void memberStatic() {
        //@ assert A.b_s == A_b.s;
    }

    public static void memberMethod() {
        //@ assert A.b_m() == A_b.m();
    }

    // Long names
    public static void longNames() {
        //@ assert aVeryLongNameThatHasMoreThanFortyCharacters_Aa == aVeryLongNameThatHasMoreThanFortyCharacters_BB;
    }

    // Overloads
    public static void overloads(short s, byte b) {
        //@ assert over(s) == over(b);
    }

    // Local classes, and final locals, with the same name
    public static void localClass(int i) {
        Object o;
        if (i > 0) {
            class L { }
            o = new L();
        } else {
            class L { }
            o = new L();
            //@ assert !(o instanceof L);
        }
    }

    public static void finalLocals(int i) {
        int r;
        if (i > 0) {
            final int k = 1;
            r = k;
        } else {
            final int k = 2;
            r = k;
        }
        //@ assert r == 1;
    }

    // Locals named like the names OpenJML generates
    //@ requires arrays_x.length == 1 && arrays_x[0] == 1;
    public static void generatedNames(int[] arrays_x, int arrays_INT, final int arrays_y) {
        final boolean ASSERT_1 = false;
        final boolean Pre_1 = false;
        int REF = arrays_x[0];
        int NULL = arrays_INT;
        //@ assert REF == 1 && NULL == arrays_INT && !ASSERT_1 && !Pre_1;
        //@ assert arrays_x[0] == arrays_y;
    }

    // A class name that is not ASCII
    public static class Caf\u00e9 {
        public static final int c = Integer.max(14, 14);

        //@ ensures \result == 14;
        //@ pure
        public static int m() { return 14; }
    }

    public static void notAscii(Object o) {
        //@ assert Caf\u00e9.c == Caf\u00e9.m() ==> o instanceof Caf\u00e9;
    }

    // Captured locals named like the names OpenJML generates for RAC
    public static void captured() {
        final int _JML__tmp0 = Integer.max(15, 15);
        final int _JML__tmp1 = Integer.max(16, 16);
        class K {
            void m() {
                //@ assert _JML__tmp0 == _JML__tmp1;
            }
        }
        new K().m();
        java.util.function.IntSupplier f = () -> {
            //@ assert _JML__tmp0 + 1 == _JML__tmp1;
            return _JML__tmp0 + _JML__tmp1;
        };
        System.out.println(f.getAsInt());
    }

    //@ skipesc
    public static void main(String... args) {
        packageFinal();
        packageStatic();
        packageMethod();
        packageField(new p.q.C(), new p_q.C());
        packageType(new p.q.C());
        simpleName();
        simpleNameMethod();
        simpleNameType(new p.q.C());
        classFinal();
        classMethod();
        classType(new p.q_C.D());
        nestedFinal();
        nestedMethod();
        nestedType(new Out.In());
        memberFinal();
        memberStatic();
        memberMethod();
        longNames();
        overloads((short)0, (byte)0);
        localClass(1);
        localClass(0);
        finalLocals(1);
        finalLocals(0);
        generatedNames(new int[]{1}, 2, 3);
        notAscii("x");
        captured();
        System.out.println("END");
    }
}
