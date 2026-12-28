
@org.jmlspecs.annotation.NullableByDefault
public class TestObject {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc();
        wrong_esc_1();
        wrong_esc_2();
        wrong_esc_3();
        wrong_esc_4();
        wrong_esc_5();
        wrong_esc_6();
        wrong_esc_7();
    }

    public static void esc() {
        Object a = new Object();
        Object b = new Object();
        //@ check a != null;
        //@ check b != null;
        //@ check a != b;
        int i1 = a.hashCode();
        int i2 = a.hashCode();
        //@ check i1 == i2;
        // equals is not pure (#8), so it is called outside the specifications
        boolean e1 = a.equals(a);
        boolean e2 = a.equals(b);
        boolean e3 = a.equals(null);
        //@ check e1 && !e2 && !e3;
        // @ check a.getClass() == \erasure(\typeof(a));  // FIXME - causes infeasibility?
        //@ check a.getClass() == b.getClass();
        //@ check \typeof(a) == \typeof(b);
        // FIXME - no tests of toString
    }

    public static void wrong_esc_1() {
        Object a = new Object();
        //@ check a == null;
    }

    public static void wrong_esc_2() {
        Object b = new Object();
        //@ check b == null;
    }

    public static void wrong_esc_3() {
        Object a = new Object();
        Object b = new Object();
        //@ check a == b;
    }

    public static void wrong_esc_4() {
        Object a = new Object();
        int i1 = a.hashCode();
        int i2 = a.hashCode();
        //@ check i1 != i2;
    }

    public static void wrong_esc_5() {
        Object a = new Object();
        Object b = new Object();
        int i1 = a.hashCode();
        int i2 = a.hashCode();
        boolean e1 = a.equals(a);
        boolean e2 = a.equals(b);
        boolean e3 = a.equals(null);
        //@ check !(e1 && !e2 && !e3);
    }

    public static void wrong_esc_6() {
        Object a = new Object();
        Object b = new Object();
        int i1 = a.hashCode();
        int i2 = a.hashCode();
        boolean e1 = a.equals(a);
        boolean e2 = a.equals(b);
        boolean e3 = a.equals(null);
        // @ check a.getClass() == \erasure(\typeof(a));  // FIXME - causes infeasibility?
        //@ check a.getClass() != b.getClass();
    }

    public static void wrong_esc_7() {
        Object a = new Object();
        Object b = new Object();
        int i1 = a.hashCode();
        int i2 = a.hashCode();
        boolean e1 = a.equals(a);
        boolean e2 = a.equals(b);
        boolean e3 = a.equals(null);
        // @ check a.getClass() == \erasure(\typeof(a));  // FIXME - causes infeasibility?
        //@ check !(\typeof(a) == \typeof(b));
    }
}
