// RAC of varargs constructors (#1546)
public class TestJava {
    static class B {
        public int k;
        //@ requires a.length < 3;
        //@ ensures k == a.length;
        public B(String s, int... a) { k = a.length; }
    }
    static class O {
        public int k;
        //@ ensures k == a.length;
        public O(Object... a) { k = a.length; }
    }
    public static void main(String... args) {
        System.out.println(new B("").k);
        System.out.println(new B("", 7).k);
        System.out.println(new B("", 7, 8).k);
        System.out.println(new B("", new int[]{ 7, 8 }).k);
        System.out.println(new B("", 7) { }.k);
        System.out.println(new B("", 7, 8) { }.k);
        System.out.println(new O("a", 2, "b").k);
        System.out.println(new O("a", 2) { }.k);
        System.out.println(new B("", 7, 8, 9).k); // precondition violated
        System.out.println(new B("", 7, 8, 9) { }.k); // precondition violated
        System.out.println(new R().a().length + " " + new R(1).a().length + " " + new R(1, 2).a().length);
        TestJava t = new TestJava();
        System.out.println(t.new I().k + " " + t.new I(1).k + " " + t.new I(1, 2).k);
    }
    record R(int... a) { }
    class I {
        public int k;
        //@ ensures k == a.length;
        public I(int... a) { k = a.length; }
    }
}
