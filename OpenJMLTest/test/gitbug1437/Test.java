// RAC: a call of a method whose frame computes with a.length or a qualified field no longer crashes the compiler (#1437)
public class Test {
    public int f = 1;
    public int[] g = new int[5];

    //@ requires 0 <= i <= a.length;
    //@ assignable a[i .. a.length-1];
    public static void upper(byte[] a, int i) { if (i < a.length) a[i] = 1; }

    //@ requires a.length >= 2;
    //@ assignable a[a.length-2 ..];
    public static void lower(byte[] a) { a[a.length-1] = 2; }

    //@ requires a.length > 0;
    //@ assignable a[a.length-1];
    public static void single(byte[] a) { a[a.length-1] = 3; }

    //@ requires 0 <= i <= a.length;
    //@ assignable \nothing;
    //@ accessible a[i .. a.length-1];
    public static int reads(byte[] a, int i) { return i < a.length ? a[i] : 0; }

    //@ requires 0 <= x.f < x.g.length-1;
    //@ assignable x.g[0 .. x.f+1];
    public static void qualified(Test x) { x.g[x.f+1] = 4; }

    //@ requires g.length > 0;
    //@ assignable g[0 .. g.length-1];
    public void fieldLength() { g[0] = 5; }

    public static void main(String... args) {
        byte[] b = new byte[3];
        upper(b, 1);
        lower(b);
        single(b);
        Test t = new Test();
        qualified(t);
        t.fieldLength();
        System.out.println(b[1] + " " + b[2] + " " + reads(b, 1) + " " + t.g[2] + " " + t.g[0]);
        upper(b, 4); // precondition is false
        System.out.println("END");
    }
}
