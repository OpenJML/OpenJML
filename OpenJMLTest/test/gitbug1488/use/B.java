public class B {
    //@ requires x.mf == 10;
    public static void pre(A x) {}

    //@ ensures x.mf == 11;
    public static void post(A x) {}

    public static void main(String... args) {
        A x = new A();
        //@ check x.mf == 5 && A.sf == 6 && x.big == 5 && x.str.length() == 3; // OK, or not evaluated
        //@ check x.mf == 12;
        //@ check A.sf == 13;
        //@ check x.big == 14;
        //@ check x.str.length() == 15;
        //@ check x.norep == 16;
        pre(x);
        post(x);
        System.out.println("END");
    }
}
