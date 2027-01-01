public class B {
    //@ requires a.g == 7;
    public static void m(A a) {
        //@ check a.mm() == 5;
        //@ check a.g == 7;
        int k = a.f();
        //@ check k == a.f;
    }

    public static void main(String... args) {
        A a = new A();
        //@ set a.g = 7;
        m(a);
        System.out.println("END");
    }
}
