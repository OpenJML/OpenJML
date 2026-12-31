public class U {
    // Gives a representation for a field of its superclass, which might have been compiled without RAC
    public static class Q extends P {
        public int q = 3; //@ in pf;
        //@ public represents pf = q;
    }

    //@ requires i.mi == 10;
    public static void viaInterface(I i) {}

    public static void main(String... args) {
        C c = new C();
        Q q = new Q();
        P p = q;
        //@ check c.mi == 11;
        viaInterface(c);
        //@ check q.pf == 12;
        //@ check p.pf == 13;
        System.out.println("END");
    }
}
