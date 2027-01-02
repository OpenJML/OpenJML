// The locations that a call may write are named also on paths that do not reach the call, where they need not be
// well-defined: naming them makes no checks (#1254)
public class TestJava {

    public static class Out {
        //@ model public \datagroup output; in objectState;
        /*@ spec_public */ protected int[] buf = new int[1]; //@ in output; maps buf[*] \into output;

        //@ public normal_behavior
        //@ pure
        public Out() {}
    }

    public static class Box {
        public int k;

        //@ public behavior
        //@   requires true;
        //@   signals_only RuntimeException;
        //@ pure
        public Box() {}

        //@ public normal_behavior
        //@   reads k;
        //@ spec_pure
        public int get() { return k; }
    }

    //@ public normal_behavior
    //@   requires out != null;
    //@   assignable out.output;
    public static void write(/*@ nullable */ Object tag, Out out) {}

    //@ requires b.k == 0;
    public static void formal(Box b) {
        //@ ghost int r = b.get();
        try {
            Box x = new Box();
            write(x, new Out());
        } catch (RuntimeException e) {}
        //@ check r == b.get();
    }

    //@ requires b.k == 0;
    public static void wrong_formal(Box b) {
        //@ ghost int r = b.get();
        try {
            Box x = new Box();
            write(x, new Out());
            b.k = 1;
        } catch (RuntimeException e) {}
        //@ check r == b.get(); // ERROR
    }
}
