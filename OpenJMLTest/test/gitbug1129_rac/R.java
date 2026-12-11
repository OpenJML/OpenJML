// RAC: a qualified super call runs the supertype's method, without dynamic dispatch (#1129)
interface I {
    default int m() { return 1; }
}

class A implements I {
    public int m() { return 3; }

    //@ ensures \result == 1;
    int k() { return I.super.m(); }
}

class P {
    public int m() { return 5; }
}

public class R extends P {
    public int m() { return 6; }

    //@ ensures \result == 5;
    int s() { return R.super.m(); }

    class Inner {
        //@ ensures \result == 5;
        int i() { return R.super.m(); }
    }

    public static void main(String... args) {
        R r = new R();
        System.out.println(new A().k() + " " + r.s() + " " + r.new Inner().i());
    }
}
