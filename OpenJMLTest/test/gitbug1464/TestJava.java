// The variable of a signals clause of a method in another class, at a call and inherited by an override (#1464)
public class TestJava {
    static void call(int i) {
        try {
            System.out.println(Other.t(i));
        } catch (Exception e) {
            System.out.println("caught " + e.getMessage());
        }
    }
    static void create(int i) {
        try {
            new Other(i);
            System.out.println("created");
        } catch (Exception e) {
            System.out.println("caught " + e.getMessage());
        }
    }
    static void inherited(int i) {
        try {
            new Child().m(i);
            System.out.println("returned");
        } catch (Exception e) {
            System.out.println("caught " + e.getMessage());
        }
    }

    // calls that are not in a method
    static int s;
    int f = Other.t(3);
    int g;
    static {
        try { s = Other.t(4); } catch (Exception e) { s = -1; }
    }
    {
        try { g = Other.t(1); } catch (Exception e) { g = -1; }
    }
    TestJava() throws Exception { }

    interface Fcn { int apply(int i) throws Exception; }

    public static void main(String... args) throws Exception {
        for (int i = 0; i < 3; i++) call(i); // ERROR for 2
        for (int i = 0; i < 3; i++) create(i); // ERROR for 2
        for (int i = 0; i < 3; i++) inherited(i); // ERROR for 2
        TestJava t = new TestJava();
        System.out.println(s + " " + t.f + " " + t.g);
        Fcn lambda = i -> Other.t(i);
        Fcn anon = new Fcn() { public int apply(int i) throws Exception { return Other.t(i); } };
        System.out.println(lambda.apply(5) + " " + anon.apply(6));
        System.out.println("END");
    }
}

class Coded extends Exception {
    //@ spec_public
    final int code;
    //@ public normal_behavior
    //@   ensures this.code == code;
    //@ pure
    public Coded(int code) { super("code " + code); this.code = code; }
}

class Other {
    //@ public behavior
    //@   assignable \everything;
    //@   signals (Coded e) e.code == 1;
    public static int t(int i) throws Exception {
        if (i == 1 || i == 2) throw new Coded(i);
        return i;
    }
    //@ public behavior
    //@   assignable \everything;
    //@   signals (Coded e) e.code == 1;
    public Other(int i) throws Exception {
        if (i == 1 || i == 2) throw new Coded(i);
    }
}

class Parent {
    //@ public behavior
    //@   assignable \everything;
    //@   signals (Coded e) e.code == 1;
    public void m(int i) throws Exception { }
}

class Child extends Parent {
    public void m(int i) throws Exception {
        if (i == 1 || i == 2) throw new Coded(i);
    }
}
