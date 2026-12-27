// A code spec case is not used for a call that might run an override (#1243)
public class TestJava {
    static class Base {
        //@ spec_public
        String stored;

        //@ public normal_behavior
        //@   ensures stored == s;
        //@ pure
        public Base(String s) { stored = s; }

        //@ public code normal_behavior
        //@   ensures \result == stored;
        //@ spec_pure
        public String msg() { return stored; }
    }

    static class Sub extends Base {
        //@ public normal_behavior
        //@   ensures stored == s;
        //@ pure
        public Sub(String s) { super(s); }

        //@ also public normal_behavior
        //@   ensures \result != null;
        //@ spec_pure
        public String msg() { return "!"; }

        //@ public normal_behavior
        //@   ensures \result == stored;
        //@ spec_pure
        public String stored() { return super.msg(); } // verifies
    }

    static class Inherits extends Base {
        //@ public normal_behavior
        //@   ensures stored == s;
        //@ pure
        public Inherits(String s) { super(s); }
    }

    public static void sub() {
        Sub s = new Sub("m");
        //@ check s.msg() == s.stored; // ERROR
    }

    public static void subAsBase() {
        Base b = new Sub("m");
        //@ check b.msg() == b.stored; // ERROR
    }

    public static void unknown(Base b) {
        String r = b.msg();
        //@ check r == b.stored; // ERROR: b might be a Sub
    }

    public static void exact() {
        Base b = new Base("m");
        String r = b.msg();
        //@ check r == b.stored; // verifies
    }

    // The code case applies, because Inherits does not override msg, but ESC does not yet use it (#1243)
    public static void inherits() {
        Inherits b = new Inherits("m");
        String r = b.msg();
        //@ check r == b.stored; // ERROR: should verify
    }
}
