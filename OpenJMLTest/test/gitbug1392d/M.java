// getMessage() returns the String given to the constructor, if it is not overridden.
// getMessage() and getLocalizedMessage() may have different results; toString() uses getLocalizedMessage()
public class M {
    static class Localized extends RuntimeException {
        private static final long serialVersionUID = 1L;
        //@ public represents _localizedMessage = "local".chars;
        //@ public represents _hasLocalizedMessage = true;

        //@ public normal_behavior
        //@   ensures messageIs(m);
        //@ pure
        public Localized(String m) {
            super(m);
        }

        //@ also public normal_behavior
        //@   ensures \result != null && \result.chars == "local".chars;
        @Override
        public /*@ pure helper nullable */ String getLocalizedMessage() {
            return "local";
        }
    }

    static class CallsSuper extends RuntimeException {
        private static final long serialVersionUID = 1L;
        //@ public represents _localizedMessage = "local".chars;
        //@ public represents _hasLocalizedMessage = true;

        @Override
        public /*@ pure helper nullable */ String getLocalizedMessage() {
            //@ assume _hasMessage && _message != "local".chars;
            /*@ nullable */ String s = super.getLocalizedMessage();
            //@ check s != null && s.chars == _message;
            //@ check false; // ERROR - the specs are consistent
            return "local";
        }
    }

    //@ requires t._hasMessage && t._hasLocalizedMessage;
    public void models(Throwable t) {
        /*@ nullable */ String s = t.getMessage();
        /*@ nullable */ String l = t.getLocalizedMessage();
        //@ check s != null && s.chars == t._message;
        //@ check l != null && l.chars == t._localizedMessage;
    }

    // Each call of getLocalizedMessage() returns the same characters, though not necessarily the same object
    public void localizedTwice(Throwable t) {
        /*@ nullable */ String a = t.getLocalizedMessage();
        String z = t.toString();
        /*@ nullable */ String b = t.getLocalizedMessage();
        //@ check (a == null) == (b == null);
        //@ check a != null ==> a.chars == b.chars;
    }

    //@ requires t._hasMessage && t._hasLocalizedMessage;
    public void wrong_same(Throwable t) {
        /*@ nullable */ String s = t.getMessage();
        /*@ nullable */ String l = t.getLocalizedMessage();
        //@ check s.chars == l.chars; // ERROR - getLocalizedMessage may be overridden
    }

    public void differ() {
        Localized t = new Localized("general");
        /*@ nullable */ String s = t.getMessage();
        /*@ nullable */ String l = t.getLocalizedMessage();
        //@ check s.chars == "general".chars;
        //@ check l.chars == "local".chars;
        //@ check t._localizedMessage != t._message;
    }

    public void wrong_differ() {
        Localized t = new Localized("general");
        /*@ nullable */ String s = t.getMessage();
        /*@ nullable */ String l = t.getLocalizedMessage();
        //@ check false; // ERROR - the specs are consistent
    }

    public void exact() {
        Throwable t = new Throwable("general");
        /*@ nullable */ String l = t.getLocalizedMessage();
        //@ check l != null && l.chars == "general".chars;
        //@ check t._hasLocalizedMessage && t._localizedMessage == t._message;
    }

    public void exactToString() {
        Throwable t = new Throwable("general");
        String z = t.toString();
        //@ check z.chars == t.getClass().getName().chars + ": ".chars + "general".chars;
    }

    public void wrong_exact() {
        Throwable t = new Throwable("general");
        /*@ nullable */ String l = t.getLocalizedMessage();
        String z = t.toString();
        //@ check false; // ERROR - the specs are consistent
    }

    static class Computed extends RuntimeException {
        private static final long serialVersionUID = 1L;
        //@ public represents _message = "computed".chars;
        //@ public represents _hasMessage = true;

        // FIXME - INFEASIBLE, but should verify: super() ensures !_hasMessage, whether or not getMessage() is overridden (#1419)
        //@ public normal_behavior
        //@   ensures _hasMessage && _message == "computed".chars;
        //@ pure
        public Computed() {}

        @Override
        public /*@ pure helper nullable */ String getMessage() {
            /*@ nullable */ String s = super.getMessage();
            //@ check s == detailMessage;
            //@ check false; // ERROR - the specs are consistent
            return "computed";
        }
    }

    public void sameObject(/*@ nullable */ String m, /*@ nullable */ Throwable cause) {
        Throwable t = new Throwable(m);
        /*@ nullable */ String s = t.getMessage();
        //@ check s == m;
        t = new Throwable(m, cause);
        s = t.getMessage();
        //@ check s == m;
        t = new Throwable();
        s = t.getMessage();
        //@ check s == null;
    }

    public void subclass(/*@ nullable */ String m) {
        RuntimeException t = new RuntimeException(m);
        /*@ nullable */ String s = t.getMessage();
        //@ check t.detailMessage == m;
        //@ check (s == null) == (m == null);
        //@ check s != null ==> s.chars == m.chars;
    }

    public void subclassSame(/*@ nullable */ String m) {
        RuntimeException t = new RuntimeException(m);
        /*@ nullable */ String s = t.getMessage();
        //@ check s == m; // ERROR - FIXME: true, but code cases are used only for receivers of exactly the declaring class (#1243)
    }

    //@ requires t._hasMessage;
    public void wrong_sameObject(Throwable t) {
        /*@ nullable */ String s = t.getMessage();
        //@ check s == t.detailMessage; // ERROR - getMessage may be overridden
    }

    public void wrong_consistent(String m, Throwable cause) {
        Throwable t = new Throwable(m);
        /*@ nullable */ String s = t.getMessage();
        t = new Throwable(cause);
        s = t.getMessage();
        //@ check false; // ERROR - the specs are consistent
    }
}
