public class TestMatchException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_Throwable();
        wrong_construct_String_Throwable();
        System.out.println("DONE");
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        MatchException e0 = new MatchException("m", c);
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        MatchException e1 = new MatchException((String) null, c);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == c;
        MatchException e2 = new MatchException("m", (Throwable) null);
        //@ check e2.getMessage() == "m";
        //@ check e2.getCause() == null;
        RuntimeException s = e0;
    }

    public static void wrong_construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        MatchException e0 = new MatchException("m", c);
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        MatchException e1 = new MatchException((String) null, c);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != c;
        MatchException e2 = new MatchException("m", (Throwable) null);
        //@ check e2.getMessage() != "m";
        //@ check e2.getCause() != null;
        RuntimeException s = e0;
    }
}
