public class TestTypeNotPresentException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_Throwable();
        wrong_construct_String_Throwable();
        System.out.println("DONE");
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        TypeNotPresentException e0 = new TypeNotPresentException("T", c);
        //@ check e0.typeName() == "T";
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == c;
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        TypeNotPresentException e1 = new TypeNotPresentException(null, null);
        //@ check e1.typeName() == null;
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() == null;
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e1.getCause() == null;
    }

    public static void wrong_construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        TypeNotPresentException e0 = new TypeNotPresentException("T", c);
        //@ check e0.typeName() != "T";
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != c;
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        TypeNotPresentException e1 = new TypeNotPresentException(null, null);
        //@ check e1.typeName() != null;
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() != null;
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e1.getCause() == null);
    }
}
