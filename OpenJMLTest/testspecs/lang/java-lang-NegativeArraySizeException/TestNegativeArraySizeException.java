public class TestNegativeArraySizeException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        wrong_construct_noargs();
        wrong_construct_String();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        NegativeArraySizeException e0 = new NegativeArraySizeException();
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        RuntimeException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        NegativeArraySizeException e0 = new NegativeArraySizeException("m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        NegativeArraySizeException e1 = new NegativeArraySizeException((String) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        NegativeArraySizeException e0 = new NegativeArraySizeException();
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        RuntimeException s = e0;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        NegativeArraySizeException e0 = new NegativeArraySizeException("m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        NegativeArraySizeException e1 = new NegativeArraySizeException((String) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }
}
