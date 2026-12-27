import java.time.temporal.*;

public class TestUnsupportedTemporalTypeException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String();
        construct_String_Throwable();
        wrong_construct_String();
        wrong_construct_String_Throwable();
        System.out.println("DONE");
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        UnsupportedTemporalTypeException e0 = new UnsupportedTemporalTypeException("m");
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        UnsupportedTemporalTypeException e1 = new UnsupportedTemporalTypeException((String) null);
        /*@ nullable */ String msg2 = e1.getMessage(); //@ check msg2 == null;
        //@ check e1.getCause() == null;
        java.time.DateTimeException s = e0;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UnsupportedTemporalTypeException e0 = new UnsupportedTemporalTypeException("m", c);
        /*@ nullable */ String msg3 = e0.getMessage(); //@ check msg3.equals("m");
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        UnsupportedTemporalTypeException e1 = new UnsupportedTemporalTypeException((String) null, c);
        /*@ nullable */ String msg4 = e1.getMessage(); //@ check msg4 == null;
        //@ check e1.getCause() == c;
        UnsupportedTemporalTypeException e2 = new UnsupportedTemporalTypeException("m", (Throwable) null);
        /*@ nullable */ String msg5 = e2.getMessage(); //@ check msg5.equals("m");
        //@ check e2.getCause() == null;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        UnsupportedTemporalTypeException e0 = new UnsupportedTemporalTypeException("m");
        /*@ nullable */ String msg6 = e0.getMessage(); //@ check !msg6.equals("m");
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        UnsupportedTemporalTypeException e1 = new UnsupportedTemporalTypeException((String) null);
        /*@ nullable */ String msg7 = e1.getMessage(); //@ check msg7 != null;
        //@ check e1.getCause() != null;
        java.time.DateTimeException s = e0;
    }

    public static void wrong_construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UnsupportedTemporalTypeException e0 = new UnsupportedTemporalTypeException("m", c);
        /*@ nullable */ String msg8 = e0.getMessage(); //@ check !msg8.equals("m");
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        UnsupportedTemporalTypeException e1 = new UnsupportedTemporalTypeException((String) null, c);
        /*@ nullable */ String msg9 = e1.getMessage(); //@ check msg9 != null;
        //@ check e1.getCause() != c;
        UnsupportedTemporalTypeException e2 = new UnsupportedTemporalTypeException("m", (Throwable) null);
        /*@ nullable */ String msg10 = e2.getMessage(); //@ check !msg10.equals("m");
        //@ check e2.getCause() != null;
    }
}
