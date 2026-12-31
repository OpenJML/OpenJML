import javax.management.modelmbean.*;

public class TestXMLParseException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        construct_Exception_String(new Exception("c"), "m");
        construct_Exception_String(new Exception("c"), null);
        null_Exception_String(new Exception("c"), "m");
        message("abc");
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        XMLParseException obj = new XMLParseException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("XML Parse Exception.");
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String(/*@ nullable */ String s) {
        XMLParseException obj = new XMLParseException(s);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_Exception_String(Exception e, /*@ nullable */ String s) {
        XMLParseException obj = new XMLParseException(e, s);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void null_Exception_String(Exception e, /*@ nullable */ String s) {
        boolean thrown = false;
        try { new XMLParseException((Exception) null, s); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    public static void message(String s) {
        XMLParseException e = new XMLParseException(s);
        String msg = e.getMessage();
        //@ check msg.length() == 21 + s.length();
    }
}
