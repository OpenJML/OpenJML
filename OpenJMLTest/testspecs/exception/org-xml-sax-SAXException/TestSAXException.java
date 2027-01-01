import org.xml.sax.*;

public class TestSAXException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        construct_Exception(new Exception("c"));
        construct_Exception(null);
        construct_String_Exception("m", new Exception("c"));
        construct_String_Exception(null, new Exception("c"));
        construct_String_Exception("m", null);
        constant();
        exception(new Exception("c"));
        notException();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        SAXException obj = new SAXException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String(/*@ nullable */ String message) {
        SAXException obj = new SAXException(message);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_Exception(/*@ nullable */ Exception e) {
        SAXException obj = new SAXException(e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (e == null) == (msg0 == null);
        //@ check obj.getCause() == e;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == e;
    }

    public static void construct_String_Exception(/*@ nullable */ String message, /*@ nullable */ Exception e) {
        SAXException obj = new SAXException(message, e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check (message != null | e == null) ==> ((message == null ? msg0 == null : message.equals(msg0)));
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == e;
    }

    public static void constant() {
        Exception obj = new SAXException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }

    public static void exception(Exception c) {
        SAXException e = new SAXException(c);
        //@ check e.getException() == c;
        e = new SAXException("m", c);
        //@ check e.getException() == c;
        e = new SAXException("m");
        //@ check e.getException() == null;
        e.initCause(c);
        //@ check e.getException() == c;
        String s = e.toString();
        //@ check s != null;
    }

    public static void notException() {
        SAXException e = new SAXException("m");
        Error c = new Error();
        e.initCause(c);
        //@ check e.getException() == null && e.getCause() == c;
    }
}
