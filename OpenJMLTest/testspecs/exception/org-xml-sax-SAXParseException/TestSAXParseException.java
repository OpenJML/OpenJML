import org.xml.sax.*;

public class TestSAXParseException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_Locator("m", new org.xml.sax.helpers.LocatorImpl());
        construct_String_Locator(null, new org.xml.sax.helpers.LocatorImpl());
        construct_String_Locator("m", null);
        construct_String_Locator_Exception("m", new org.xml.sax.helpers.LocatorImpl(), new Exception("c"));
        construct_String_Locator_Exception(null, new org.xml.sax.helpers.LocatorImpl(), new Exception("c"));
        construct_String_Locator_Exception("m", null, new Exception("c"));
        construct_String_Locator_Exception("m", new org.xml.sax.helpers.LocatorImpl(), null);
        construct_String_String_String_int_int("m", "m", "m", 5, 5);
        construct_String_String_String_int_int(null, "m", "m", 5, 5);
        construct_String_String_String_int_int("m", null, "m", 5, 5);
        construct_String_String_String_int_int("m", "m", null, 5, 5);
        construct_String_String_String_int_int_Exception("m", "m", "m", 5, 5, new Exception("c"));
        construct_String_String_String_int_int_Exception(null, "m", "m", 5, 5, new Exception("c"));
        construct_String_String_String_int_int_Exception("m", null, "m", 5, 5, new Exception("c"));
        construct_String_String_String_int_int_Exception("m", "m", null, 5, 5, new Exception("c"));
        construct_String_String_String_int_int_Exception("m", "m", "m", 5, 5, null);
        constant();
        string("m", "p", "s", 5, 6);
        string(null, null, null, -1, -1);
        System.out.println("DONE");
    }

    public static void construct_String_Locator(/*@ nullable */ String message, /*@ nullable */ Locator locator) {
        SAXParseException obj = new SAXParseException(message, locator);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check locator == null ==> obj.getPublicId() == null;
        //@ check locator == null ==> obj.getSystemId() == null;
        //@ check locator == null ==> obj.getLineNumber() == -1;
        //@ check locator == null ==> obj.getColumnNumber() == -1;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String_Locator_Exception(/*@ nullable */ String message, /*@ nullable */ Locator locator, /*@ nullable */ Exception e) {
        SAXParseException obj = new SAXParseException(message, locator, e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check (message != null | e == null) ==> ((message == null ? msg0 == null : message.equals(msg0)));
        //@ check locator == null ==> obj.getPublicId() == null;
        //@ check locator == null ==> obj.getSystemId() == null;
        //@ check locator == null ==> obj.getLineNumber() == -1;
        //@ check locator == null ==> obj.getColumnNumber() == -1;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == e;
    }

    public static void construct_String_String_String_int_int(/*@ nullable */ String message, /*@ nullable */ String publicId, /*@ nullable */ String systemId, int lineNumber, int columnNumber) {
        SAXParseException obj = new SAXParseException(message, publicId, systemId, lineNumber, columnNumber);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getPublicId() == publicId;
        //@ check obj.getSystemId() == systemId;
        //@ check obj.getLineNumber() == lineNumber;
        //@ check obj.getColumnNumber() == columnNumber;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String_String_String_int_int_Exception(/*@ nullable */ String message, /*@ nullable */ String publicId, /*@ nullable */ String systemId, int lineNumber, int columnNumber, /*@ nullable */ Exception e) {
        SAXParseException obj = new SAXParseException(message, publicId, systemId, lineNumber, columnNumber, e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check (message != null | e == null) ==> ((message == null ? msg0 == null : message.equals(msg0)));
        //@ check obj.getPublicId() == publicId;
        //@ check obj.getSystemId() == systemId;
        //@ check obj.getLineNumber() == lineNumber;
        //@ check obj.getColumnNumber() == columnNumber;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == e;
    }

    public static void constant() {
        SAXException obj = new SAXParseException("abc", (Locator) null);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }

    public static void string(/*@ nullable */ String message, /*@ nullable */ String publicId, /*@ nullable */ String systemId, int lineNumber, int columnNumber) {
        SAXParseException obj = new SAXParseException(message, publicId, systemId, lineNumber, columnNumber);
        String s = obj.toString();
        //@ check s != null;
        //@ check obj.getPublicId() == publicId && obj.getSystemId() == systemId;
        //@ check obj.getLineNumber() == lineNumber && obj.getColumnNumber() == columnNumber;
    }
}
