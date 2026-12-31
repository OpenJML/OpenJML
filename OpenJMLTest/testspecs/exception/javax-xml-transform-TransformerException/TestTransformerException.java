import javax.xml.transform.*;

public class TestTransformerException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        construct_Throwable(new RuntimeException("c"));
        construct_Throwable(null);
        construct_String_Throwable("m", new RuntimeException("c"));
        construct_String_Throwable(null, new RuntimeException("c"));
        construct_String_Throwable("m", null);
        construct_String_SourceLocator("m", null);
        construct_String_SourceLocator(null, null);
        construct_String_SourceLocator_Throwable("m", null, new RuntimeException("c"));
        construct_String_SourceLocator_Throwable(null, null, new RuntimeException("c"));
        construct_String_SourceLocator_Throwable("m", null, null);
        message("m");
        message(null);
        message("");
        withCause("m", new Exception("c"));
        withCause(null, new Exception("c"));
        withCause("", new Exception("c"));
        withCause("m", null);
        locator(LOC);
        initCause();
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String message) {
        TransformerException obj = new TransformerException(message);
        //@ check obj.getException() == null;
        //@ check obj.getLocator() == null;
    }

    public static void construct_Throwable(/*@ nullable */ Throwable e) {
        TransformerException obj = new TransformerException(e);
        //@ check obj.getException() == e;
        //@ check obj.getLocator() == null;
    }

    public static void construct_String_Throwable(/*@ nullable */ String message, /*@ nullable */ Throwable e) {
        TransformerException obj = new TransformerException(message, e);
        //@ check obj.getException() == e;
        //@ check obj.getLocator() == null;
    }

    public static void construct_String_SourceLocator(/*@ nullable */ String message, /*@ nullable */ SourceLocator locator) {
        TransformerException obj = new TransformerException(message, locator);
        //@ check obj.getException() == null;
        //@ check obj.getLocator() == locator;
    }

    public static void construct_String_SourceLocator_Throwable(/*@ nullable */ String message, /*@ nullable */ SourceLocator locator, /*@ nullable */ Throwable e) {
        TransformerException obj = new TransformerException(message, locator, e);
        //@ check obj.getException() == e;
        //@ check obj.getLocator() == locator;
    }

    static final SourceLocator LOC = new SourceLocator() {
        public String getPublicId() { return "p"; }
        public String getSystemId() { return "s"; }
        public int getLineNumber() { return 1; }
        public int getColumnNumber() { return 2; }
    };

    public static void message(/*@ nullable */ String m) {
        TransformerException e = new TransformerException(m);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null && (m == null || m.length() == 0 ? msg.length() == 0 : m.equals(msg));
        e = new TransformerException(m, (SourceLocator) null);
        msg = e.getMessage();
        //@ check msg != null && (m == null || m.length() == 0 ? msg.length() == 0 : m.equals(msg));
        //@ check e.getCause() == null;
    }

    public static void withCause(/*@ nullable */ String m, /*@ nullable */ Throwable c) {
        TransformerException e = new TransformerException(m, c);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null && (m != null && m.length() != 0 ==> m.equals(msg)) && e.getCause() == c;
        e = new TransformerException(c);
        msg = e.getMessage();
        //@ check msg != null && (c == null ==> msg.length() == 0) && e.getCause() == c;
        e = new TransformerException(m, null, c);
        msg = e.getMessage();
        //@ check msg != null && (m != null && m.length() != 0 ==> m.equals(msg)) && e.getCause() == c;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { e.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check c == null ? !thrown && e.getCause() == c2 : thrown && e.getCause() == c;
    }

    public static void initCause() {
        TransformerException e = new TransformerException("m");
        Throwable c = new Error();
        e.initCause(c);
        //@ check e.getCause() == c && e.getException() == c;
    }

    public static void locator(SourceLocator l) {
        TransformerException e = new TransformerException("m");
        //@ check e.getLocator() == null;
        /*@ nullable */ String s = e.getLocationAsString();
        //@ check s == null;
        e.setLocator(l);
        //@ check e.getLocator() == l;
        s = e.getLocationAsString();
        //@ check s != null;
        String t = e.getMessageAndLocation();
        //@ check t != null;
        e.setLocator(null);
        //@ check e.getLocator() == null;
    }
}
