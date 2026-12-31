import javax.xml.transform.*;

public class TestTransformerConfigurationException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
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
        noargs();
        message("m");
        message(null);
        message("");
        withCause("m", new Exception("c"));
        withCause(null, new Exception("c"));
        withCause("", new Exception("c"));
        withCause("m", null);
        initCause();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        TransformerConfigurationException obj = new TransformerConfigurationException();
        //@ check obj.getException() == null;
        //@ check obj.getLocator() == null;
    }

    public static void construct_String(/*@ nullable */ String msg) {
        TransformerConfigurationException obj = new TransformerConfigurationException(msg);
        //@ check obj.getException() == null;
        //@ check obj.getLocator() == null;
    }

    public static void construct_Throwable(/*@ nullable */ Throwable e) {
        TransformerConfigurationException obj = new TransformerConfigurationException(e);
        //@ check obj.getException() == e;
        //@ check obj.getLocator() == null;
    }

    public static void construct_String_Throwable(/*@ nullable */ String msg, /*@ nullable */ Throwable e) {
        TransformerConfigurationException obj = new TransformerConfigurationException(msg, e);
        //@ check obj.getException() == e;
        //@ check obj.getLocator() == null;
    }

    public static void construct_String_SourceLocator(/*@ nullable */ String message, /*@ nullable */ SourceLocator locator) {
        TransformerConfigurationException obj = new TransformerConfigurationException(message, locator);
        //@ check obj.getException() == null;
        //@ check obj.getLocator() == locator;
    }

    public static void construct_String_SourceLocator_Throwable(/*@ nullable */ String message, /*@ nullable */ SourceLocator locator, /*@ nullable */ Throwable e) {
        TransformerConfigurationException obj = new TransformerConfigurationException(message, locator, e);
        //@ check obj.getException() == e;
        //@ check obj.getLocator() == locator;
    }

    public static void noargs() {
        TransformerConfigurationException e = new TransformerConfigurationException();
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null && msg.equals("Configuration Error") && e.getCause() == null;
    }

    public static void message(/*@ nullable */ String m) {
        TransformerConfigurationException e = new TransformerConfigurationException(m);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null && (m == null || m.length() == 0 ? msg.length() == 0 : m.equals(msg));
        e = new TransformerConfigurationException(m, (SourceLocator) null);
        msg = e.getMessage();
        //@ check msg != null && (m == null || m.length() == 0 ? msg.length() == 0 : m.equals(msg));
        //@ check e.getCause() == null;
    }

    public static void withCause(/*@ nullable */ String m, /*@ nullable */ Throwable c) {
        TransformerConfigurationException e = new TransformerConfigurationException(m, c);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null && (m != null && m.length() != 0 ==> m.equals(msg)) && e.getCause() == c;
        e = new TransformerConfigurationException(c);
        msg = e.getMessage();
        //@ check msg != null && (c == null ==> msg.length() == 0) && e.getCause() == c;
        e = new TransformerConfigurationException(m, null, c);
        msg = e.getMessage();
        //@ check msg != null && (m != null && m.length() != 0 ==> m.equals(msg)) && e.getCause() == c;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { e.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check c == null ? !thrown && e.getCause() == c2 : thrown && e.getCause() == c;
    }

    public static void initCause() {
        TransformerConfigurationException e = new TransformerConfigurationException("m");
        Throwable c = new Error();
        e.initCause(c);
        //@ check e.getCause() == c && e.getException() == c;
    }
}
