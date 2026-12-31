import javax.xml.xpath.*;

public class TestXPathFactoryConfigurationException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        null_String("m");
        construct_Throwable(new RuntimeException("c"));
        null_Throwable(new RuntimeException("c"));
        System.out.println("DONE");
    }

    public static void construct_String(String message) {
        XPathFactoryConfigurationException obj = new XPathFactoryConfigurationException(message);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void null_String(String message) {
        boolean thrown = false;
        try { new XPathFactoryConfigurationException((String) null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    public static void construct_Throwable(Throwable cause) {
        XPathFactoryConfigurationException obj = new XPathFactoryConfigurationException(cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (cause == null) == (msg0 == null);
        //@ check obj.getCause() == cause;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void null_Throwable(Throwable cause) {
        boolean thrown = false;
        try { new XPathFactoryConfigurationException((Throwable) null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }
}
