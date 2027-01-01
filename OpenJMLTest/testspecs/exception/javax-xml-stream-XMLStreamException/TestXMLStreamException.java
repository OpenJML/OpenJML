import javax.xml.stream.*;

public class TestXMLStreamException {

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
        construct_String_Location_Throwable("m", new javax.xml.stream.Location() { public int getLineNumber() { return 1; } public int getColumnNumber() { return 2; } public int getCharacterOffset() { return 3; } public String getPublicId() { return "p"; } public String getSystemId() { return "s"; } }, new RuntimeException("c"));
        construct_String_Location_Throwable(null, new javax.xml.stream.Location() { public int getLineNumber() { return 1; } public int getColumnNumber() { return 2; } public int getCharacterOffset() { return 3; } public String getPublicId() { return "p"; } public String getSystemId() { return "s"; } }, new RuntimeException("c"));
        construct_String_Location_Throwable("m", new javax.xml.stream.Location() { public int getLineNumber() { return 1; } public int getColumnNumber() { return 2; } public int getCharacterOffset() { return 3; } public String getPublicId() { return "p"; } public String getSystemId() { return "s"; } }, null);
        null_String_Location_Throwable("m", new javax.xml.stream.Location() { public int getLineNumber() { return 1; } public int getColumnNumber() { return 2; } public int getCharacterOffset() { return 3; } public String getPublicId() { return "p"; } public String getSystemId() { return "s"; } }, new RuntimeException("c"));
        construct_String_Location("m", new javax.xml.stream.Location() { public int getLineNumber() { return 1; } public int getColumnNumber() { return 2; } public int getCharacterOffset() { return 3; } public String getPublicId() { return "p"; } public String getSystemId() { return "s"; } });
        construct_String_Location(null, new javax.xml.stream.Location() { public int getLineNumber() { return 1; } public int getColumnNumber() { return 2; } public int getCharacterOffset() { return 3; } public String getPublicId() { return "p"; } public String getSystemId() { return "s"; } });
        null_String_Location("m", new javax.xml.stream.Location() { public int getLineNumber() { return 1; } public int getColumnNumber() { return 2; } public int getCharacterOffset() { return 3; } public String getPublicId() { return "p"; } public String getSystemId() { return "s"; } });
        constant();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        XMLStreamException obj = new XMLStreamException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //@ check obj.getNestedException() == null;
        //@ check obj.getLocation() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String(/*@ nullable */ String msg) {
        XMLStreamException obj = new XMLStreamException(msg);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (msg == null ? msg0 == null : msg.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getNestedException() == null;
        //@ check obj.getLocation() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_Throwable(/*@ nullable */ Throwable th) {
        XMLStreamException obj = new XMLStreamException(th);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (th == null) == (msg0 == null);
        //@ check obj.getCause() == th;
        //@ check obj.getNestedException() == th;
        //@ check obj.getLocation() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == th;
    }

    public static void construct_String_Throwable(/*@ nullable */ String msg, /*@ nullable */ Throwable th) {
        XMLStreamException obj = new XMLStreamException(msg, th);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (msg == null ? msg0 == null : msg.equals(msg0));
        //@ check obj.getCause() == th;
        //@ check obj.getNestedException() == th;
        //@ check obj.getLocation() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == th;
    }

    public static void construct_String_Location_Throwable(/*@ nullable */ String msg, Location location, /*@ nullable */ Throwable th) {
        XMLStreamException obj = new XMLStreamException(msg, location, th);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        //@ check obj.getNestedException() == th;
        //@ check obj.getLocation() == location;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void null_String_Location_Throwable(/*@ nullable */ String msg, Location location, /*@ nullable */ Throwable th) {
        boolean thrown = false;
        try { new XMLStreamException(msg, (Location) null, th); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    public static void construct_String_Location(/*@ nullable */ String msg, Location location) {
        XMLStreamException obj = new XMLStreamException(msg, location);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        //@ check obj.getNestedException() == null;
        //@ check obj.getLocation() == location;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void null_String_Location(/*@ nullable */ String msg, Location location) {
        boolean thrown = false;
        try { new XMLStreamException(msg, (Location) null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    public static void constant() {
        Exception obj = new XMLStreamException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
