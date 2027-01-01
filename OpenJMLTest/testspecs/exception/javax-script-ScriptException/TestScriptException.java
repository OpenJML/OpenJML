import javax.script.*;

public class TestScriptException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        construct_Exception(new Exception("c"));
        construct_Exception(null);
        construct_String_String_int("m", "m", 5);
        construct_String_String_int(null, "m", 5);
        construct_String_String_int("m", null, 5);
        construct_String_String_int_int("m", "m", 5, 5);
        construct_String_String_int_int(null, "m", 5, 5);
        construct_String_String_int_int("m", null, 5, 5);
        constant();
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String s) {
        ScriptException obj = new ScriptException(s);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (s == null ? msg0 == null : s.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getFileName() == null;
        //@ check obj.getLineNumber() == -1;
        //@ check obj.getColumnNumber() == -1;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_Exception(/*@ nullable */ Exception e) {
        ScriptException obj = new ScriptException(e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (e == null) == (msg0 == null);
        //@ check obj.getCause() == e;
        //@ check obj.getFileName() == null;
        //@ check obj.getLineNumber() == -1;
        //@ check obj.getColumnNumber() == -1;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == e;
    }

    public static void construct_String_String_int(/*@ nullable */ String message, /*@ nullable */ String fileName, int lineNumber) {
        ScriptException obj = new ScriptException(message, fileName, lineNumber);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check fileName == null ==> ((message == null ? msg0 == null : message.equals(msg0)));
        //@ check fileName != null ==> msg0 != null;
        //@ check obj.getFileName() == fileName;
        //@ check obj.getLineNumber() == lineNumber;
        //@ check obj.getColumnNumber() == -1;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String_String_int_int(/*@ nullable */ String message, /*@ nullable */ String fileName, int lineNumber, int columnNumber) {
        ScriptException obj = new ScriptException(message, fileName, lineNumber, columnNumber);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check fileName == null ==> ((message == null ? msg0 == null : message.equals(msg0)));
        //@ check fileName != null ==> msg0 != null;
        //@ check obj.getFileName() == fileName;
        //@ check obj.getLineNumber() == lineNumber;
        //@ check obj.getColumnNumber() == columnNumber;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        Exception obj = new ScriptException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
