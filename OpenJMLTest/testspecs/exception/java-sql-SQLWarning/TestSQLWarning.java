import java.sql.*;

public class TestSQLWarning {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        construct_String_String("m", "m");
        construct_String_String(null, "m");
        construct_String_String("m", null);
        construct_String_String_int("m", "m", 5);
        construct_String_String_int(null, "m", 5);
        construct_String_String_int("m", null, 5);
        construct_Throwable(new RuntimeException("c"));
        construct_Throwable(null);
        construct_String_Throwable("m", new RuntimeException("c"));
        construct_String_Throwable(null, new RuntimeException("c"));
        construct_String_Throwable("m", null);
        construct_String_String_Throwable("m", "m", new RuntimeException("c"));
        construct_String_String_Throwable(null, "m", new RuntimeException("c"));
        construct_String_String_Throwable("m", null, new RuntimeException("c"));
        construct_String_String_Throwable("m", "m", null);
        construct_String_String_int_Throwable("m", "m", 5, new RuntimeException("c"));
        construct_String_String_int_Throwable(null, "m", 5, new RuntimeException("c"));
        construct_String_String_int_Throwable("m", null, 5, new RuntimeException("c"));
        construct_String_String_int_Throwable("m", "m", 5, null);
        constant();
        chain();
        notWarning();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        SQLWarning obj = new SQLWarning();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //@ check obj.getSQLState() == null;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String(/*@ nullable */ String reason) {
        SQLWarning obj = new SQLWarning(reason);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getSQLState() == null;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String_String(/*@ nullable */ String reason, /*@ nullable */ String SQLState) {
        SQLWarning obj = new SQLWarning(reason, SQLState);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getSQLState() == SQLState;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String_String_int(/*@ nullable */ String reason, /*@ nullable */ String SQLState, int vendorCode) {
        SQLWarning obj = new SQLWarning(reason, SQLState, vendorCode);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getSQLState() == SQLState;
        //@ check obj.getErrorCode() == vendorCode;
        //@ check obj.getNextException() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_Throwable(/*@ nullable */ Throwable cause) {
        SQLWarning obj = new SQLWarning(cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (cause == null) == (msg0 == null);
        //@ check obj.getCause() == cause;
        //@ check obj.getSQLState() == null;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void construct_String_Throwable(/*@ nullable */ String reason, /*@ nullable */ Throwable cause) {
        SQLWarning obj = new SQLWarning(reason, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == cause;
        //@ check obj.getSQLState() == null;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void construct_String_String_Throwable(/*@ nullable */ String reason, /*@ nullable */ String SQLState, /*@ nullable */ Throwable cause) {
        SQLWarning obj = new SQLWarning(reason, SQLState, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == cause;
        //@ check obj.getSQLState() == SQLState;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void construct_String_String_int_Throwable(/*@ nullable */ String reason, /*@ nullable */ String SQLState, int vendorCode, /*@ nullable */ Throwable cause) {
        SQLWarning obj = new SQLWarning(reason, SQLState, vendorCode, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == cause;
        //@ check obj.getSQLState() == SQLState;
        //@ check obj.getErrorCode() == vendorCode;
        //@ check obj.getNextException() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void constant() {
        SQLException obj = new SQLWarning("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }

    public static void chain() {
        SQLWarning e = new SQLWarning("e");
        SQLWarning f = new SQLWarning("f");
        SQLWarning g = new SQLWarning("g");
        /*@ nullable */ SQLWarning n = e.getNextWarning();
        //@ check n == null;
        e.setNextWarning(f);
        n = e.getNextWarning();
        //@ check n == f && e.getNextException() == f;
        e.setNextWarning(g); // after f
        //@ check e.getNextException() == f;
    }

    // ESC does not model catching an Error
    @org.jmlspecs.annotation.SkipEsc
    public static void notWarning() {
        SQLWarning e = new SQLWarning("e");
        e.setNextException(new SQLException());
        boolean thrown = false;
        try { e.getNextWarning(); } catch (Error x) { thrown = true; }
        //@ check thrown;
    }
}
