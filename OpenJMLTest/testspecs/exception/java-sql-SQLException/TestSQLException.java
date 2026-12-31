import java.sql.*;
import java.util.Iterator;

public class TestSQLException {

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
        iterate();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        SQLException obj = new SQLException();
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
        SQLException obj = new SQLException(reason);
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
        SQLException obj = new SQLException(reason, SQLState);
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
        SQLException obj = new SQLException(reason, SQLState, vendorCode);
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
        SQLException obj = new SQLException(cause);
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
        SQLException obj = new SQLException(reason, cause);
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

    public static void construct_String_String_Throwable(/*@ nullable */ String reason, /*@ nullable */ String sqlState, /*@ nullable */ Throwable cause) {
        SQLException obj = new SQLException(reason, sqlState, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == cause;
        //@ check obj.getSQLState() == sqlState;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void construct_String_String_int_Throwable(/*@ nullable */ String reason, /*@ nullable */ String sqlState, int vendorCode, /*@ nullable */ Throwable cause) {
        SQLException obj = new SQLException(reason, sqlState, vendorCode, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == cause;
        //@ check obj.getSQLState() == sqlState;
        //@ check obj.getErrorCode() == vendorCode;
        //@ check obj.getNextException() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void constant() {
        Exception obj = new SQLException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }

    public static void chain() {
        SQLException e = new SQLException("e");
        SQLException f = new SQLException("f");
        SQLException g = new SQLException("g");
        e.setNextException(f);
        //@ check e.getNextException() == f && e.getErrorCode() == 0;
        e.setNextException(g); // after f
        //@ check e.getNextException() == f;
    }

    public static void iterate() {
        SQLException e = new SQLException("e");
        java.util.Iterator<Throwable> i = e.iterator();
        java.util.Iterator<Throwable> j = e.iterator();
        //@ check i != j;
    }
}
