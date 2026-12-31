import java.sql.*;
import java.util.Map;

public class TestSQLClientInfoException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_Map(new java.util.HashMap<>());
        construct_Map(null);
        construct_Map_Throwable(new java.util.HashMap<>(), new RuntimeException("c"));
        construct_Map_Throwable(null, new RuntimeException("c"));
        construct_Map_Throwable(new java.util.HashMap<>(), null);
        construct_String_Map("m", new java.util.HashMap<>());
        construct_String_Map(null, new java.util.HashMap<>());
        construct_String_Map("m", null);
        construct_String_Map_Throwable("m", new java.util.HashMap<>(), new RuntimeException("c"));
        construct_String_Map_Throwable(null, new java.util.HashMap<>(), new RuntimeException("c"));
        construct_String_Map_Throwable("m", null, new RuntimeException("c"));
        construct_String_Map_Throwable("m", new java.util.HashMap<>(), null);
        construct_String_String_Map("m", "m", new java.util.HashMap<>());
        construct_String_String_Map(null, "m", new java.util.HashMap<>());
        construct_String_String_Map("m", null, new java.util.HashMap<>());
        construct_String_String_Map("m", "m", null);
        construct_String_String_Map_Throwable("m", "m", new java.util.HashMap<>(), new RuntimeException("c"));
        construct_String_String_Map_Throwable(null, "m", new java.util.HashMap<>(), new RuntimeException("c"));
        construct_String_String_Map_Throwable("m", null, new java.util.HashMap<>(), new RuntimeException("c"));
        construct_String_String_Map_Throwable("m", "m", null, new RuntimeException("c"));
        construct_String_String_Map_Throwable("m", "m", new java.util.HashMap<>(), null);
        construct_String_String_int_Map("m", "m", 5, new java.util.HashMap<>());
        construct_String_String_int_Map(null, "m", 5, new java.util.HashMap<>());
        construct_String_String_int_Map("m", null, 5, new java.util.HashMap<>());
        construct_String_String_int_Map("m", "m", 5, null);
        construct_String_String_int_Map_Throwable("m", "m", 5, new java.util.HashMap<>(), new RuntimeException("c"));
        construct_String_String_int_Map_Throwable(null, "m", 5, new java.util.HashMap<>(), new RuntimeException("c"));
        construct_String_String_int_Map_Throwable("m", null, 5, new java.util.HashMap<>(), new RuntimeException("c"));
        construct_String_String_int_Map_Throwable("m", "m", 5, null, new RuntimeException("c"));
        construct_String_String_int_Map_Throwable("m", "m", 5, new java.util.HashMap<>(), null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        SQLClientInfoException obj = new SQLClientInfoException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //@ check obj.getSQLState() == null;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        //@ check obj.getFailedProperties() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_Map(/*@ nullable */ Map<String, ClientInfoStatus> failedProperties) {
        SQLClientInfoException obj = new SQLClientInfoException(failedProperties);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //@ check obj.getSQLState() == null;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        //@ check obj.getFailedProperties() == failedProperties;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_Map_Throwable(/*@ nullable */ Map<String, ClientInfoStatus> failedProperties, /*@ nullable */ Throwable cause) {
        SQLClientInfoException obj = new SQLClientInfoException(failedProperties, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (cause == null) == (msg0 == null);
        //@ check obj.getCause() == cause;
        //@ check obj.getSQLState() == null;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        //@ check obj.getFailedProperties() == failedProperties;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void construct_String_Map(/*@ nullable */ String reason, /*@ nullable */ Map<String, ClientInfoStatus> failedProperties) {
        SQLClientInfoException obj = new SQLClientInfoException(reason, failedProperties);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getSQLState() == null;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        //@ check obj.getFailedProperties() == failedProperties;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String_Map_Throwable(/*@ nullable */ String reason, /*@ nullable */ Map<String, ClientInfoStatus> failedProperties, /*@ nullable */ Throwable cause) {
        SQLClientInfoException obj = new SQLClientInfoException(reason, failedProperties, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == cause;
        //@ check obj.getSQLState() == null;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        //@ check obj.getFailedProperties() == failedProperties;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void construct_String_String_Map(/*@ nullable */ String reason, /*@ nullable */ String SQLState, /*@ nullable */ Map<String, ClientInfoStatus> failedProperties) {
        SQLClientInfoException obj = new SQLClientInfoException(reason, SQLState, failedProperties);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getSQLState() == SQLState;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        //@ check obj.getFailedProperties() == failedProperties;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String_String_Map_Throwable(/*@ nullable */ String reason, /*@ nullable */ String SQLState, /*@ nullable */ Map<String, ClientInfoStatus> failedProperties, /*@ nullable */ Throwable cause) {
        SQLClientInfoException obj = new SQLClientInfoException(reason, SQLState, failedProperties, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == cause;
        //@ check obj.getSQLState() == SQLState;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        //@ check obj.getFailedProperties() == failedProperties;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void construct_String_String_int_Map(/*@ nullable */ String reason, /*@ nullable */ String SQLState, int vendorCode, /*@ nullable */ Map<String, ClientInfoStatus> failedProperties) {
        SQLClientInfoException obj = new SQLClientInfoException(reason, SQLState, vendorCode, failedProperties);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getSQLState() == SQLState;
        //@ check obj.getErrorCode() == vendorCode;
        //@ check obj.getNextException() == null;
        //@ check obj.getFailedProperties() == failedProperties;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String_String_int_Map_Throwable(/*@ nullable */ String reason, /*@ nullable */ String SQLState, int vendorCode, /*@ nullable */ Map<String, ClientInfoStatus> failedProperties, /*@ nullable */ Throwable cause) {
        SQLClientInfoException obj = new SQLClientInfoException(reason, SQLState, vendorCode, failedProperties, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == cause;
        //@ check obj.getSQLState() == SQLState;
        //@ check obj.getErrorCode() == vendorCode;
        //@ check obj.getNextException() == null;
        //@ check obj.getFailedProperties() == failedProperties;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void constant() {
        SQLException obj = new SQLClientInfoException("abc", (Map<String, ClientInfoStatus>) null);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
