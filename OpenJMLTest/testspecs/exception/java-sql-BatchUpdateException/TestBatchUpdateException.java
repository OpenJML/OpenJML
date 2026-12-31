import java.sql.*;

public class TestBatchUpdateException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_String_int_intArray("m", "m", 5, new int[]{ 1, 2 });
        construct_String_String_int_intArray(null, "m", 5, new int[]{ 1, 2 });
        construct_String_String_int_intArray("m", null, 5, new int[]{ 1, 2 });
        construct_String_String_int_intArray("m", "m", 5, null);
        construct_String_String_intArray("m", "m", new int[]{ 1, 2 });
        construct_String_String_intArray(null, "m", new int[]{ 1, 2 });
        construct_String_String_intArray("m", null, new int[]{ 1, 2 });
        construct_String_String_intArray("m", "m", null);
        construct_String_intArray("m", new int[]{ 1, 2 });
        construct_String_intArray(null, new int[]{ 1, 2 });
        construct_String_intArray("m", null);
        construct_intArray(new int[]{ 1, 2 });
        construct_intArray(null);
        construct_noargs();
        construct_Throwable(new RuntimeException("c"));
        construct_Throwable(null);
        construct_intArray_Throwable(new int[]{ 1, 2 }, new RuntimeException("c"));
        construct_intArray_Throwable(null, new RuntimeException("c"));
        construct_intArray_Throwable(new int[]{ 1, 2 }, null);
        construct_String_intArray_Throwable("m", new int[]{ 1, 2 }, new RuntimeException("c"));
        construct_String_intArray_Throwable(null, new int[]{ 1, 2 }, new RuntimeException("c"));
        construct_String_intArray_Throwable("m", null, new RuntimeException("c"));
        construct_String_intArray_Throwable("m", new int[]{ 1, 2 }, null);
        construct_String_String_intArray_Throwable("m", "m", new int[]{ 1, 2 }, new RuntimeException("c"));
        construct_String_String_intArray_Throwable(null, "m", new int[]{ 1, 2 }, new RuntimeException("c"));
        construct_String_String_intArray_Throwable("m", null, new int[]{ 1, 2 }, new RuntimeException("c"));
        construct_String_String_intArray_Throwable("m", "m", null, new RuntimeException("c"));
        construct_String_String_intArray_Throwable("m", "m", new int[]{ 1, 2 }, null);
        construct_String_String_int_intArray_Throwable("m", "m", 5, new int[]{ 1, 2 }, new RuntimeException("c"));
        construct_String_String_int_intArray_Throwable(null, "m", 5, new int[]{ 1, 2 }, new RuntimeException("c"));
        construct_String_String_int_intArray_Throwable("m", null, 5, new int[]{ 1, 2 }, new RuntimeException("c"));
        construct_String_String_int_intArray_Throwable("m", "m", 5, null, new RuntimeException("c"));
        construct_String_String_int_intArray_Throwable("m", "m", 5, new int[]{ 1, 2 }, null);
        construct_String_String_int_longArray_Throwable("m", "m", 5, new long[]{ 1L, 2L }, new RuntimeException("c"));
        construct_String_String_int_longArray_Throwable(null, "m", 5, new long[]{ 1L, 2L }, new RuntimeException("c"));
        construct_String_String_int_longArray_Throwable("m", null, 5, new long[]{ 1L, 2L }, new RuntimeException("c"));
        construct_String_String_int_longArray_Throwable("m", "m", 5, null, new RuntimeException("c"));
        construct_String_String_int_longArray_Throwable("m", "m", 5, new long[]{ 1L, 2L }, null);
        constant();
        counts(new int[]{ 3, 4 });
        countsLong(new long[]{ 3L, 4L, 1L << 40 });
        noCounts();
        fresh(new int[]{ 3, 4 });
        withCause(new int[]{ 3, 4 }, new Exception("c"));
        System.out.println("DONE");
    }

    public static void construct_String_String_int_intArray(/*@ nullable */ String reason, /*@ nullable */ String SQLState, int vendorCode, int /*@ nullable */ [] updateCounts) {
        BatchUpdateException obj = new BatchUpdateException(reason, SQLState, vendorCode, updateCounts);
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

    public static void construct_String_String_intArray(/*@ nullable */ String reason, /*@ nullable */ String SQLState, int /*@ nullable */ [] updateCounts) {
        BatchUpdateException obj = new BatchUpdateException(reason, SQLState, updateCounts);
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

    public static void construct_String_intArray(/*@ nullable */ String reason, int /*@ nullable */ [] updateCounts) {
        BatchUpdateException obj = new BatchUpdateException(reason, updateCounts);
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

    public static void construct_intArray(int /*@ nullable */ [] updateCounts) {
        BatchUpdateException obj = new BatchUpdateException(updateCounts);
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

    public static void construct_noargs() {
        BatchUpdateException obj = new BatchUpdateException();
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

    public static void construct_Throwable(/*@ nullable */ Throwable cause) {
        BatchUpdateException obj = new BatchUpdateException(cause);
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

    public static void construct_intArray_Throwable(int /*@ nullable */ [] updateCounts, /*@ nullable */ Throwable cause) {
        BatchUpdateException obj = new BatchUpdateException(updateCounts, cause);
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

    public static void construct_String_intArray_Throwable(/*@ nullable */ String reason, int /*@ nullable */ [] updateCounts, /*@ nullable */ Throwable cause) {
        BatchUpdateException obj = new BatchUpdateException(reason, updateCounts, cause);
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

    public static void construct_String_String_intArray_Throwable(/*@ nullable */ String reason, /*@ nullable */ String SQLState, int /*@ nullable */ [] updateCounts, /*@ nullable */ Throwable cause) {
        BatchUpdateException obj = new BatchUpdateException(reason, SQLState, updateCounts, cause);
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

    public static void construct_String_String_int_intArray_Throwable(/*@ nullable */ String reason, /*@ nullable */ String SQLState, int vendorCode, int /*@ nullable */ [] updateCounts, /*@ nullable */ Throwable cause) {
        BatchUpdateException obj = new BatchUpdateException(reason, SQLState, vendorCode, updateCounts, cause);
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

    public static void construct_String_String_int_longArray_Throwable(/*@ nullable */ String reason, /*@ nullable */ String SQLState, int vendorCode, long /*@ nullable */ [] updateCounts, /*@ nullable */ Throwable cause) {
        BatchUpdateException obj = new BatchUpdateException(reason, SQLState, vendorCode, updateCounts, cause);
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
        SQLException obj = new BatchUpdateException("abc", (String) null, 5, (int[]) null);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }

    public static void counts(int[] a) {
        BatchUpdateException e = new BatchUpdateException("m", "s", 5, a);
        int /*@ nullable */ [] c = e.getUpdateCounts();
        long /*@ nullable */ [] d = e.getLargeUpdateCounts();
        //@ check c != null && c != a && c.length == a.length && (\forall int i; 0 <= i < a.length; c[i] == a[i]);
        //@ check d != null && d.length == a.length && (\forall int i; 0 <= i < a.length; d[i] == a[i]);
        e = new BatchUpdateException("m", a);
        c = e.getUpdateCounts();
        //@ check c != null && c.length == a.length && (\forall int i; 0 <= i < a.length; c[i] == a[i]);
        e = new BatchUpdateException(a);
        c = e.getUpdateCounts();
        //@ check c != null && c.length == a.length && (\forall int i; 0 <= i < a.length; c[i] == a[i]);
    }

    public static void withCause(int[] a, Throwable cause) {
        BatchUpdateException e = new BatchUpdateException(a, cause);
        int /*@ nullable */ [] c = e.getUpdateCounts();
        //@ check c != null && c.length == a.length && (\forall int i; 0 <= i < a.length; c[i] == a[i]);
        e = new BatchUpdateException("m", a, cause);
        c = e.getUpdateCounts();
        //@ check c != null && c.length == a.length && (\forall int i; 0 <= i < a.length; c[i] == a[i]);
    }

    public static void countsLong(long[] a) {
        BatchUpdateException e = new BatchUpdateException("m", "s", 5, a, null);
        int /*@ nullable */ [] c = e.getUpdateCounts();
        long /*@ nullable */ [] d = e.getLargeUpdateCounts();
        //@ check d != null && d != a && d.length == a.length && (\forall int i; 0 <= i < a.length; d[i] == a[i]);
        //@ check c != null && c.length == a.length;
        //@ check (\forall int i; 0 <= i < a.length; 0 <= a[i] < 1000 ==> c[i] == a[i]);
    }

    public static void noCounts() {
        BatchUpdateException e = new BatchUpdateException();
        int /*@ nullable */ [] c = e.getUpdateCounts();
        long /*@ nullable */ [] d = e.getLargeUpdateCounts();
        //@ check c == null && d == null;
        e = new BatchUpdateException(new Exception());
        c = e.getUpdateCounts();
        d = e.getLargeUpdateCounts();
        //@ check c == null && d == null;
    }

    public static void fresh(int[] a) {
        BatchUpdateException e = new BatchUpdateException(a);
        int /*@ nullable */ [] c = e.getUpdateCounts();
        int /*@ nullable */ [] d = e.getUpdateCounts();
        //@ check c != d;
    }
}
