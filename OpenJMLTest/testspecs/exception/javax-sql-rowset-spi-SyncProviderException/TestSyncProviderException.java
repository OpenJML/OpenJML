import java.sql.SQLException;
import javax.sql.rowset.spi.*;

public class TestSyncProviderException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        constant();
        resolver(proxy(), proxy());
        defaultResolver();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        SyncProviderException obj = new SyncProviderException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //@ check obj.getSQLState() == null;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        //-RAC@ check obj.syncResolver == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String(/*@ nullable */ String msg) {
        SyncProviderException obj = new SyncProviderException(msg);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (msg == null ? msg0 == null : msg.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getSQLState() == null;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        //-RAC@ check obj.syncResolver == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        java.sql.SQLException obj = new SyncProviderException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }

    @org.jmlspecs.annotation.SkipEsc
    static SyncResolver proxy() {
        return (SyncResolver) java.lang.reflect.Proxy.newProxyInstance(SyncResolver.class.getClassLoader(), new Class<?>[]{ SyncResolver.class }, (p, m, a) -> null);
    }

    public static void resolver(SyncResolver r, SyncResolver q) {
        SyncProviderException e = new SyncProviderException(r);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null && e.getCause() == null && e.getErrorCode() == 0;
        /*@ nullable */ SyncResolver s = e.getSyncResolver();
        //@ check s == r;
        e.setSyncResolver(q);
        s = e.getSyncResolver();
        //@ check s == q;
        boolean thrown = false;
        try { e.setSyncResolver(null); } catch (IllegalArgumentException x) { thrown = true; }
        //@ check thrown;
        s = e.getSyncResolver();
        //@ check s == q;
    }

    public static void defaultResolver() {
        SyncProviderException e = new SyncProviderException("m");
        /*@ nullable */ SyncResolver s = e.getSyncResolver();
        /*@ nullable */ SyncResolver t = e.getSyncResolver();
        //@ check s != null ==> s == t;
    }
}
