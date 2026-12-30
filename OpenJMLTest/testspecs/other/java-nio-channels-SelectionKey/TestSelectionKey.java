import java.nio.channels.*;

public class TestSelectionKey {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        attachment(key(), "a");
        wrong_attachment_1(key(), "a");
        wrong_attachment_2(key(), "a");
        interest(key());
        wrong_interest_1(key());
        wrong_interest_2(key());
        ready(key());
        wrong_ready_1(key());
        wrong_ready_2(key());
        cancel(key());
        wrong_cancel_1(key());
        wrong_cancel_2(key());
        query(key());
        wrong_query_1(key());
        wrong_query_2(key());
        readiness(key());
        wrong_readiness(key());
        removeInterest(key());
        wrong_removeInterest(key());
        cancelledOps(key());
        cancelledQueries(key());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static SelectionKey key() throws java.io.IOException {
        SocketChannel c = SocketChannel.open();
        c.configureBlocking(false);
        return c.register(Selector.open(), SelectionKey.OP_CONNECT);
    }

    // Calls the protected constructor
    abstract static class MySelectionKey extends SelectionKey {
        public MySelectionKey() {
            super();
            //@ check this != null;
        }
    }

    public static void attachment(SelectionKey k, Object o) throws java.io.IOException {
        k.attach(o);
        /*@ nullable */ Object p = k.attach(null);
        //@ check p == o;
        /*@ nullable */ Object r = k.attachment();
        //@ check r == null;
    }

    public static void interest(SelectionKey k) throws java.io.IOException {
        if (!k.isValid()) return;
        k.interestOps(0);
        int n = k.interestOps();
        //@ check n == 0;
        n = k.interestOpsOr(SelectionKey.OP_READ);
        //@ check n == 0;
    }

    public static void ready(SelectionKey k) throws java.io.IOException {
        if (!k.isValid()) return;
        int n = k.readyOps();
        boolean r = k.isReadable(), w = k.isWritable();
        //@ check n == 0 ==> !r & !w;
        //@ check n == SelectionKey.OP_READ + SelectionKey.OP_WRITE ==> r & w;
    }

    public static void cancel(SelectionKey k) throws java.io.IOException {
        k.cancel();
        boolean b = k.isValid();
        //@ check !b;
        boolean thrown = false;
        try { k.interestOps(); } catch (CancelledKeyException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_attachment_1(SelectionKey k, Object o) throws java.io.IOException {
        k.attach(o);
        /*@ nullable */ Object p = k.attach(null);
        //@ check p != o;
    }

    public static void wrong_attachment_2(SelectionKey k, Object o) throws java.io.IOException {
        k.attach(o);
        /*@ nullable */ Object p = k.attach(null);
        /*@ nullable */ Object r = k.attachment();
        //@ check r != null;
    }

    public static void wrong_interest_1(SelectionKey k) throws java.io.IOException {
        if (!k.isValid()) return;
        k.interestOps(0);
        int n = k.interestOps();
        //@ check n != 0;
    }

    public static void wrong_interest_2(SelectionKey k) throws java.io.IOException {
        if (!k.isValid()) return;
        k.interestOps(0);
        int n = k.interestOps();
        n = k.interestOpsOr(SelectionKey.OP_READ);
        //@ check n != 0;
    }

    public static void wrong_ready_1(SelectionKey k) throws java.io.IOException {
        if (!k.isValid()) return;
        int n = k.readyOps();
        boolean r = k.isReadable(), w = k.isWritable();
        //@ check !(n == 0 ==> !r & !w);
    }

    public static void wrong_ready_2(SelectionKey k) throws java.io.IOException {
        if (!k.isValid()) return;
        int n = k.readyOps();
        boolean r = k.isReadable(), w = k.isWritable();
        //@ check !(n == SelectionKey.OP_READ + SelectionKey.OP_WRITE ==> r & w);
    }

    public static void wrong_cancel_1(SelectionKey k) throws java.io.IOException {
        k.cancel();
        boolean b = k.isValid();
        //@ check b;
    }

    public static void wrong_cancel_2(SelectionKey k) throws java.io.IOException {
        k.cancel();
        boolean b = k.isValid();
        boolean thrown = false;
        try { k.interestOps(); } catch (CancelledKeyException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void query(SelectionKey k) throws java.io.IOException {
        SelectableChannel c = k.channel();
        //@ check c == k.channel();
        Selector s = k.selector();
        //@ check s == k.selector();
    }

    public static void readiness(SelectionKey k) throws java.io.IOException {
        if (!k.isValid()) return;
        int n = k.readyOps();
        boolean a = k.isAcceptable(), c = k.isConnectable();
        //@ check n == 0 ==> !a & !c;
    }

    public static void removeInterest(SelectionKey k) throws java.io.IOException {
        if (!k.isValid()) return;
        int m = k.interestOps(), n = k.interestOpsAnd(0);
        //@ check n == m;
    }

    public static void wrong_query_1(SelectionKey k) throws java.io.IOException {
        SelectableChannel c = k.channel();
        //@ check c != k.channel();
    }

    public static void wrong_query_2(SelectionKey k) throws java.io.IOException {
        SelectableChannel c = k.channel();
        Selector s = k.selector();
        //@ check s != k.selector();
    }

    public static void wrong_readiness(SelectionKey k) throws java.io.IOException {
        if (!k.isValid()) return;
        int n = k.readyOps();
        boolean a = k.isAcceptable(), c = k.isConnectable();
        //@ check !(n == 0 ==> !a & !c);
    }

    public static void wrong_removeInterest(SelectionKey k) throws java.io.IOException {
        if (!k.isValid()) return;
        int m = k.interestOps(), n = k.interestOpsAnd(0);
        //@ check n != m;
    }

    public static void cancelledOps(SelectionKey k) throws java.io.IOException {
        k.cancel();
        boolean t0 = false;
        try { int i = k.interestOpsOr(1); } catch (CancelledKeyException e) { t0 = true; }
        boolean t1 = false;
        try { int j = k.interestOpsAnd(1); } catch (CancelledKeyException e) { t1 = true; }
        boolean t2 = false;
        try { int l = k.readyOps(); } catch (CancelledKeyException e) { t2 = true; }
        //@ check t0 & t1 & t2;
    }

    public static void cancelledQueries(SelectionKey k) throws java.io.IOException {
        k.cancel();
        boolean t0 = false;
        try { boolean a = k.isReadable(); } catch (CancelledKeyException e) { t0 = true; }
        boolean t1 = false;
        try { boolean b = k.isWritable(); } catch (CancelledKeyException e) { t1 = true; }
        boolean t2 = false;
        try { boolean c = k.isConnectable(); } catch (CancelledKeyException e) { t2 = true; }
        boolean t3 = false;
        try { boolean d = k.isAcceptable(); } catch (CancelledKeyException e) { t3 = true; }
        //@ check t0 & t1 & t2 & t3;
    }
}
