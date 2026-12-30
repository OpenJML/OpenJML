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
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static SelectionKey key() throws java.io.IOException {
        Pipe.SourceChannel c = Pipe.open().source();
        c.configureBlocking(false);
        return c.register(Selector.open(), SelectionKey.OP_READ);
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
}
