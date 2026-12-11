@org.jmlspecs.annotation.NullableByDefault
public class TestThread {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc(Thread.currentThread());
        wrong_esc(Thread.currentThread());
    }

    public static void esc(Thread t) {
        //@ assume t != null;
        long id = t.threadId();
        //@ check id == t.threadId();
        boolean v = t.isVirtual();
        Thread.onSpinWait();
        //@ check v == t.isVirtual();
    }

    public static void wrong_esc(Thread t) {
        //@ assume t != null;
        long id = t.threadId();
        //@ check id != t.threadId();
        boolean v = t.isVirtual();
        Thread.onSpinWait();
        //@ check v != t.isVirtual();
    }
}
