import java.nio.channels.*;

public class TestCompletionHandler {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        handle();
        wrong_handle_1();
        wrong_handle_2();
        handler(new Count());
        wrong_handler(new Count());
        System.out.println("DONE");
    }

    static class Count implements CompletionHandler<Integer, String> {
        //@ spec_public
        private int n;
        //@ also public normal_behavior
        //@   assignable n;
        //@   ensures n == 1;
        public void completed(/*@ nullable */ Integer result, /*@ nullable */ String attachment) { n = 1; }
        //@ also public normal_behavior
        //@   assignable n;
        //@   ensures n == 2;
        public void failed(Throwable exc, /*@ nullable */ String attachment) { n = 2; }
    }

    public static void handle() {
        Count c = new Count();
        c.completed(1, null);
        //@ check c.n == 1;
        c.failed(new Exception(), "a");
        //@ check c.n == 2;
    }

    public static void wrong_handle_1() {
        Count c = new Count();
        c.completed(1, null);
        //@ check c.n != 1;
    }

    public static void wrong_handle_2() {
        Count c = new Count();
        c.completed(1, null);
        c.failed(new Exception(), "a");
        //@ check c.n != 2;
    }

    public static void handler(CompletionHandler<Integer, String> h) {
        h.completed(1, "a");
        h.failed(new Exception(), null);
        //@ check h != null;
    }

    public static void wrong_handler(CompletionHandler<Integer, String> h) {
        h.completed(1, "a");
        h.failed(new Exception(), null);
        //@ check h == null;
    }
}
