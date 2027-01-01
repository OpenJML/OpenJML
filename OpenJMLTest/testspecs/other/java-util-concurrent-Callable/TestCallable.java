import java.util.concurrent.*;

public class TestCallable {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        call(() -> "v");
        System.out.println("DONE");
    }

    public static void call(Callable<Object> c) {
        int k = 0;
        /*@ nullable */ Object o = null;
        try { o = c.call(); k = 1; } catch (Exception e) { k = 1; }
        //@ check k == 1;
    }
}
