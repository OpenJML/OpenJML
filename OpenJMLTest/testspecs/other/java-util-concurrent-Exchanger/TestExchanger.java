import java.util.concurrent.*;

public class TestExchanger {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        exchange();
        System.out.println("DONE");
    }

    public static void exchange() {
        Exchanger<Object> x = new Exchanger<>();
        boolean b = false;
        try { /*@ nullable */ Object o = x.exchange(null, 1L, TimeUnit.NANOSECONDS); b = true; } catch (InterruptedException | TimeoutException e) { b = true; }
        //@ check b;
    }
}
