import java.util.TimerTask;

public class TestTimerTask {

    static class Task extends TimerTask {
        //@ public normal_behavior
        //-RAC@   ensures _state == VIRGIN;
        //@ pure
        public Task() {}

        //@ also public normal_behavior
        //@   assignable \nothing;
        public void run() {}
    }

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        cancel();
        wrong_cancel_1();
        wrong_cancel_2();
        System.out.println("DONE");
    }

    public static void cancel() {
        Task t = new Task();
        TimerTask tt = t;
        Runnable r = t;
        boolean b = t.cancel();
        //@ check !b;
        boolean c = t.cancel();
        //@ check !c;
        long n = t.scheduledExecutionTime();
    }

    public static void wrong_cancel_1() {
        Task t = new Task();
        boolean b = t.cancel();
        //@ check b;
    }

    public static void wrong_cancel_2() {
        Task t = new Task();
        boolean b = t.cancel();
        boolean c = t.cancel();
        //@ check c;
    }
}
