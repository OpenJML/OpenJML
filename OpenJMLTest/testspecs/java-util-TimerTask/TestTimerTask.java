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
        System.out.println("DONE");
    }

    public static void cancel() {
        Task t = new Task();
        TimerTask tt = t;
        Runnable r = t;
        boolean b = t.cancel();
        //@ assert !b;
        boolean c = t.cancel();
        //@ assert !c;
        long n = t.scheduledExecutionTime();
    }
}
