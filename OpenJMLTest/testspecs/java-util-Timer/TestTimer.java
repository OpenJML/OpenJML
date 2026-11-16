import java.util.Timer;
import java.util.TimerTask;

public class TestTimer {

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
        cancelUnscheduled();
        badArguments();
        System.out.println("DONE");
    }

    public static void cancelUnscheduled() {
        Task t = new Task();
        boolean b = t.cancel();
        //@ assert !b;
        boolean c = t.cancel();
        //@ assert !c;
    }

    public static void badArguments() {
        Timer timer = new Timer(true);
        Task t = new Task();
        try {
            timer.schedule(t, -1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            timer.schedule(t, 10, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            timer.schedule(null, 10);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        timer.cancel();
        try {
            timer.schedule(t, 10);
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }
}
