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
        wrong_cancelUnscheduled_1();
        wrong_cancelUnscheduled_2();
        badArguments();
        System.out.println("DONE");
    }

    public static void cancelUnscheduled() {
        Task t = new Task();
        boolean b = t.cancel();
        //@ check !b;
        boolean c = t.cancel();
        //@ check !c;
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

    public static void wrong_cancelUnscheduled_1() {
        Task t = new Task();
        boolean b = t.cancel();
        //@ check b;
    }

    public static void wrong_cancelUnscheduled_2() {
        Task t = new Task();
        boolean b = t.cancel();
        boolean c = t.cancel();
        //@ check c;
    }
}
