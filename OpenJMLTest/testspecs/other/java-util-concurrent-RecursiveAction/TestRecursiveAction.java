import java.util.concurrent.*;

public class TestRecursiveAction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        invoke();
        System.out.println("DONE");
    }

    static class Action extends RecursiveAction {
        //@ public normal_behavior
        //-RAC@   ensures !done;
        //@ pure
        public Action() { }

        protected void compute() { }
    }

    public static void invoke() {
        Action a = new Action();
        /*@ nullable */ Object r = a.getRawResult();
        //@ check r == null;
        try {
            a.invoke();
            boolean d = a.isDone();
            //@ check d;
        } catch (RuntimeException e) {
        }
    }
}
