import java.lang.ref.*;
import java.util.*;
import java.util.concurrent.ThreadFactory;

public class TestCleaner {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        clean(Cleaner.create(), new Object());
        nullObject(Cleaner.create(), null);
        nullAction(Cleaner.create(), null);
        nullFactory(null);
        System.out.println("DONE");
    }

    public static void clean(Cleaner c, Object x) {
        try {
            Cleaner.Cleanable a = c.register(x, () -> { });
            Cleaner.Cleanable b = c.register(x, () -> { });
            //@ check a != b;
            a.clean();
        } catch (RuntimeException e) {
        }
    }

    public static void nullObject(Cleaner c, /*@ nullable */ Object z) {
        //@ assume z == null;
        try {
            c.register(z, () -> { });
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullAction(Cleaner c, /*@ nullable */ Runnable z) {
        //@ assume z == null;
        try {
            c.register(c, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullFactory(/*@ nullable */ ThreadFactory z) {
        //@ assume z == null;
        try {
            Cleaner.create(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalThreadStateException e) {
        }
    }
}
