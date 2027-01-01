import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestSwitchPoint {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        invalidate();
        guard(new SwitchPoint(), MethodHandles.constant(int.class, 3));
        nullTarget(new SwitchPoint(), null);
        nullArray(null);
        System.out.println("DONE");
    }

    public static void invalidate() {
        SwitchPoint s = new SwitchPoint();
        boolean a = s.hasBeenInvalidated();
        SwitchPoint[] l = {s};
        SwitchPoint.invalidateAll(l);
        boolean b = l[0].hasBeenInvalidated();
        //@ check !a;
    }

    public static void guard(SwitchPoint s, MethodHandle m) {
        try {
            MethodHandle g = s.guardWithTest(m, m);
            //@ check g.type().parameterCount() == m.type().parameterCount();
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullTarget(SwitchPoint s, /*@ nullable */ MethodHandle z) {
        //@ assume z == null;
        try {
            s.guardWithTest(z, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullArray(SwitchPoint /*@ nullable */ [] z) {
        //@ assume z == null;
        try {
            SwitchPoint.invalidateAll(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
