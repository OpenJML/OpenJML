import java.lang.runtime.*;
import java.util.*;
import java.lang.invoke.*;

public class TestSwitchBootstraps {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        nullType(null);
        System.out.println("DONE");
    }

    public static void create() {
        try {
            CallSite c = SwitchBootstraps.typeSwitch(MethodHandles.lookup(), "x", MethodType.methodType(int.class, Object.class, int.class), "a");
            //@ check c != null;
        } catch (NullPointerException | IllegalArgumentException e) {
        }
    }

    public static void nullType(/*@ nullable */ MethodType z) {
        //@ assume z == null;
        try {
            SwitchBootstraps.typeSwitch(MethodHandles.lookup(), "x", z, "a");
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }
}
