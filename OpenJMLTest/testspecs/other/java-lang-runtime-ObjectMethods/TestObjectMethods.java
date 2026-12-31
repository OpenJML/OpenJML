import java.lang.runtime.*;
import java.util.*;
import java.lang.invoke.*;

public class TestObjectMethods {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        nullName(null);
        System.out.println("DONE");
    }

    public static void nullName(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            ObjectMethods.bootstrap(MethodHandles.lookup(), z, MethodType.methodType(int.class), String.class, "");
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (Throwable e) {
        }
    }
}
