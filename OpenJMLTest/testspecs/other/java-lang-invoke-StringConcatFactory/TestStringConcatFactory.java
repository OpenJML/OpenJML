import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestStringConcatFactory {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        nullType(null);
        System.out.println("DONE");
    }

    public static void create() {
        try {
            CallSite c = StringConcatFactory.makeConcat(MethodHandles.lookup(), "x", MethodType.methodType(String.class, String.class, String.class));
            CallSite d = StringConcatFactory.makeConcatWithConstants(MethodHandles.lookup(), "x", MethodType.methodType(String.class, String.class, String.class), "a\1\1");
            //@ check c != null && d != null;
        } catch (StringConcatException e) {
        }
    }

    public static void nullType(/*@ nullable */ MethodType z) {
        //@ assume z == null;
        try {
            StringConcatFactory.makeConcat(MethodHandles.lookup(), "x", z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (StringConcatException e) {
        }
    }
}
