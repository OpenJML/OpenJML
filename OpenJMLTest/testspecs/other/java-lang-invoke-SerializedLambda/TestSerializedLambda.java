import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;

public class TestSerializedLambda {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        argumentOut(new SerializedLambda(String.class, "a", "b", "c", 6, "d", "e", "f", "g", new Object[]{"x"}));
        nullArguments(null);
        System.out.println("DONE");
    }

    public static void create() {
        SerializedLambda s = new SerializedLambda(String.class, "a", "b", "c", 6, "d", "e", "f", "g", new Object[]{"x"});
        //@ check s.getFunctionalInterfaceClass() == "a" && s.getFunctionalInterfaceMethodName() == "b" && s.getFunctionalInterfaceMethodSignature() == "c" && s.getImplMethodKind() == 6;
        //@ check s.getImplClass() == "d" && s.getImplMethodName() == "e" && s.getImplMethodSignature() == "f" && s.getInstantiatedMethodType() == "g" && s.getCapturedArgCount() == 1;
        /*@ nullable */ Object x = s.getCapturedArg(0);
        String c = s.getCapturingClass();
        String t = s.toString();
        //@ check c != null && t != null;
    }

    public static void argumentOut(SerializedLambda s) {
        try {
            s.getCapturedArg(s.getCapturedArgCount());
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void nullArguments(Object /*@ nullable */ [] z) {
        //@ assume z == null;
        try {
            new SerializedLambda(String.class, "a", "b", "c", 6, "d", "e", "f", "g", z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
