import java.lang.constant.*;
import java.util.*;
import java.lang.invoke.*;

public class TestConstantDesc {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        resolve("a");
        System.out.println("DONE");
    }

    public static void resolve(ConstantDesc c) {
        try {
            /*@ nullable */ Object d = c.resolveConstantDesc(MethodHandles.lookup());
            boolean b = d == null || d != null;
            //@ check b;
        } catch (ReflectiveOperationException e) {
        }
    }
}
