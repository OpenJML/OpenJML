import java.lang.constant.*;
import java.util.*;
import java.lang.invoke.*;

public class TestModuleDesc {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        nullName(null);
        System.out.println("DONE");
    }

    public static void create() {
        try {
            ModuleDesc a = ModuleDesc.of("m");
            boolean b = a.name().equals("m");
            boolean e = a.equals(null);
            //@ check b && !e;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullName(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            ModuleDesc.of(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }
}
