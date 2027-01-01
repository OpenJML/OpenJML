import java.lang.reflect.*;
import java.util.*;

public class TestReflectPermission {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        nullName(null);
        emptyName();
        System.out.println("DONE");
    }

    public static void create() {
        ReflectPermission a = new ReflectPermission("suppressAccessChecks");
        ReflectPermission b = new ReflectPermission("suppressAccessChecks", null);
        //@ check a != b;
    }

    public static void nullName(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            new ReflectPermission(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void emptyName() {
        try {
            new ReflectPermission("");
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
