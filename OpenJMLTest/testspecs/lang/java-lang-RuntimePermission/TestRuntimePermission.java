import java.lang.*;
import java.util.*;

public class TestRuntimePermission {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        nullName(null);
        emptyName();
        System.out.println("DONE");
    }

    public static void create() {
        RuntimePermission a = new RuntimePermission("exitVM");
        RuntimePermission b = new RuntimePermission("exitVM", null);
        //@ check a != b;
    }

    public static void nullName(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            new RuntimePermission(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void emptyName() {
        try {
            new RuntimePermission("");
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
