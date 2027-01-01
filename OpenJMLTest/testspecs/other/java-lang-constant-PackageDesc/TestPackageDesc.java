import java.lang.constant.*;
import java.util.*;
import java.lang.invoke.*;

public class TestPackageDesc {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        nullName(null);
        System.out.println("DONE");
    }

    public static void create() {
        try {
            PackageDesc a = PackageDesc.of("p.q");
            PackageDesc c = PackageDesc.ofInternalName("p/q");
            boolean b = a.name().equals("p.q");
            boolean d = c.internalName().equals("p/q");
            boolean e = a.equals(null);
            //@ check b && d && !e;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullName(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            PackageDesc.of(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }
}
