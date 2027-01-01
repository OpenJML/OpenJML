import java.lang.reflect.*;
import java.util.*;

public class TestAccessFlag {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(AccessFlag.PUBLIC);
        fromMask();
        nullVersion(AccessFlag.PUBLIC, null);
        nullLocation(null);
        System.out.println("DONE");
    }

    public static void query(AccessFlag f) {
        int a = f.mask();
        boolean s = f.sourceModifier();
        Set<AccessFlag.Location> x = f.locations();
        Set<AccessFlag.Location> y = f.locations(ClassFileFormatVersion.RELEASE_8);
        //@ check a >= 1 && x != null && y != null;
    }

    public static void fromMask() {
        try {
            Set<AccessFlag> a = AccessFlag.maskToAccessFlags(Modifier.PUBLIC, AccessFlag.Location.CLASS);
            //@ check a != null;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullVersion(AccessFlag f, /*@ nullable */ ClassFileFormatVersion z) {
        //@ assume z == null;
        try {
            f.locations(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullLocation(/*@ nullable */ AccessFlag.Location z) {
        //@ assume z == null;
        try {
            AccessFlag.maskToAccessFlags(1, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }
}
