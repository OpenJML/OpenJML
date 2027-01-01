import java.lang.*;
import java.util.*;

public class TestBooleanConstant {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants(true, (byte)1, (short)2);
        System.out.println("DONE");
    }

    public static void constants(Boolean b, Byte c, Short s) {
        boolean x = b.describeConstable().isPresent();
        boolean y = c.describeConstable().isPresent();
        boolean z = s.describeConstable().isPresent();
        //@ check x && y && z;
    }
}
