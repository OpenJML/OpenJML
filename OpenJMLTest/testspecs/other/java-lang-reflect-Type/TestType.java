import java.lang.reflect.*;
import java.util.*;

public class TestType {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        name(String.class);
        System.out.println("DONE");
    }

    public static void name(Type y) {
        String a = y.getTypeName();
        //@ check a != null;
    }
}
