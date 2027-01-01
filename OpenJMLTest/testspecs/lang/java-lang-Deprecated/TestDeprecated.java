import java.lang.*;
import java.util.*;

public class TestDeprecated {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        elements(Old.class.getAnnotation(Deprecated.class));
        System.out.println("DONE");
    }

    @Deprecated(since = "3", forRemoval = false)
    static class Old { }

    @Deprecated(since = "3", forRemoval = false)

    public static void elements(Deprecated d) {
        String s = d.since();
        boolean b = d.forRemoval();
        //@ check s != null;
    }
}
