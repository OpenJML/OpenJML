import java.lang.constant.*;
import java.util.*;
import java.lang.invoke.*;

public class TestConstable {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        describe("a");
        System.out.println("DONE");
    }

    public static void describe(Constable c) {
        Object d = c.describeConstable();
        //@ check d != null;
    }
}
