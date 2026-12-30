import java.util.Set;

public class TestJava {
    //@ public normal_behavior
    //@   ensures true;
    public static void badDuplicate() {
        Set<String> s = Set.of("a", "a");
    }

    public static void badCatch() {
        try {
            Set<String> s = Set.of("a", "a");
        } catch (IllegalArgumentException e) {
            //@ assert false;
        }
    }

    public static void ok() {
        Set<String> s = Set.of("a", "b");
        //@ assert s.size() == 2;
    }
}
