import java.util.*;

// removeAll changes this set, not its argument (#1531)
public class Test {

    //@ requires !s.nullQueryThrows && !c.nullQueryThrows && c != s && s.contains(a) && c.contains(a);
    public static void removed(Set<String> s, Set<String> c, String a) {
        s.removeAll(c);
        //@ check !s.contains(a);
        //@ check false; // ERROR
    }

    //@ requires !s.nullQueryThrows && !c.nullQueryThrows && c != s && s.contains(a) && !c.contains(a);
    public static void kept(Set<String> s, Set<String> c, String a) {
        s.removeAll(c);
        //@ check s.contains(a);
        //@ check false; // ERROR
    }
}
