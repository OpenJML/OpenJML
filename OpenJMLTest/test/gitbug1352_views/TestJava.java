// Removal through a view (subList, keySet, values, entrySet) changes the underlying collection (#1352)
import java.util.*;

public class TestJava {

    //@ requires l.size() == 2;
    public static void subListClear(List<Integer> l) {
        l.subList(0, 1).clear();
        //@ check l.size() == 2; // ERROR
    }

    //@ requires m.size() == 1;
    public static void keySetClear(Map<String,Integer> m) {
        m.keySet().clear();
        //@ check m.size() == 1; // ERROR
    }

    //@ requires m.size() == 1;
    public static void valuesClear(Map<String,Integer> m) {
        m.values().clear();
        //@ check m.size() == 1; // ERROR
    }

    //@ requires m.size() == 1;
    public static void entrySetClear(Map<String,Integer> m) {
        m.entrySet().clear();
        //@ check m.size() == 1; // ERROR
    }

    //@ requires m.size() == 1;
    public static void mapClear(Map<String,Integer> m) {
        m.clear();
        //@ check m.size() == 1; // ERROR
    }

    //@ requires l.size() == 2;
    public static void subListSize(List<Integer> l) {
        int n = l.subList(0, 1).size();
        //@ check n == 1 && l.size() == 2; // OK: no change
    }

    //@ requires m.size() == 1;
    public static void keySetIteratorRemove(Map<String,Integer> m) {
        Iterator<String> it = m.keySet().iterator();
        if (it.hasNext()) {
            it.next();
            it.remove();
            //@ check m.size() == 1; // ERROR
        }
    }

    //@ requires m.size() == 1;
    public static void mapClearView(Map<String,Integer> m) {
        Set<String> s = m.keySet();
        m.clear();
        //@ check s.size() == 1; // ERROR
    }
}
