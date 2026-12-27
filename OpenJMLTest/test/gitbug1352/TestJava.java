// Removal through an iterator or a view (subList, keySet, values, entrySet) changes the underlying collection (#1352)
import java.util.*;

public class TestJava {

    //@ requires l.size() == 1;
    public static void iteratorRemove(List<Integer> l) {
        Iterator<Integer> it = l.iterator();
        if (it.hasNext()) {
            it.next();
            it.remove();
            //@ check l.size() == 1; // ERROR
        }
    }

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

    //@ requires l.size() == 1;
    public static void iteratorNext(List<Integer> l) {
        Iterator<Integer> it = l.iterator();
        if (it.hasNext()) {
            it.next();
            //@ check l.size() == 1; // OK: only remove changes the list
        }
    }

    //@ requires l.size() == 2;
    public static void subListSize(List<Integer> l) {
        int n = l.subList(0, 1).size();
        //@ check n == 1 && l.size() == 2; // OK: no change
    }
}
