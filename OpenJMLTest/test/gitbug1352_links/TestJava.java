// Views are linked to the collection or map they show: precision, frames and nested views (#1352)
import java.util.*;

public class TestJava {

    // ---- subList
  static void clearView() { List<Integer> l = new ArrayList<>(); l.add(1); l.add(2);
    l.subList(0, 1).clear(); int n = l.size();
    //@ check n == 2; // ERROR
  }
  static void addView() { List<Integer> l = new ArrayList<>(); l.add(1); l.add(2);
    List<Integer> v = l.subList(0, 1); v.add(3); int n = l.size();
    //@ check n == 2; // ERROR
  }
  static void iterView() { List<Integer> l = new ArrayList<>(); l.add(1); l.add(2);
    Iterator<Integer> it = l.subList(0, 1).iterator(); it.next(); it.remove(); int n = l.size();
    //@ check n == 2; // ERROR
  }
  static void nested() { List<Integer> l = new ArrayList<>(); l.add(1); l.add(2);
    l.subList(0, 2).subList(0, 1).clear(); int n = l.size();
    //@ check n == 2; // ERROR
  }
  static void readOnly() { List<Integer> l = new ArrayList<>(); l.add(1); l.add(2);
    List<Integer> v = l.subList(0, 1); int k = v.size(); int n = l.size();
    //@ check n == 2; // OK
    //@ check k == 1; // OK
  }
  static void unrelated() { List<Integer> l = new ArrayList<>(); l.add(1); List<Integer> k = new ArrayList<>();
    k.add(7); int n = l.size();
    //@ check n == 1; // OK
  }

    // ---- views of maps
  //@ assignable m.objectState;
  static void frameOK(Map<String,Integer> m) { m.keySet().clear(); } // OK
  //@ assignable \nothing;
  static void frameBad(Map<String,Integer> m) { m.keySet().clear(); } // ERROR
  //@ requires k != m && m.size() == 1;
  static void two(Map<String,Integer> m, Map<String,Integer> k) { k.keySet().clear();
    //@ check m.size() == 1; // OK
  }
  static void newMapAndList() { Map<String,Integer> m = new HashMap<>(); m.put("a", 1); List<Integer> l = new ArrayList<>(); l.add(1);
    //@ check m.size() == 1; // OK
    //@ check l.size() == 1; // OK
  }
  static void newMapKeySet() { Map<String,Integer> m = new HashMap<>(); m.put("a", 1); m.keySet().clear(); int n = m.size();
    //@ check n == 1; // ERROR
  }
  //@ requires m.size() == 1;
  static void entryIter(Map<String,Integer> m) { Iterator<Map.Entry<String,Integer>> it = m.entrySet().iterator(); if (it.hasNext()) { it.next(); it.remove();
    //@ check m.size() == 1; // ERROR
  } }
  //@ requires m.size() == 1 && l.size() == 1;
  static void mapAndList(Map<String,Integer> m, List<Integer> l) { l.add(3);
    //@ check m.size() == 1; // OK
  }

    // ---- unrelated collections
  static void newSet() { Map<String,Integer> m = new HashMap<>(); Set<String> s = new HashSet<>(); s.add("x"); m.put("a", 1);
    //@ check s.size() == 1; // OK
  }
  //@ requires s.size() == 1;
  static void hashSetParam(Map<String,Integer> m, HashSet<String> s) { m.clear();
    //@ check s.size() == 1; // OK
  }
  //@ requires l.size() == 1;
  static void listParam(Map<String,Integer> m, List<String> l) { m.clear();
    //@ check l.size() == 1; // OK
  }
  //@ requires s.size() == 1 && s.viewedMap == null;
  static void setParam(Map<String,Integer> m, Set<String> s) { m.clear();
    //@ check s.size() == 1; // OK
  }
  //@ requires s.size() == 1;
  static void setParamBad(Map<String,Integer> m, Set<String> s) { m.clear();
    //@ check s.size() == 1; // ERROR
  }
  //@ requires m.size() == 1;
  static void viewToView(Map<String,Integer> m) { Collection<Integer> v = m.values(); m.keySet().clear();
    //@ check v.size() == 1; // ERROR
  }
  //@ requires l.size() == 2;
  static void three(List<Integer> l) { l.subList(0,2).subList(0,2).subList(0,1).clear();
    //@ check l.size() == 2; // ERROR
  }

    // ---- elements: the change does not reach a String, though the set may be a view of a view
  static void equalElement(Set<String> s, String a, String b) {
    //@ assume a.equals(b);
    s.add(a);
    //@ check s.contains(b); // OK
  }
}
