// Ordinary calls that satisfy the recommends clauses of library specs get no warning
import java.util.*;

class Test {
  static void list() { List<Integer> l = new ArrayList<>(); l.add(1); Iterator<Integer> it = l.iterator(); it.next(); }
  static void listSize(List<Integer> l) { if (l.size() > 0) { Iterator<Integer> it = l.iterator(); it.next(); } }
  static void subList() {
    List<Integer> l = new ArrayList<>(); l.add(1); l.add(2);
    List<Integer> v = l.subList(0,1); Iterator<Integer> it = v.iterator(); it.next();
  }
  static void collection(Collection<Integer> c) { if (!c.isEmpty()) { Iterator<Integer> it = c.iterator(); it.next(); } }
  static void hasNext(Set<Integer> s) { Iterator<Integer> it = s.iterator(); if (it.hasNext()) it.next(); }
  static void setSize(Set<Integer> s) { if (s.size() == 1) s.iterator().next(); }
  static void keys(Map<String,Integer> m) { if (!m.isEmpty()) { m.keySet().iterator().next(); } }
  static void values(Map<String,Integer> m) { if (!m.isEmpty()) { m.values().iterator().next(); m.entrySet().iterator().next(); } }
  static void empty(Set<Integer> s) {
    if (s.size() == 0) {
      boolean b = s.iterator().hasNext();
      //@ check !b;
    }
  }
  static void wrong_empty() { Iterator<Integer> it = new ArrayList<Integer>().iterator(); it.next(); } // ERROR
  static void wrong_unknown(List<Integer> l) { l.iterator().next(); } // ERROR
  static void wrong_feasible(List<Integer> l) {
    if (l.size() > 0) {
      Iterator<Integer> it = l.iterator(); it.next();
      //@ check false; // ERROR
    }
  }

  // An empty key is found before a null value
  static void property() {
    try {
      System.setProperty("", null);
      //@ unreachable;
    } catch (IllegalArgumentException e) {}
  }
  static void wrong_property() {
    try {
      System.setProperty("k", null); // ERROR
    } catch (IllegalArgumentException e) {}
  }
}
