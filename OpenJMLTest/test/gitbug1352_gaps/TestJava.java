// Changes reach every view: existing subLists, longer chains of views, and the array of Arrays.asList (#1352).
// A report is expected in each method bad*, and none in the methods ok*
import java.util.*;

public class TestJava {

    // ---- lists and their subLists
  static void badSetSub() { List<Integer> l = new ArrayList<>(); l.add(1); l.add(2); List<Integer> s = l.subList(0, 1); l.set(0, 9);
    //@ check s.get(0) == 1;
  }
  static void badSiblings() { List<Integer> l = new ArrayList<>(); l.add(1); l.add(2); List<Integer> s = l.subList(0, 1); List<Integer> t = l.subList(0, 1); s.set(0, 9);
    //@ check t.get(0) == 1;
  }
  static void badChain3() { List<Integer> l = new ArrayList<>(); l.add(1); l.add(2); l.add(3); l.subList(0, 3).subList(0, 2).subList(0, 1).clear();
    //@ check l.size() == 3;
  }
  static void badChain4() { List<Integer> l = new ArrayList<>(); l.add(1); l.add(2); l.add(3); l.subList(0, 3).subList(0, 3).subList(0, 2).subList(0, 1).clear();
    //@ check l.size() == 3;
  }
  //@ requires p.size() == 1 && l.viewed == null && p != l;
  static void badListParams(List<Integer> p, List<Integer> l) { l.add(1); // p may be a view of l
    //@ check p.size() == 1;
  }
  //@ requires p.size() == 1;
  static void okFreshList(List<Integer> p) { List<Integer> l = new ArrayList<>(); l.add(1);
    //@ check p.size() == 1;
  }
  //@ requires p.size() == 1;
  static void okFreshListLinked(List<Integer> p) { List<Integer> l = new LinkedList<>(); l.add(1); l.add(2);
    //@ check p.size() == 1;
  }
  //@ requires p.size() == 1 && l != p;
  static void okArrayLists(ArrayList<Integer> p, ArrayList<Integer> l) { l.add(1);
    //@ check p.size() == 1;
  }
  //@ requires p.size() == 1;
  static void okArrayListParam(ArrayList<Integer> p) { List<Integer> l = new ArrayList<>(); l.add(1);
    //@ check p.size() == 1;
  }
  //@ requires p.size() == 1 && p.viewed == null && l.viewed == null && p != l;
  static void okListParams(List<Integer> p, List<Integer> l) { l.add(1);
    //@ check p.size() == 1;
  }
  List<Integer> f = new ArrayList<>();
  //@ requires f.size() == 1;
  void okField() { List<Integer> l = new ArrayList<>(); l.add(1);
    //@ check f.size() == 1;
  }
  //@ requires p.size() == 3;
  static void okLoop(List<Integer> p) { List<Integer> l = new ArrayList<>();
    //@ maintaining 0 <= i <= p.size() && p.size() == 3 && l.size() == i;
    //@ loop_modifies l.values;
    //@ decreases p.size() - i;
    for (int i = 0; i < p.size(); i++) l.add(p.get(i));
    //@ check p.size() == 3 && l.size() == 3;
  }
  static void okSameFrame(List<Integer> l) { l.add(1); l.add(2);
    //@ check l.get(l.size()-1) == 2;
  }
  //@ assignable l.values;
  static void okViewFrame(List<Integer> l) { if (l.size() > 1) l.subList(0, 1).clear(); }

    // ---- lists from Arrays.asList and their arrays
  static void badSet() { Integer[] a = {1, 2}; List<Integer> l = Arrays.asList(a); l.set(0, 9);
    //@ check a[0] == 1;
  }
  static void badWrite() { Integer[] a = {1, 2}; List<Integer> l = Arrays.asList(a); a[0] = 9;
    //@ check l.get(0) == 1;
  }
  static void badSub() { Integer[] a = {1, 2}; List<Integer> l = Arrays.asList(a).subList(0, 1); l.set(0, 9);
    //@ check a[0] == 1;
  }
  static void badSubWrite() { Integer[] a = {1, 2}; List<Integer> l = Arrays.asList(a).subList(0, 1); a[0] = 9;
    //@ check l.get(0) == 1;
  }
  static void badTwo() { Integer[] a = {1, 2}; List<Integer> l = Arrays.asList(a); List<Integer> k = Arrays.asList(a); l.set(0, 9);
    //@ check k.get(0) == 1;
  }
  static void badFill() { Integer[] a = {1, 2}; List<Integer> l = Arrays.asList(a); Arrays.fill(a, 9);
    //@ check l.get(0) == 1;
  }
  static void badLoop() { Integer[] a = {1, 2}; List<Integer> l = Arrays.asList(a);
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies a[*];
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) a[i] = 9;
    //@ check l.get(0) == 1;
  }
  static void badLoopSub() { List<Integer> l = new ArrayList<>(); l.add(1); l.add(2); List<Integer> s = l.subList(0, 1);
    //@ maintaining 0 <= i <= 2;
    //@ loop_modifies l.values;
    //@ decreases 2 - i;
    for (int i = 0; i < 2; i++) {} // the loop_modifies clause alone counts; z3 may time out if the body is l.add(9) (#1448)
    //@ check s.size() == 1;
  }
  static void okAsList() { Integer[] a = {1, 2}; List<Integer> l = Arrays.asList(a);
    //@ check l.size() == 2 && l.get(1) == 2;
  }
  //@ requires p.size() == 1;
  static void okFreshArray(List<Integer> p) { /*@ nullable */ String[] a = new String[2]; a[0] = "x";
    //@ check p.size() == 1;
  }
  //@ requires a.length == 2 && a[0] == "x";
  static void okAdd(List<String> p, String[] a) { p.add("y");
    //@ check a[0] == "x";
  }
  static void okArrayList(ArrayList<String> p, String[] a) { if (a.length > 0 && p.size() == 1) { a[0] = "z";
    //@ check p.size() == 1;
  } }
  //@ requires p.size() == a.length && p.viewedArray != a;
  //@ assignable a[*];
  static void okCopy(List<String> p, String[] a) {
    //@ maintaining 0 <= i <= a.length && p.size() == a.length;
    //@ loop_modifies a[*];
    //@ decreases a.length - i;
    for (int i = 0; i < a.length; i++) a[i] = p.get(i);
  }
  //@ requires a.length > 0;
  //@ assignable a[*];
  static void okFrame(String[] a) { Arrays.asList(a).set(0, "q"); }
  //@ requires a.length > 0;
  //@ assignable \nothing;
  static void badFrame(String[] a) { Arrays.asList(a).set(0, "q"); }

    // ---- a new object linked to an old array, in user code
  static class W { public final int[] arr; //@ maps arr[*] \into g;
    //@ public model \datagroup g;
    //@ public normal_behavior
    //@   ensures arr == a;
    //@ pure
    public W(int[] a) { arr = a; }
    //@ public normal_behavior
    //@   requires arr.length > 0;
    //@   assignable g;
    public void put() { arr[0] = 5; }
  }
  //@ requires a.length > 0;
  //@ assignable \nothing;
  static void badWrapper(int[] a) { W w = new W(a); w.put(); }
  //@ requires a.length > 0;
  //@ assignable a[*];
  static void okWrapper(int[] a) { W w = new W(a); w.put(); }
  // a new object may be changed repeatedly
  //@ pure
  static void okNewMap() { HashMap<String,String> m = new HashMap<>(); m.put("a", "b"); m.put("b", "c"); }
  //@ requires a.length > 0;
  //@ assignable a[*];
  static void okWrapperTwice(int[] a) { W w = new W(a); w.put(); w.put(); }
}
