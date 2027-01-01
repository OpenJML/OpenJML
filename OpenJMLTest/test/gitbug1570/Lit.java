// A string literal in an invariant used through \invariant_for: the predicate's definition, in the program header,
// must not use a temporary that is defined later (#1570)
public class Lit {

    public static class Nm {
        public /*@ nullable */ String name;
        public int k;
        //@ public invariant name != "x";

        //@ public normal_behavior
        //@   assignable k;
        //@   ensures k == i;
        public void set(int i) { k = i; }
    }

    public static class Abc {
        public String name = "abc";
        //@ public invariant name == "abc";
    }

    // The literal is only in the invariant
    //@ requires arr.length == 1 && arr[0] != null && \invariant_for(arr[0]);
    public static void onlyInvariant(/*@ nullable */ Abc[] arr) {
        Abc a = arr[0];
        //@ check a.name.length() == 3;
    }

    // The same literal is in the method
    //@ requires arr.length == 1 && arr[0] != null && \invariant_for(arr[0]);
    public static void alsoInMethod(/*@ nullable */ Abc[] arr) {
        Abc a = arr[0];
        String s = "abc";
        //@ check a.name == s;
    }

    // The predicate is defined for the heaps before and after the call
    //@ requires \invariant_for(n);
    public static void twoHeaps(Nm n) {
        n.set(1);
        //@ check \invariant_for(n);
        //@ check n.name != "x" && n.k == 1;
    }

    //@ requires \invariant_for(a);
    public static void wrong(Abc a) {
        //@ check a.name == "abd"; // ERROR
    }

    //@ requires \invariant_for(n);
    public static void wrongFalse(Nm n) {
        n.set(1);
        //@ check false; // ERROR: the definitions are consistent
    }
}
