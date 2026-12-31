import java.util.List;

// Model fields of the final library classes that have a represents clause in the library specs: RAC evaluates the clause
// in place, since those classes are not compiled with RAC. Each check marked 'false' is to be reported; no others.
public class A {
    //@ public model int total;
    //@ public represents total = count.theInteger + 1;
    public Integer count = 7; //@ in total;

    //@ requires i.theInteger > 0;
    //@ ensures \result == i.theInteger + 1;
    static int inc(Integer i) { return i + 1; }

    //@ requires i.theInteger > 0;
    //@ ensures \result == i.theInteger + 2; // false
    static int badInc(Integer i) { return i + 1; }

    //@ ensures count.theInteger == \old(count.theInteger) + 1;
    void up() { count++; }

    //@ ensures count.theInteger == \old(count.theInteger); // false
    void badUp() { count++; }

    static void boxed() {
        Integer i = 5; Long l = 6L; Short s = 7; Byte b = 8; Character c = 'c'; Float f = 1.5f; Double d = 2.5;
        //@ check i.theInteger == 5;
        //@ check i.theInteger == 6; // false
        //@ check l.theLong == 6;
        //@ check l.theLong == 7; // false
        //@ check s.theShort == 7;
        //@ check s.theShort == 8; // false
        //@ check b.theByte == 8;
        //@ check b.theByte == 9; // false
        //@ check c.theCharacter == 'c';
        //@ check c.theCharacter == 'd'; // false
        //@ check f.theFloat == 1.5f;
        //@ check f.theFloat == 2.5f; // false
        //@ check d.theDouble == 2.5;
        //@ check d.theDouble == 3.5; // false
    }

    static void others(List<Integer> list, Integer[] a) {
        //@ check Integer.MAX_UNSIGNED_INT == 4294967295L;
        //@ check Integer.MAX_UNSIGNED_INT == 0; // false
        //@ check a[1].theInteger + a[0].theInteger == 3;
        //@ check list.get(1).theInteger == 4;
        //@ check (\forall int k; 0 <= k < a.length; a[k].theInteger == k + 1);
        //@ check (\forall int k; 0 <= k < a.length; a[k].theInteger == k); // false
        //@ ghost int g = a[0].theInteger;
        //@ set g = g + a[1].theInteger;
        //@ check g == 3;
        //@ loop_invariant a[0].theInteger == 1;
        for (int k = 0; k < 2; k++) {}
        Runnable r = () -> { /*@ check a[0].theInteger == 2; */ }; // false
        r.run();
    }

    static void isNull(/*@ nullable */ Integer n) {
        //@ check n.theInteger == 0; // null dereference
    }

    public static void main(String... args) {
        inc(1);
        badInc(1);
        A x = new A();
        //@ check x.total == 8;
        //@ check x.total == 9; // false
        x.up();
        x.badUp();
        boxed();
        others(List.of(3, 4), new Integer[]{1, 2});
        isNull(null);
        System.out.println("END");
    }
}
