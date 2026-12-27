// A call havocs, and checks against the caller's frame, the locations in all of the callee's frames,
// also where two of those frames only partially overlap (#1416)
public class TestJava {
    //@ requires a.length == 10;
    //@ assignable a[0..5];
    //@ assignable a[3..8];
    public void ranges(int[] a) { a[4] = 1; }

    //@ requires a.length == 10;
    //@ assignable a[0..5];
    //@ also
    //@ requires a.length == 10;
    //@ assignable a[3..8];
    public void cases(int[] a) { a[4] = 1; }

    //@ requires a.length == 10 && a[4] == 7;
    public void callRanges(int[] a) {
        ranges(a);
        //@ assert a[4] == 7; // ERROR - a[4] is in both ranges
    }

    //@ requires a.length == 10;
    //@ assignable \nothing;
    public void callRangesFrame(int[] a) { ranges(a); } // ERROR

    //@ requires a.length == 10 && a[4] == 7;
    public void callCases(int[] a) {
        cases(a);
        //@ assert a[4] == 7; // ERROR - a[4] is in both ranges
    }

    //@ requires a.length == 10;
    //@ assignable \nothing;
    public void callCasesFrame(int[] a) { cases(a); } // ERROR
}
