// As gitbug1431_lines, at runtime: only the calls labeled 'error' are reported
public class Test {

    //@ public normal_behavior
    //@   recommends i >= 0 else IndexOutOfBoundsException;
    //@ pure
    public static void rec(int i) { if (i < 0) throw new IndexOutOfBoundsException(); }

    static void allowSpecific(int i) {
        rec(i); //@ allow IndexOutOfBoundsException; forbid RuntimeException;
    }
    static void forbidSpecific(int i) {
        rec(i); //@ forbid IndexOutOfBoundsException; allow RuntimeException;
    }
    static void conflict(int i) {
        rec(i); //@ allow IndexOutOfBoundsException; forbid IndexOutOfBoundsException;
    }

    public static void main(String... args) {
        System.out.println("allowSpecific");
        try { allowSpecific(-1); } catch (IndexOutOfBoundsException e) { System.out.println("thrown"); }
        System.out.println("forbidSpecific: error");
        try { forbidSpecific(-1); } catch (IndexOutOfBoundsException e) { System.out.println("thrown"); }
        System.out.println("conflict: error");
        try { conflict(-1); } catch (IndexOutOfBoundsException e) { System.out.println("thrown"); }
        System.out.println("END");
    }
}
