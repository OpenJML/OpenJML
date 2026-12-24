// Under RAC an undefined expression in a check, assert or assume statement is reported and the program continues
// (#1368)
public class U {
    public static void main(String... args) {
        Object o = "abc";
        /*@ nullable */ Integer n = null;
        int[] a = {1};
        //@ check ((Integer)o) > 0;
        System.out.println("A");
        //@ assert n > 0;
        System.out.println("B");
        //@ assume a[1] == 1;
        System.out.println("C");
        //@ check o instanceof String && ((String)o).length() == 3;
        System.out.println("END");
    }
}
