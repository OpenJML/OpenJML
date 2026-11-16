@org.jmlspecs.annotation.NullableByDefault
public class TestSystem {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc();
    }

    public static void esc() {
        String s = System.lineSeparator();
        //@ check s != null;
        //@ check s == System.lineSeparator();
        //@ check System.out != null && System.err != null && System.in != null;
        System.out.print("");
    }
}
