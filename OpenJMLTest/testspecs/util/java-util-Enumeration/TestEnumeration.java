import java.util.*;

public class TestEnumeration {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        asIterator(new Vector<String>(List.of("a")).elements());
        System.out.println("DONE");
    }

    public static void asIterator(Enumeration<String> n) {
        boolean a = n.hasMoreElements();
        Iterator<String> i = n.asIterator();
        boolean b = i.hasNext();
        //@ check a == b;
    }
}
