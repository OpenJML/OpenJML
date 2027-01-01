import java.util.*;

public class TestIterator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        forEachNull(List.of("a").iterator());
        nextOfList();
        System.out.println("DONE");
    }

    public static void forEachNull(Iterator<String> i) {
        try {
            i.forEachRemaining(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nextOfList() {
        ArrayList<String> v = new ArrayList<String>();
        v.add("a");
        Iterator<String> i = v.iterator();
        boolean b = i.hasNext();
        String s = i.next();
        //@ check b && s != null;
    }
}
