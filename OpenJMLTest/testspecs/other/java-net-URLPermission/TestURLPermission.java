import java.net.*;

public class TestURLPermission {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make();
        wrong_equal(new URLPermission("http://a/b"), new URLPermission("http://a/c"));
        System.out.println("DONE");
    }

    public static void make() {
        URLPermission p = new URLPermission("http://a/b", "GET:X"), q = new URLPermission("http://a/b");
        String a = p.getActions();
        //@ check a != null;
        boolean c = p.equals("a"), i = p.implies(null);
        //@ check !c & !i;
        int h = q.hashCode();
    }

    public static void wrong_equal(URLPermission p, URLPermission q) {
        boolean b = p.equals(q);
        //@ check b;
    }
}
