import java.io.*;

public class TestFilePermission {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make();
        wrong_equal(new FilePermission("a", "read"), new FilePermission("b", "read"));
        wrong_implies(new FilePermission("a", "read"), new FilePermission("b", "read"));
        System.out.println("DONE");
    }

    public static void make() {
        FilePermission p = new FilePermission("a", "read,write");
        String a = p.getActions();
        //@ check a != null;
        boolean b = p.equals(p), c = p.equals("a"), d = p.equals(null);
        //@ check b & !c & !d;
        boolean i = p.implies(null);
        //@ check !i;
        java.security.PermissionCollection k = p.newPermissionCollection();
        //@ check k != null;
        int h = p.hashCode();
    }

    public static void wrong_equal(FilePermission p, FilePermission q) {
        boolean b = p.equals(q);
        //@ check b;
    }

    public static void wrong_implies(FilePermission p, FilePermission q) {
        boolean b = p.implies(q);
        //@ check b;
    }
}
