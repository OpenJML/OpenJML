import java.net.*;

public class TestSocketPermission {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make();
        wrong_implies(new SocketPermission("127.0.0.1:80", "connect"), new SocketPermission("127.0.0.1:81", "connect"));
        System.out.println("DONE");
    }

    public static void make() {
        SocketPermission p = new SocketPermission("127.0.0.1:80", "connect");
        String a = p.getActions();
        //@ check a != null;
        boolean b = p.equals(p), c = p.equals("a"), i = p.implies(null);
        //@ check b & !c & !i;
        java.security.PermissionCollection k = p.newPermissionCollection();
        //@ check k != null;
        int h = p.hashCode();
    }

    public static void wrong_implies(SocketPermission p, SocketPermission q) {
        boolean b = p.implies(q);
        //@ check b;
    }
}
