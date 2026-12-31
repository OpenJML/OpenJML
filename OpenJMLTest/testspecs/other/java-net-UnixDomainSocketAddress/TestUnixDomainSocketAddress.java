import java.net.*;

public class TestUnixDomainSocketAddress {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        path(java.nio.file.Path.of("a"));
        wrong_path_1(java.nio.file.Path.of("a"));
        wrong_path_2(java.nio.file.Path.of("a"));
        wrong_path_3(java.nio.file.Path.of("a"));
        wrong_path_4(java.nio.file.Path.of("a"));
        wrong_path_5(java.nio.file.Path.of("a"));
        sameHash(UnixDomainSocketAddress.of("a"));
        System.out.println("DONE");
    }

    public static void path(java.nio.file.Path p) {
        UnixDomainSocketAddress a = UnixDomainSocketAddress.of(p);
        //@ check a.getPath() == p;
        boolean b = a.equals(a);
        //@ check b;
        boolean c = a.equals("a");
        //@ check !c;
        UnixDomainSocketAddress d = UnixDomainSocketAddress.of("b");
        //@ check d != a;
        String s = d.toString();
        //@ check s != null;
    }

    public static void wrong_path_1(java.nio.file.Path p) {
        UnixDomainSocketAddress a = UnixDomainSocketAddress.of(p);
        //@ check a.getPath() != p;
    }

    public static void wrong_path_2(java.nio.file.Path p) {
        UnixDomainSocketAddress a = UnixDomainSocketAddress.of(p);
        boolean b = a.equals(a);
        //@ check !b;
    }

    public static void wrong_path_3(java.nio.file.Path p) {
        UnixDomainSocketAddress a = UnixDomainSocketAddress.of(p);
        boolean b = a.equals(a);
        boolean c = a.equals("a");
        //@ check c;
    }

    public static void wrong_path_4(java.nio.file.Path p) {
        UnixDomainSocketAddress a = UnixDomainSocketAddress.of(p);
        boolean b = a.equals(a);
        boolean c = a.equals("a");
        UnixDomainSocketAddress d = UnixDomainSocketAddress.of("b");
        //@ check d == a;
    }

    public static void wrong_path_5(java.nio.file.Path p) {
        UnixDomainSocketAddress a = UnixDomainSocketAddress.of(p);
        boolean b = a.equals(a);
        boolean c = a.equals("a");
        UnixDomainSocketAddress d = UnixDomainSocketAddress.of("b");
        String s = d.toString();
        //@ check s == null;
    }

    public static void sameHash(UnixDomainSocketAddress x) {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
