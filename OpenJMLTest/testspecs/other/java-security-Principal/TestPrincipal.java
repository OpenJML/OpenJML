import java.security.*;
import java.nio.file.*;
import java.nio.file.attribute.*;

public class TestPrincipal {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        query(Files.getOwner(Path.of(".")));
        wrong_query_1(Files.getOwner(Path.of(".")));
        wrong_query_2(Files.getOwner(Path.of(".")));
        wrong_query_3(Files.getOwner(Path.of(".")));
        wrong_query_4(Files.getOwner(Path.of(".")));
        implies(new javax.security.auth.x500.X500Principal("CN=a"), new javax.security.auth.Subject());
        wrong_implies(new javax.security.auth.x500.X500Principal("CN=a"), new javax.security.auth.Subject());
        System.out.println("DONE");
    }

    public static void query(java.security.Principal p) throws java.io.IOException {
        String n = p.getName();
        //@ check n == p.getName();
        String s = p.toString();
        //@ check s != null;
        boolean b = p.equals(null);
        //@ check !b;
        boolean c = p.equals(p);
        //@ check c;
    }

    public static void wrong_query_1(java.security.Principal p) throws java.io.IOException {
        String n = p.getName();
        //@ check n != p.getName();
    }

    public static void wrong_query_2(java.security.Principal p) throws java.io.IOException {
        String n = p.getName();
        String s = p.toString();
        //@ check s == null;
    }

    public static void wrong_query_3(java.security.Principal p) throws java.io.IOException {
        String n = p.getName();
        String s = p.toString();
        boolean b = p.equals(null);
        //@ check b;
    }

    public static void wrong_query_4(java.security.Principal p) throws java.io.IOException {
        String n = p.getName();
        String s = p.toString();
        boolean b = p.equals(null);
        boolean c = p.equals(p);
        //@ check !c;
    }

    public static void implies(java.security.Principal p, javax.security.auth.Subject s) throws java.io.IOException {
        boolean b = p.implies(null);
        //@ check !b;
        b = p.implies(s);
    }

    public static void wrong_implies(java.security.Principal p, javax.security.auth.Subject s) throws java.io.IOException {
        boolean b = p.implies(null);
        //@ check b;
        b = p.implies(s);
    }
}
