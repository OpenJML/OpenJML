import java.nio.file.attribute.*;
import java.nio.file.*;
import java.nio.file.attribute.*;

public class TestUserPrincipal {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        query(Files.getOwner(Path.of(".")));
        wrong_query_1(Files.getOwner(Path.of(".")));
        wrong_query_2(Files.getOwner(Path.of(".")));
        wrong_query_3(Files.getOwner(Path.of(".")));
        wrong_query_4(Files.getOwner(Path.of(".")));
        System.out.println("DONE");
    }

    public static void query(UserPrincipal p) throws java.io.IOException {
        String n = p.getName();
        //@ check n == p.getName();
        String s = p.toString();
        //@ check s != null;
        boolean b = p.equals(null);
        //@ check !b;
        boolean c = p.equals(p);
        //@ check c;
    }

    public static void wrong_query_1(UserPrincipal p) throws java.io.IOException {
        String n = p.getName();
        //@ check n != p.getName();
    }

    public static void wrong_query_2(UserPrincipal p) throws java.io.IOException {
        String n = p.getName();
        String s = p.toString();
        //@ check s == null;
    }

    public static void wrong_query_3(UserPrincipal p) throws java.io.IOException {
        String n = p.getName();
        String s = p.toString();
        boolean b = p.equals(null);
        //@ check b;
    }

    public static void wrong_query_4(UserPrincipal p) throws java.io.IOException {
        String n = p.getName();
        String s = p.toString();
        boolean b = p.equals(null);
        boolean c = p.equals(p);
        //@ check !c;
    }
}
