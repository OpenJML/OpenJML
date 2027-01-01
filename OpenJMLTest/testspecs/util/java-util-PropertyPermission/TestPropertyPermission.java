import java.util.*;
import java.security.Permission;

public class TestPropertyPermission {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make("a.b", "read,write");
        nullName(null);
        noName();
        nullActions(null);
        queries(new PropertyPermission("a.b", "read"), new PropertyPermission("a.*", "read"));
        actions(new PropertyPermission("a.b", "read"));
        collections(new PropertyPermission("a.b", "read"));
        System.out.println("DONE");
    }

    public static void make(String n, String a) {
        try {
            PropertyPermission p = new PropertyPermission(n, a);
            //@ check p != null;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullName(/*@ nullable */ String n) {
        //@ assume n == null;
        try {
            new PropertyPermission(n, "read");
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void noName() {
        try {
            new PropertyPermission("", "read");
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullActions(/*@ nullable */ String a) {
        //@ assume a == null;
        try {
            new PropertyPermission("a.b", a);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void queries(PropertyPermission p, Permission q) {
        boolean a = p.implies(q);
        boolean b = p.equals(p);
        boolean c = p.equals(q);
        int h = p.hashCode();
        boolean d = p.implies(null);
        //@ check (a ==> q instanceof PropertyPermission) && b && (c ==> q instanceof PropertyPermission) && !d;
    }

    public static void actions(PropertyPermission p) {
        String a = p.getActions();
        //@ check a.equals("read") || a.equals("write") || a.equals("read,write");
    }

    public static void collections(PropertyPermission p) {
        Object c = p.newPermissionCollection();
        //@ check c != p;
    }
}
