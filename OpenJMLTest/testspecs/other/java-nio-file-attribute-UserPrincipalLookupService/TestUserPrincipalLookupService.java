import java.nio.file.attribute.*;
import java.nio.file.*;

public class TestUserPrincipalLookupService {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        lookup(FileSystems.getDefault().getUserPrincipalLookupService());
        wrong_lookup_1(FileSystems.getDefault().getUserPrincipalLookupService());
        wrong_lookup_2(FileSystems.getDefault().getUserPrincipalLookupService());
        subclass();
        wrong_subclass();
        System.out.println("DONE");
    }

    static class MyService extends UserPrincipalLookupService {
        public MyService() { }
        public UserPrincipal lookupPrincipalByName(String name) throws java.io.IOException { throw new UserPrincipalNotFoundException(name); }
        public GroupPrincipal lookupPrincipalByGroupName(String group) throws java.io.IOException { throw new UserPrincipalNotFoundException(group); }
    }

    public static void lookup(UserPrincipalLookupService s) throws java.io.IOException {
        try {
            UserPrincipal u = s.lookupPrincipalByName("root");
            //@ check u != null;
            GroupPrincipal g = s.lookupPrincipalByGroupName("wheel");
            //@ check g != null;
        } catch (java.io.IOException e) { }
    }

    public static void wrong_lookup_1(UserPrincipalLookupService s) throws java.io.IOException {
        try {
            UserPrincipal u = s.lookupPrincipalByName("root");
            //@ check u == null;
            GroupPrincipal g = s.lookupPrincipalByGroupName("wheel");
        } catch (java.io.IOException e) { }
    }

    public static void wrong_lookup_2(UserPrincipalLookupService s) throws java.io.IOException {
        try {
            UserPrincipal u = s.lookupPrincipalByName("root");
            GroupPrincipal g = s.lookupPrincipalByGroupName("wheel");
            //@ check g == null;
        } catch (java.io.IOException e) { }
    }

    public static void subclass() throws java.io.IOException {
        UserPrincipalLookupService s = new MyService();
        boolean found = false;
        try { s.lookupPrincipalByName("a"); found = true; } catch (java.io.IOException e) { }
        //@ check s != null;
    }

    public static void wrong_subclass() throws java.io.IOException {
        UserPrincipalLookupService s = new MyService();
        boolean found = false;
        try { s.lookupPrincipalByName("a"); found = true; } catch (java.io.IOException e) { }
        //@ check s == null;
    }
}
