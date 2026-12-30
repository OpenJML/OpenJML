import java.nio.file.attribute.*;
import java.nio.file.*;

public class TestUserPrincipalLookupService {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        lookup(FileSystems.getDefault().getUserPrincipalLookupService());
        wrong_lookup_1(FileSystems.getDefault().getUserPrincipalLookupService());
        wrong_lookup_2(FileSystems.getDefault().getUserPrincipalLookupService());
        System.out.println("DONE");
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
}
