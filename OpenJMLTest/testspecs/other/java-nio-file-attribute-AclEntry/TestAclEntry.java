import java.nio.file.attribute.*;
import java.nio.file.*;

public class TestAclEntry {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        build(Files.getOwner(Path.of(".")));
        wrong_build_1(Files.getOwner(Path.of(".")));
        wrong_build_2(Files.getOwner(Path.of(".")));
        wrong_build_3(Files.getOwner(Path.of(".")));
        wrong_build_4(Files.getOwner(Path.of(".")));
        wrong_build_5(Files.getOwner(Path.of(".")));
        copy(Files.getOwner(Path.of(".")));
        wrong_copy_1(Files.getOwner(Path.of(".")));
        wrong_copy_2(Files.getOwner(Path.of(".")));
        wrong_copy_3(Files.getOwner(Path.of(".")));
        equality(Files.getOwner(Path.of(".")));
        wrong_equality_1(Files.getOwner(Path.of(".")));
        wrong_equality_2(Files.getOwner(Path.of(".")));
        wrong_equality_3(Files.getOwner(Path.of(".")));
        missing();
        wrong_missing();
        System.out.println("DONE");
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.io.IOException {
        sameHash(null);
        builderTwice(null);
    }

    public static void build(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.ALLOW).setPrincipal(u).setPermissions(AclEntryPermission.READ_DATA).setFlags(AclEntryFlag.FILE_INHERIT).build();
        //@ check e.type() == AclEntryType.ALLOW;
        //@ check e.principal() == u;
        java.util.Set<AclEntryPermission> p = e.permissions();
        //@ check p != null;
        java.util.Set<AclEntryFlag> g = e.flags();
        //@ check g != null;
        String s = e.toString();
        //@ check s != null;
    }

    public static void copy(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.DENY).setPrincipal(u).build();
        AclEntry d = AclEntry.newBuilder(e).setPermissions(e.permissions()).setFlags(e.flags()).build();
        //@ check d != e;
        //@ check d.type() == AclEntryType.DENY;
        //@ check d.principal() == u;
    }

    public static void equality(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.DENY).setPrincipal(u).build();
        AclEntry d = AclEntry.newBuilder(e).setType(AclEntryType.ALLOW).build();
        boolean b = e.equals(e);
        //@ check b;
        boolean c = e.equals(null);
        //@ check !c;
        boolean f = e.equals(d);
        //@ check !f;
    }

    public static void missing() throws java.io.IOException {
        boolean thrown = false;
        try { AclEntry.newBuilder().build(); } catch (IllegalStateException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_build_1(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.ALLOW).setPrincipal(u).setPermissions(AclEntryPermission.READ_DATA).setFlags(AclEntryFlag.FILE_INHERIT).build();
        //@ check e.type() != AclEntryType.ALLOW;
    }

    public static void wrong_build_2(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.ALLOW).setPrincipal(u).setPermissions(AclEntryPermission.READ_DATA).setFlags(AclEntryFlag.FILE_INHERIT).build();
        //@ check e.principal() != u;
    }

    public static void wrong_build_3(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.ALLOW).setPrincipal(u).setPermissions(AclEntryPermission.READ_DATA).setFlags(AclEntryFlag.FILE_INHERIT).build();
        java.util.Set<AclEntryPermission> p = e.permissions();
        //@ check p == null;
    }

    public static void wrong_build_4(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.ALLOW).setPrincipal(u).setPermissions(AclEntryPermission.READ_DATA).setFlags(AclEntryFlag.FILE_INHERIT).build();
        java.util.Set<AclEntryPermission> p = e.permissions();
        java.util.Set<AclEntryFlag> g = e.flags();
        //@ check g == null;
    }

    public static void wrong_build_5(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.ALLOW).setPrincipal(u).setPermissions(AclEntryPermission.READ_DATA).setFlags(AclEntryFlag.FILE_INHERIT).build();
        java.util.Set<AclEntryPermission> p = e.permissions();
        java.util.Set<AclEntryFlag> g = e.flags();
        String s = e.toString();
        //@ check s == null;
    }

    public static void wrong_copy_1(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.DENY).setPrincipal(u).build();
        AclEntry d = AclEntry.newBuilder(e).setPermissions(e.permissions()).setFlags(e.flags()).build();
        //@ check d == e;
    }

    public static void wrong_copy_2(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.DENY).setPrincipal(u).build();
        AclEntry d = AclEntry.newBuilder(e).setPermissions(e.permissions()).setFlags(e.flags()).build();
        //@ check d.type() != AclEntryType.DENY;
    }

    public static void wrong_copy_3(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.DENY).setPrincipal(u).build();
        AclEntry d = AclEntry.newBuilder(e).setPermissions(e.permissions()).setFlags(e.flags()).build();
        //@ check d.principal() != u;
    }

    public static void wrong_equality_1(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.DENY).setPrincipal(u).build();
        AclEntry d = AclEntry.newBuilder(e).setType(AclEntryType.ALLOW).build();
        boolean b = e.equals(e);
        //@ check !b;
    }

    public static void wrong_equality_2(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.DENY).setPrincipal(u).build();
        AclEntry d = AclEntry.newBuilder(e).setType(AclEntryType.ALLOW).build();
        boolean b = e.equals(e);
        boolean c = e.equals(null);
        //@ check c;
    }

    public static void wrong_equality_3(UserPrincipal u) throws java.io.IOException {
        AclEntry e = AclEntry.newBuilder().setType(AclEntryType.DENY).setPrincipal(u).build();
        AclEntry d = AclEntry.newBuilder(e).setType(AclEntryType.ALLOW).build();
        boolean b = e.equals(e);
        boolean c = e.equals(null);
        boolean f = e.equals(d);
        //@ check f;
    }

    public static void wrong_missing() throws java.io.IOException {
        boolean thrown = false;
        try { AclEntry.newBuilder().build(); } catch (IllegalStateException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void builderTwice(AclEntry e) throws java.io.IOException {
        AclEntry a = AclEntry.newBuilder(e).setType(AclEntryType.DENY).build();
        AclEntry b = AclEntry.newBuilder(a).setType(AclEntryType.ALLOW).build();
        AclEntryType s = a.type(), t = b.type();
        //@ check s == AclEntryType.DENY & t == AclEntryType.ALLOW;
    }

    public static void sameHash(AclEntry x) throws java.io.IOException {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
