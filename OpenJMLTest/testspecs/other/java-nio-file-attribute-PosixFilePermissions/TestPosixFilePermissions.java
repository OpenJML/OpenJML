import java.nio.file.attribute.*;
import java.util.*;

public class TestPosixFilePermissions {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        string(EnumSet.of(PosixFilePermission.OWNER_READ));
        wrong_string(EnumSet.of(PosixFilePermission.OWNER_READ));
        parse();
        badLength();
        wrong_badLength();
        attribute(EnumSet.of(PosixFilePermission.OWNER_READ));
        System.out.println("DONE");
    }

    public static void string(Set<PosixFilePermission> p) {
        String s = PosixFilePermissions.toString(p);
        //@ check s.length() == 9;
    }

    public static void parse() {
        Set<PosixFilePermission> p = PosixFilePermissions.fromString("rwxr-x---");
        boolean b = p.isEmpty();
    }

    public static void badLength() {
        boolean thrown = false;
        try { PosixFilePermissions.fromString("rwx"); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void attribute(Set<PosixFilePermission> p) {
        FileAttribute<Set<PosixFilePermission>> a = PosixFilePermissions.asFileAttribute(p);
        String s = a.name();
    }

    public static void wrong_string(Set<PosixFilePermission> p) {
        String s = PosixFilePermissions.toString(p);
        //@ check s.length() != 9;
    }

    public static void wrong_badLength() {
        boolean thrown = false;
        try { PosixFilePermissions.fromString("rwx"); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
