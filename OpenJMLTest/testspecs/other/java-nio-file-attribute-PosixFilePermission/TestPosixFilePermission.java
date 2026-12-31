import java.nio.file.attribute.*;

public class TestPosixFilePermission {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        valueOf();
        wrong_valueOf();
        System.out.println("DONE");
    }

    public static void constants() {
        PosixFilePermission[] v = PosixFilePermission.values();
        //@ check v.length == 9;
        //@ check v[0] == PosixFilePermission.OWNER_READ;
        //@ check v[8] == PosixFilePermission.OTHERS_EXECUTE;
        int i = PosixFilePermission.GROUP_READ.ordinal();
        //@ check i == 3;
    }

    public static void valueOf() {
        PosixFilePermission e = PosixFilePermission.valueOf("GROUP_WRITE");
        //@ check e != null;
    }

    public static void wrong_valueOf() {
        PosixFilePermission e = PosixFilePermission.valueOf("GROUP_WRITE");
        //@ check e == PosixFilePermission.OWNER_READ;
    }
}
