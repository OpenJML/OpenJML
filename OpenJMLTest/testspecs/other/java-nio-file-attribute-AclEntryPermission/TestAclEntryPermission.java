import java.nio.file.attribute.*;

public class TestAclEntryPermission {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_constants_1();
        wrong_constants_2();
        wrong_constants_3();
        wrong_constants_4();
        ordinals();
        wrong_ordinals_1();
        wrong_ordinals_2();
        valueOf();
        wrong_valueOf();
        aliases();
        wrong_aliases_1();
        wrong_aliases_2();
        wrong_aliases_3();
        System.out.println("DONE");
    }

    public static void constants() {
        AclEntryPermission[] v = AclEntryPermission.values();
        //@ check v.length == 14;
        //@ check v[0] == AclEntryPermission.READ_DATA;
        //@ check v[13] == AclEntryPermission.SYNCHRONIZE;
        //@ check AclEntryPermission.READ_DATA != AclEntryPermission.SYNCHRONIZE;
    }

    public static void ordinals() {
        //@ check AclEntryPermission.READ_DATA.ordinal() == 0;
        //@ check AclEntryPermission.SYNCHRONIZE.ordinal() == 13;
    }

    public static void valueOf() {
        AclEntryPermission e = AclEntryPermission.valueOf("SYNCHRONIZE");
        //@ check e != null;
    }

    public static void aliases() {
        //@ check AclEntryPermission.LIST_DIRECTORY == AclEntryPermission.READ_DATA;
        //@ check AclEntryPermission.ADD_FILE == AclEntryPermission.WRITE_DATA;
        //@ check AclEntryPermission.ADD_SUBDIRECTORY == AclEntryPermission.APPEND_DATA;
    }

    public static void wrong_constants_1() {
        AclEntryPermission[] v = AclEntryPermission.values();
        //@ check v.length != 14;
    }

    public static void wrong_constants_2() {
        AclEntryPermission[] v = AclEntryPermission.values();
        //@ check v[0] != AclEntryPermission.READ_DATA;
    }

    public static void wrong_constants_3() {
        AclEntryPermission[] v = AclEntryPermission.values();
        //@ check v[13] != AclEntryPermission.SYNCHRONIZE;
    }

    public static void wrong_constants_4() {
        AclEntryPermission[] v = AclEntryPermission.values();
        //@ check AclEntryPermission.READ_DATA == AclEntryPermission.SYNCHRONIZE;
    }

    public static void wrong_ordinals_1() {
        //@ check AclEntryPermission.READ_DATA.ordinal() != 0;
    }

    public static void wrong_ordinals_2() {
        //@ check AclEntryPermission.SYNCHRONIZE.ordinal() != 13;
    }

    public static void wrong_valueOf() {
        AclEntryPermission e = AclEntryPermission.valueOf("SYNCHRONIZE");
        //@ check e == null;
    }

    public static void wrong_aliases_1() {
        //@ check AclEntryPermission.LIST_DIRECTORY != AclEntryPermission.READ_DATA;
    }

    public static void wrong_aliases_2() {
        //@ check AclEntryPermission.ADD_FILE != AclEntryPermission.WRITE_DATA;
    }

    public static void wrong_aliases_3() {
        //@ check AclEntryPermission.ADD_SUBDIRECTORY != AclEntryPermission.APPEND_DATA;
    }
}
