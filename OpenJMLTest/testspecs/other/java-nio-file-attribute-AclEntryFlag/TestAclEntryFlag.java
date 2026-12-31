import java.nio.file.attribute.*;

public class TestAclEntryFlag {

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
        System.out.println("DONE");
    }

    public static void constants() {
        AclEntryFlag[] v = AclEntryFlag.values();
        //@ check v.length == 4;
        //@ check v[0] == AclEntryFlag.FILE_INHERIT;
        //@ check v[3] == AclEntryFlag.INHERIT_ONLY;
        //@ check AclEntryFlag.FILE_INHERIT != AclEntryFlag.INHERIT_ONLY;
    }

    public static void ordinals() {
        //@ check AclEntryFlag.FILE_INHERIT.ordinal() == 0;
        //@ check AclEntryFlag.INHERIT_ONLY.ordinal() == 3;
    }

    public static void valueOf() {
        AclEntryFlag e = AclEntryFlag.valueOf("INHERIT_ONLY");
        //@ check e != null;
    }

    public static void wrong_constants_1() {
        AclEntryFlag[] v = AclEntryFlag.values();
        //@ check v.length != 4;
    }

    public static void wrong_constants_2() {
        AclEntryFlag[] v = AclEntryFlag.values();
        //@ check v[0] != AclEntryFlag.FILE_INHERIT;
    }

    public static void wrong_constants_3() {
        AclEntryFlag[] v = AclEntryFlag.values();
        //@ check v[3] != AclEntryFlag.INHERIT_ONLY;
    }

    public static void wrong_constants_4() {
        AclEntryFlag[] v = AclEntryFlag.values();
        //@ check AclEntryFlag.FILE_INHERIT == AclEntryFlag.INHERIT_ONLY;
    }

    public static void wrong_ordinals_1() {
        //@ check AclEntryFlag.FILE_INHERIT.ordinal() != 0;
    }

    public static void wrong_ordinals_2() {
        //@ check AclEntryFlag.INHERIT_ONLY.ordinal() != 3;
    }

    public static void wrong_valueOf() {
        AclEntryFlag e = AclEntryFlag.valueOf("INHERIT_ONLY");
        //@ check e == null;
    }
}
