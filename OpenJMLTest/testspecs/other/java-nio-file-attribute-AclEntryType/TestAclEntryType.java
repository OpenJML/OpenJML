import java.nio.file.attribute.*;

public class TestAclEntryType {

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
        AclEntryType[] v = AclEntryType.values();
        //@ check v.length == 4;
        //@ check v[0] == AclEntryType.ALLOW;
        //@ check v[3] == AclEntryType.ALARM;
        //@ check AclEntryType.ALLOW != AclEntryType.ALARM;
    }

    public static void ordinals() {
        //@ check AclEntryType.ALLOW.ordinal() == 0;
        //@ check AclEntryType.ALARM.ordinal() == 3;
    }

    public static void valueOf() {
        AclEntryType e = AclEntryType.valueOf("ALARM");
        //@ check e != null;
    }

    public static void wrong_constants_1() {
        AclEntryType[] v = AclEntryType.values();
        //@ check v.length != 4;
    }

    public static void wrong_constants_2() {
        AclEntryType[] v = AclEntryType.values();
        //@ check v[0] != AclEntryType.ALLOW;
    }

    public static void wrong_constants_3() {
        AclEntryType[] v = AclEntryType.values();
        //@ check v[3] != AclEntryType.ALARM;
    }

    public static void wrong_constants_4() {
        AclEntryType[] v = AclEntryType.values();
        //@ check AclEntryType.ALLOW == AclEntryType.ALARM;
    }

    public static void wrong_ordinals_1() {
        //@ check AclEntryType.ALLOW.ordinal() != 0;
    }

    public static void wrong_ordinals_2() {
        //@ check AclEntryType.ALARM.ordinal() != 3;
    }

    public static void wrong_valueOf() {
        AclEntryType e = AclEntryType.valueOf("ALARM");
        //@ check e == null;
    }
}
