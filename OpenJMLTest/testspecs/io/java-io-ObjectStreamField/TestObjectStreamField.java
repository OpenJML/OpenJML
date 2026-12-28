import java.io.ObjectStreamField;

public class TestObjectStreamField {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        wrong_construct_4();
        exceptions();
        System.out.println("DONE");
    }

    public static void construct() {
        ObjectStreamField f = new ObjectStreamField("count", int.class);
        //@ check f.getName() == "count";
        //@ check !f.isUnshared();
        ObjectStreamField g = new ObjectStreamField("next", Object.class, true);
        //@ check g.getName() == "next";
        //@ check g.isUnshared();
    }

    public static void exceptions() {
        try {
            new ObjectStreamField(null, int.class);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void wrong_construct_1() {
        ObjectStreamField f = new ObjectStreamField("count", int.class);
        //@ check f.getName() != "count";
    }

    public static void wrong_construct_2() {
        ObjectStreamField f = new ObjectStreamField("count", int.class);
        //@ check f.isUnshared();
    }

    public static void wrong_construct_3() {
        ObjectStreamField g = new ObjectStreamField("next", Object.class, true);
        //@ check g.getName() != "next";
    }

    public static void wrong_construct_4() {
        ObjectStreamField g = new ObjectStreamField("next", Object.class, true);
        //@ check !g.isUnshared();
    }
}
