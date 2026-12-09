import java.io.ObjectStreamField;

public class TestObjectStreamField {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct();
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

    public static void wrong_construct() {
        ObjectStreamField f = new ObjectStreamField("count", int.class);
        //@ check f.getName() != "count";
        //@ check f.isUnshared();
        ObjectStreamField g = new ObjectStreamField("next", Object.class, true);
        //@ check g.getName() != "next";
        //@ check !g.isUnshared();
    }
}
