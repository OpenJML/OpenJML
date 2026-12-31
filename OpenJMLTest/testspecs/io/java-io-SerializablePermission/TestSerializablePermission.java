import java.io.*;

public class TestSerializablePermission {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct();
        System.out.println("DONE");
    }

    public static void construct() {
        SerializablePermission p = new SerializablePermission("a"), q = new SerializablePermission("a", null);
        //@ check p != q;
    }

    public static void wrong_construct() {
        SerializablePermission p = new SerializablePermission("a"), q = new SerializablePermission("a", null);
        //@ check p == q;
    }
}
