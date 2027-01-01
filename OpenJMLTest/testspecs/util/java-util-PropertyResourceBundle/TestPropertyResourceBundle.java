import java.util.*;
import java.io.*;

public class TestPropertyResourceBundle {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make();
        ofNull();
        getNull(sample());
        System.out.println("DONE");
    }

    static PropertyResourceBundle sample() {
        try {
            return new PropertyResourceBundle(new StringReader("a=x"));
        } catch (IOException e) {
            throw new RuntimeException(e);
        }
    }

    public static void make() {
        try {
            PropertyResourceBundle b = new PropertyResourceBundle(new StringReader("a=x"));
            boolean c = b.containsKey("a");
            Enumeration<String> e = b.getKeys();
            //@ check e != null;
        } catch (IOException | IllegalArgumentException e) {
        }
    }

    public static void ofNull() {
        try {
            new PropertyResourceBundle((InputStream)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException e) {
            //@ unreachable;
        }
    }

    public static void getNull(PropertyResourceBundle b) {
        try {
            b.handleGetObject(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
