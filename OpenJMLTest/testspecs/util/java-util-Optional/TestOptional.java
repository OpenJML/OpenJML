import java.util.*;
import java.util.function.*;

public class TestOptional {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        present("a");
        absent();
        ofNullable(null);
        ofNull(null);
        getAbsent();
        orElseThrowAbsent();
        orPresent("a", () -> Optional.empty());
        orNull(Optional.of("a"), null);
        streams();
        System.out.println("DONE");
    }

    public static void present(String s) {
        Optional<String> p = Optional.of(s);
        String a = p.get();
        boolean b = p.isPresent();
        String c = p.orElse("z");
        String d = p.orElseThrow();
        //@ check a == s && b && c == s && d == s;
    }

    public static void absent() {
        Optional<String> p = Optional.empty();
        boolean b = p.isEmpty();
        String c = p.orElse("z");
        //@ check b && c == "z";
    }

    public static void ofNullable(/*@ nullable */ String s) {
        Optional<String> p = Optional.ofNullable(s);
        boolean b = p.isPresent();
        //@ check b == (s != null);
    }

    public static void ofNull(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            Optional.of(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void getAbsent() {
        Optional<String> p = Optional.empty();
        try {
            p.get();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void orElseThrowAbsent() {
        Optional<String> p = Optional.empty();
        try {
            p.orElseThrow();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void orPresent(String s, Supplier<Optional<String>> f) {
        Optional<String> p = Optional.of(s);
        Optional<String> q = p.or(f);
        //@ check q == p;
    }

    public static void orNull(Optional<String> p, /*@ nullable */ Supplier<Optional<String>> f) {
        //@ assume f == null;
        try {
            p.or(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void streams() {
        Optional<String> p = Optional.of("a");
        Object s = p.stream();
        //@ check s != null;
    }
}
