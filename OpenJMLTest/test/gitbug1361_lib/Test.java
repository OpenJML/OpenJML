// Clients of library classes whose specifications had \fresh or \nonnullelements of a \seq
import java.io.IOException;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.ConcurrentLinkedQueue;

public class Test {
    enum P { A, B, C }

    static void none() {
        Set<P> r = EnumSet.noneOf(P.class);
        //@ check r.isEmpty();
    }

    static void one() {
        Set<P> r = EnumSet.of(P.A);
        //@ check r.size() == 1;
    }

    static void wrong_one() {
        Set<P> r = EnumSet.of(P.A);
        //@ check r.size() == 2; // ERROR
    }

    static void queue() {
        ConcurrentLinkedQueue<Integer> q = new ConcurrentLinkedQueue<>();
        q.add(1);
        //@ check q.size() == 1;
    }

    static void wrong_queue() {
        ConcurrentLinkedQueue<Integer> q = new ConcurrentLinkedQueue<>();
        q.add(1);
        //@ check q.size() == 0; // ERROR
    }

    static void list() throws IOException {
        Files.list(Paths.get("."));
    }
}
