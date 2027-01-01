import java.lang.reflect.*;
import java.util.*;

public class TestMember {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(sample());
        System.out.println("DONE");
    }

    static class Box {
        public int n = 5;
        public static int count = 7;
        public String s = "a";
        public Box() { }
        public int twice(int k) { return k / 2; }
        public static void none() { }
    }
    @org.jmlspecs.annotation.SkipEsc
    static Member sample() {
        try {
            return Box.class.getField("n");
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void query(Member m) {
        String a = m.getName();
        String b = m.getName();
        int k = m.getModifiers();
        Class<?> c = m.getDeclaringClass();
        boolean s = m.isSynthetic();
        Object f = m.accessFlags();
        //@ check a == b && 0 <= k <= 65535 && f != null;
        //@ check Member.PUBLIC == 0 && Member.DECLARED == 1;
    }
}
