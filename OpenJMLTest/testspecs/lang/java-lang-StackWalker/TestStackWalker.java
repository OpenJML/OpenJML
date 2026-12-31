import java.lang.*;
import java.util.*;
import java.util.function.*;
import java.util.stream.*;

public class TestStackWalker {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        walk(StackWalker.getInstance(StackWalker.Option.RETAIN_CLASS_REFERENCE));
        create();
        frame(StackWalker.getInstance().walk(s -> s.findFirst().get()));
        frameClass(StackWalker.getInstance().walk(s -> s.findFirst().get()), StackWalker.getInstance(StackWalker.Option.RETAIN_CLASS_REFERENCE));
        nullOption(null);
        badDepth();
        nullAction(StackWalker.getInstance(StackWalker.Option.RETAIN_CLASS_REFERENCE), null);
        System.out.println("DONE");
    }

    public static void walk(StackWalker w) {
        try {
            /*@ nullable */ Long n = w.<Long>walk(s -> s.count());
            w.forEach(f -> { });
            boolean b = w != null;
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void create() {
        StackWalker a = StackWalker.getInstance();
        StackWalker b = StackWalker.getInstance(Set.of());
        StackWalker c = StackWalker.getInstance(Set.of(), 5);
        //@ check a != null && b != null && c != null;
    }

    public static void frame(StackWalker.StackFrame f) {
        String a = f.getClassName();
        String b = f.getMethodName();
        int i = f.getByteCodeIndex();
        int j = f.getLineNumber();
        /*@ nullable */ String n = f.getFileName();
        boolean m = f.isNativeMethod();
        StackTraceElement e = f.toStackTraceElement();
        //@ check a != null && b != null && e != null;
    }

    public static void frameClass(StackWalker.StackFrame f, StackWalker w) {
        try {
            Class<?> k = w.getCallerClass();
            Class<?> c = f.getDeclaringClass();
            Object t = f.getMethodType();
            String d = f.getDescriptor();
            //@ check c != null && d != null && k != null;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void nullOption(/*@ nullable */ StackWalker.Option p) {
        //@ assume p == null;
        try {
            StackWalker.getInstance(p);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void badDepth() {
        try {
            StackWalker.getInstance(Set.of(), 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullAction(StackWalker w, /*@ nullable */ Consumer<StackWalker.StackFrame> a) {
        //@ assume a == null;
        try {
            w.forEach(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
