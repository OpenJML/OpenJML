import java.lang.invoke.*;
import java.util.*;
import java.lang.constant.*;
import java.lang.reflect.*;

public class TestMethodHandlesLookup {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        modes(MethodHandles.lookup(), String.class);
        drop(MethodHandles.lookup());
        badDrop(MethodHandles.lookup());
        inPrimitive(MethodHandles.lookup(), int.class);
        inNull(MethodHandles.lookup(), null);
        methods(MethodHandles.lookup());
        special(boxLookup());
        fields(MethodHandles.lookup());
        variables(MethodHandles.lookup());
        classes(MethodHandles.lookup());
        unreflect(MethodHandles.lookup(), method(), constructor(), field());
        unreflectSpecial(boxLookup(), method());
        reveal(MethodHandles.lookup(), method());
        define(MethodHandles.lookup());
        defineHidden(MethodHandles.lookup());
        privateLookup(MethodHandles.lookup());
        data(MethodHandles.lookup());
        nullMethod(MethodHandles.lookup(), null);
        nullName(MethodHandles.lookup(), null);
        System.out.println("DONE");
    }

    static class Box {
        public int n = 5;
        public static int count = 7;
        public Box() { }
        public int half(int k) { return k / 2; }
        public static int one(int k) { return 1; }
    }
    @org.jmlspecs.annotation.SkipEsc
    static MethodHandles.Lookup boxLookup() {
        try {
            return MethodHandles.privateLookupIn(Box.class, MethodHandles.lookup());
        } catch (Throwable e) {
            throw new RuntimeException(e);
        }
    }
    @org.jmlspecs.annotation.SkipEsc
    static Method method() {
        try {
            return Box.class.getMethod("half", int.class);
        } catch (Throwable e) {
            throw new RuntimeException(e);
        }
    }
    @org.jmlspecs.annotation.SkipEsc
    static Constructor<Box> constructor() {
        try {
            return Box.class.getConstructor();
        } catch (Throwable e) {
            throw new RuntimeException(e);
        }
    }
    @org.jmlspecs.annotation.SkipEsc
    static Field field() {
        try {
            return Box.class.getField("n");
        } catch (Throwable e) {
            throw new RuntimeException(e);
        }
    }

    public static void modes(MethodHandles.Lookup l, Class<?> r) {
        //@ assume !r.isPrimitive() && !r.isArray();
        Class<?> c = l.lookupClass();
        /*@ nullable */ Class<?> p = l.previousLookupClass();
        int m = l.lookupModes();
        boolean a = l.hasPrivateAccess();
        boolean b = l.hasFullPrivilegeAccess();
        String s = l.toString();
        //@ check 0 <= m <= 127 && a == b && s != null;
        MethodHandles.Lookup k = l.in(r);
        //@ check k.lookupClass() == r;
    }

    public static void drop(MethodHandles.Lookup l) {
        MethodHandles.Lookup k = l.dropLookupMode(MethodHandles.Lookup.PRIVATE);
        MethodHandles.Lookup q = MethodHandles.publicLookup();
        //@ check k.lookupClass() == l.lookupClass() && q.lookupClass() == Object.class && q.lookupModes() == 32;
    }

    public static void badDrop(MethodHandles.Lookup l) {
        try {
            l.dropLookupMode(3);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void inPrimitive(MethodHandles.Lookup l, Class<?> k) {
        //@ assume k.isPrimitive();
        try {
            l.in(k);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void inNull(MethodHandles.Lookup l, /*@ nullable */ Class<?> z) {
        //@ assume z == null;
        try {
            l.in(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void methods(MethodHandles.Lookup l) {
        try {
            MethodHandle a = l.findStatic(Box.class, "one", MethodType.methodType(int.class, int.class));
            MethodHandle b = l.findVirtual(Box.class, "half", MethodType.methodType(int.class, int.class));
            MethodHandle c = l.findConstructor(Box.class, MethodType.methodType(void.class));
            MethodHandle d = l.bind(new Box(), "half", MethodType.methodType(int.class, int.class));
            //@ check a.type().parameterCount() == 1 && b.type().parameterCount() == 2 && c.type().returnType() == Box.class && d.type().parameterCount() == 1;
        } catch (NoSuchMethodException | IllegalAccessException e) {
        }
    }

    public static void special(MethodHandles.Lookup l) {
        try {
            MethodHandle a = l.findSpecial(Box.class, "half", MethodType.methodType(int.class, int.class), Box.class);
            //@ check a.type().parameterCount() == 2;
        } catch (NoSuchMethodException | IllegalAccessException e) {
        }
    }

    public static void fields(MethodHandles.Lookup l) {
        try {
            MethodHandle a = l.findGetter(Box.class, "n", int.class);
            MethodHandle b = l.findSetter(Box.class, "n", int.class);
            MethodHandle c = l.findStaticGetter(Box.class, "count", int.class);
            MethodHandle d = l.findStaticSetter(Box.class, "count", int.class);
            //@ check a.type().parameterCount() == 1 && b.type().returnType() == void.class && c.type().returnType() == int.class && d.type().parameterCount() == 1;
        } catch (NoSuchFieldException | IllegalAccessException e) {
        }
    }

    public static void variables(MethodHandles.Lookup l) {
        try {
            VarHandle a = l.findVarHandle(Box.class, "n", int.class);
            VarHandle b = l.findStaticVarHandle(Box.class, "count", int.class);
            //@ check a.varType() == int.class && b.varType() == int.class;
        } catch (NoSuchFieldException | IllegalAccessException e) {
        }
    }

    public static void classes(MethodHandles.Lookup l) {
        try {
            Class<?> a = l.findClass("java.lang.String");
            Class<Box> b = l.accessClass(Box.class);
            Class<Box> c = l.ensureInitialized(Box.class);
            //@ check a != null && b == Box.class && c == Box.class;
        } catch (ClassNotFoundException | IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void unreflect(MethodHandles.Lookup l, Method m, Constructor<Box> c, Field f) {
        try {
            MethodHandle a = l.unreflect(m);
            MethodHandle b = l.unreflectConstructor(c);
            MethodHandle d = l.unreflectGetter(f);
            MethodHandle g = l.unreflectSetter(f);
            VarHandle v = l.unreflectVarHandle(f);
            //@ check a != null && b != null && d != null && g != null && v != null;
        } catch (IllegalAccessException e) {
        }
    }

    public static void unreflectSpecial(MethodHandles.Lookup l, Method m) {
        try {
            MethodHandle a = l.unreflectSpecial(m, Box.class);
            //@ check a != null;
        } catch (IllegalAccessException e) {
        }
    }

    public static void reveal(MethodHandles.Lookup l, Method m) {
        try {
            MethodHandle a = l.unreflect(m);
            MethodHandleInfo i = l.revealDirect(a);
            Method n = MethodHandles.reflectAs(Method.class, a);
            //@ check i != null && n != null;
        } catch (IllegalAccessException | IllegalArgumentException | ClassCastException e) {
        }
    }

    public static void define(MethodHandles.Lookup l) {
        try {
            Class<?> a = l.defineClass(new byte[4]);
            //@ check a != null;
        } catch (IllegalAccessException | IllegalArgumentException | ClassFormatError e) {
        }
    }

    public static void defineHidden(MethodHandles.Lookup l) {
        try {
            Object a = l.defineHiddenClass(new byte[4], false);
            Object b = l.defineHiddenClassWithClassData(new byte[4], "x", false);
            //@ check a != null && b != null;
        } catch (IllegalAccessException | IllegalArgumentException | ClassFormatError e) {
        }
    }

    public static void privateLookup(MethodHandles.Lookup l) {
        try {
            MethodHandles.Lookup k = MethodHandles.privateLookupIn(Box.class, l);
            //@ check k.lookupClass() == Box.class;
        } catch (IllegalAccessException | IllegalArgumentException e) {
        }
    }

    public static void data(MethodHandles.Lookup l) {
        try {
            /*@ nullable */ Object a = MethodHandles.classData(l, "_", Object.class);
            /*@ nullable */ Object b = MethodHandles.classDataAt(l, "_", Object.class, 0);
            boolean c = a == null || a != null;
            //@ check c;
        } catch (IllegalAccessException | IllegalArgumentException | ClassCastException | IndexOutOfBoundsException | NullPointerException e) {
        }
    }

    public static void nullMethod(MethodHandles.Lookup l, /*@ nullable */ Method z) {
        //@ assume z == null;
        try {
            l.unreflect(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalAccessException e) {
        }
    }

    public static void nullName(MethodHandles.Lookup l, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            l.findStatic(Box.class, z, MethodType.methodType(int.class, int.class));
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (NoSuchMethodException | IllegalAccessException e) {
        }
    }
}
