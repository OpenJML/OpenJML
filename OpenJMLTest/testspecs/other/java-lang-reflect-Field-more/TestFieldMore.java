import java.lang.reflect.*;
import java.util.*;
import java.lang.annotation.Annotation;

public class TestFieldMore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(sample());
        annotations(sample());
        type(sample());
        get(sample(), new Box());
        getStatic(counter());
        getBoolean(sample(), new Box());
        getByte(sample(), new Box());
        getChar(sample(), new Box());
        getShort(sample(), new Box());
        getNull(sample());
        getIntNull(sample());
        setNull(sample());
        set(sample(), new Box());
        setBoolean(sample(), new Box());
        setLong(sample(), new Box());
        setFloat(sample(), new Box());
        setDouble(sample(), new Box());
        access(sample());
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
    static Field sample() {
        try {
            return Box.class.getField("n");
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }
    @org.jmlspecs.annotation.SkipEsc
    static Field counter() {
        try {
            return Box.class.getField("count");
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    public static void query(Field f) {
        boolean a = f.isEnumConstant();
        boolean b = f.isSynthetic();
        String s = f.toGenericString();
        Object c = f.getAnnotatedType();
        Object d = f.accessFlags();
        int k = f.getModifiers();
        //@ check s != null && c != null && d != null && 0 <= k;
    }

    public static void annotations(Field k) {
        /*@ nullable */ Deprecated d = k.getAnnotation(Deprecated.class);
        boolean b = k.isAnnotationPresent(Deprecated.class);
        Annotation[] x = k.getAnnotations();
        Annotation[] y = k.getDeclaredAnnotations();
        /*@ nullable */ Deprecated e = k.getDeclaredAnnotation(Deprecated.class);
        Deprecated[] f = k.getAnnotationsByType(Deprecated.class);
        Deprecated[] g = k.getDeclaredAnnotationsByType(Deprecated.class);
        //@ check x.length > 0 ==> x != y;
        //@ check f.length > 0 ==> f != g;
    }

    public static void type(Field f) {
        try {
            Type a = f.getGenericType();
            //@ check a != null;
        } catch (GenericSignatureFormatError | TypeNotPresentException | MalformedParameterizedTypeException e) {
        }
    }

    public static void get(Field f, Box x) {
        try {
            /*@ nullable */ Object v = f.get(x);
            int n = f.getInt(x);
            long l = f.getLong(x);
            float g = f.getFloat(x);
            double d = f.getDouble(x);
            //@ check f.getType().isPrimitive() ==> v != null;
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void getStatic(Field f) {
        //@ assume Modifier.isStatic(f.getModifiers());
        try {
            int n = f.getInt(null);
            boolean b = n == n;
            //@ check b;
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void getBoolean(Field f, Box x) {
        try {
            Object v = f.getBoolean(x);
            boolean b = v != null;
            //@ check b;
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void getByte(Field f, Box x) {
        try {
            Object v = f.getByte(x);
            boolean b = v != null;
            //@ check b;
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void getChar(Field f, Box x) {
        try {
            Object v = f.getChar(x);
            boolean b = v != null;
            //@ check b;
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void getShort(Field f, Box x) {
        try {
            Object v = f.getShort(x);
            boolean b = v != null;
            //@ check b;
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void getNull(Field f) {
        //@ assume !Modifier.isStatic(f.getModifiers());
        try {
            f.get(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void getIntNull(Field f) {
        //@ assume !Modifier.isStatic(f.getModifiers());
        try {
            f.getInt(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void setNull(Field f) {
        //@ assume !Modifier.isStatic(f.getModifiers());
        try {
            f.set(null, 5);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void set(Field f, Box x) {
        try {
            f.set(x, 6);
            f.setInt(x, 7);
            f.setByte(x, (byte)1);
            f.setShort(x, (short)1);
            f.setChar(x, (char)1);
            boolean b = f != null;
            //@ check b;
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void setBoolean(Field f, Box x) {
        try {
            f.setBoolean(x, true);
            boolean b = f != null;
            //@ check b;
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void setLong(Field f, Box x) {
        try {
            f.setLong(x, 1L);
            boolean b = f != null;
            //@ check b;
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void setFloat(Field f, Box x) {
        try {
            f.setFloat(x, 1f);
            boolean b = f != null;
            //@ check b;
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void setDouble(Field f, Box x) {
        try {
            f.setDouble(x, 1.0);
            boolean b = f != null;
            //@ check b;
        } catch (IllegalArgumentException | IllegalAccessException e) {
        }
    }

    public static void access(Field f) {
        try {
            f.setAccessible(true);
            boolean a = f.isAccessible();
            //@ check a;
        } catch (InaccessibleObjectException | SecurityException e) {
        }
    }
}
