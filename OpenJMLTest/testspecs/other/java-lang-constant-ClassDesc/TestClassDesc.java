import java.lang.constant.*;
import java.util.*;
import java.lang.invoke.*;

public class TestClassDesc {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        kinds(ConstantDescs.CD_String);
        arrays(ConstantDescs.CD_String);
        badRank(ConstantDescs.CD_String);
        nested(ConstantDescs.CD_String);
        nestedArray(ConstantDescs.CD_int);
        resolve(ConstantDescs.CD_String);
        nullName(null);
        nullDescriptor(null);
        System.out.println("DONE");
    }

    public static void create() {
        try {
            ClassDesc a = ClassDesc.of("java.lang.String");
            ClassDesc b = ClassDesc.of("java.lang", "String");
            ClassDesc c = ClassDesc.ofInternalName("java/lang/String");
            ClassDesc d = ClassDesc.ofDescriptor("I");
            boolean x = a.isClassOrInterface();
            boolean y = b.isArray();
            boolean z = c.isPrimitive();
            //@ check x && !y && !z && d != null;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void kinds(ClassDesc c) {
        boolean a = c.isArray();
        boolean b = c.isPrimitive();
        boolean d = c.isClassOrInterface();
        /*@ nullable */ ClassDesc e = c.componentType();
        String p = c.packageName();
        String n = c.displayName();
        String s = c.descriptorString();
        boolean q = c.equals(null);
        //@ check !(a && b) && (d == (!a && !b)) && (e != null) == a && !q;
        //@ check a ==> p.length() == 0;
    }

    public static void arrays(ClassDesc c) {
        try {
            ClassDesc a = c.arrayType();
            ClassDesc b = c.arrayType(2);
            boolean x = a.isArray();
            boolean y = b.isClassOrInterface();
            //@ check x && !y;
        } catch (IllegalStateException | IllegalArgumentException e) {
        }
    }

    public static void badRank(ClassDesc c) {
        try {
            c.arrayType(0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nested(ClassDesc c) {
        //@ assume c.isClassOrInterface();
        try {
            ClassDesc a = c.nested("A");
            ClassDesc b = c.nested("A", "B");
            boolean x = a.isClassOrInterface();
            //@ check x;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nestedArray(ClassDesc c) {
        //@ assume !c.isClassOrInterface();
        try {
            c.nested("A");
            //@ unreachable;
        } catch (IllegalStateException e) {
        } catch (IllegalArgumentException e) {
        }
    }

    public static void resolve(ClassDesc c) {
        try {
            Class<?> k = c.resolveConstantDesc(MethodHandles.lookup());
            //@ check k != null;
        } catch (ReflectiveOperationException e) {
        }
    }

    public static void nullName(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            ClassDesc.of(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullDescriptor(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            ClassDesc.ofDescriptor(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }
}
