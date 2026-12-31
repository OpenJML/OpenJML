import java.lang.reflect.*;
import java.util.*;

public class TestModifierMore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        flags();
        none();
        sets();
        System.out.println("DONE");
    }

    public static void flags() {
        boolean a = Modifier.isPublic(Modifier.PUBLIC);
        boolean b = Modifier.isStatic(Modifier.STATIC + Modifier.PUBLIC);
        boolean c = Modifier.isFinal(Modifier.PUBLIC);
        boolean d = Modifier.isAbstract(Modifier.ABSTRACT);
        boolean e = Modifier.isInterface(Modifier.INTERFACE) && Modifier.isNative(Modifier.NATIVE) && Modifier.isTransient(Modifier.TRANSIENT) && Modifier.isVolatile(Modifier.VOLATILE);
        boolean f = Modifier.isPrivate(Modifier.PRIVATE) && Modifier.isProtected(Modifier.PROTECTED) && Modifier.isSynchronized(Modifier.SYNCHRONIZED) && Modifier.isStrict(Modifier.STRICT);
        //@ check a && b && !c && d && e && f;
    }

    public static void none() {
        boolean a = Modifier.isPublic(0) || Modifier.isPrivate(0) || Modifier.isProtected(0);
        String s = Modifier.toString(0);
        int n = s.length();
        //@ check !a && n == 0;
    }

    public static void sets() {
        int a = Modifier.classModifiers();
        int b = Modifier.interfaceModifiers();
        int c = Modifier.constructorModifiers();
        int d = Modifier.methodModifiers();
        int e = Modifier.fieldModifiers();
        int f = Modifier.parameterModifiers();
        boolean p = Modifier.isFinal(a);
        boolean q = Modifier.isFinal(b);
        //@ check c == Modifier.PUBLIC + Modifier.PROTECTED + Modifier.PRIVATE && f == Modifier.FINAL;
        //@ check a == b + Modifier.FINAL && d > a && e == 223 && p && !q;
    }
}
