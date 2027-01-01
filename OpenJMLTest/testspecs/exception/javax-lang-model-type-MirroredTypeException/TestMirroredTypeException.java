import javax.lang.model.type.*;

public class TestMirroredTypeException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        values((TypeMirror) java.lang.reflect.Proxy.newProxyInstance(TypeMirror.class.getClassLoader(), new Class<?>[]{ TypeMirror.class }, (p, m, a) -> "t"));
        nullArgument();
        System.out.println("DONE");
    }

    public static void values(TypeMirror type) {
        MirroredTypeException e = new MirroredTypeException(type);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null && e.getCause() == null && e.getTypeMirror() == type;
        /*@ nullable */ java.util.List<? extends TypeMirror> t = e.getTypeMirrors();
        //@ check t != null && t.size() == 1;
    }

    public static void nullArgument() {
        boolean thrown = false;
        try { new MirroredTypeException(null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }
}
