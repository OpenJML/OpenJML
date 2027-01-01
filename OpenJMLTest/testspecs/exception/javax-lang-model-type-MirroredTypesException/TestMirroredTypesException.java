import java.util.List;
import javax.lang.model.type.*;

public class TestMirroredTypesException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        values(new java.util.ArrayList<TypeMirror>());
        nullArgument();
        System.out.println("DONE");
    }

    public static void values(java.util.List<? extends TypeMirror> types) {
        MirroredTypesException e = new MirroredTypesException(types);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null && e.getCause() == null;
        /*@ nullable */ java.util.List<? extends TypeMirror> t = e.getTypeMirrors();
        //@ check t != null && t != types && t.size() == types.size();
    }

    public static void nullArgument() {
        boolean thrown = false;
        try { new MirroredTypesException(null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }
}
