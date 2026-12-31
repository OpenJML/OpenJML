import java.nio.file.attribute.*;
import java.nio.file.*;

public class TestAclFileAttributeView {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        view(view(AclFileAttributeView.class));
        wrong_view_1(view(AclFileAttributeView.class));
        wrong_view_2(view(AclFileAttributeView.class));
        System.out.println("DONE");
    }

    // A view of a new file, of the kind if there is one, or else an object that does nothing
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    public static <V extends FileAttributeView> V view(Class<V> c) throws java.io.IOException {
        Path p = Files.createTempFile("jml", "tmp");
        p.toFile().deleteOnExit();
        V v = Files.getFileAttributeView(p, c);
        if (v != null) return v;
        return c.cast(java.lang.reflect.Proxy.newProxyInstance(c.getClassLoader(), new Class<?>[]{ c }, (x, m, a) ->
            m.getName().equals("name") ? c.getSimpleName().substring(0, 3).toLowerCase().intern() : m.getReturnType() == java.util.List.class ? java.util.List.of() : null));
    }

    public static void view(AclFileAttributeView v) throws java.io.IOException {
        String s = v.name();
        //@ check s.equals("acl");
        boolean b = v.name() == s;
        //@ check b;
        v.setAcl(v.getAcl());
    }

    public static void wrong_view_1(AclFileAttributeView v) throws java.io.IOException {
        String s = v.name();
        //@ check !(s.equals("acl"));
    }

    public static void wrong_view_2(AclFileAttributeView v) throws java.io.IOException {
        String s = v.name();
        boolean b = v.name() == s;
        //@ check !b;
    }
}
