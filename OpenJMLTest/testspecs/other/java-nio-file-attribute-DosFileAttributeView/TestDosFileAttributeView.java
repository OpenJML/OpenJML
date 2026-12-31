import java.nio.file.attribute.*;
import java.nio.file.*;

public class TestDosFileAttributeView {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        view(view(DosFileAttributeView.class));
        wrong_view(view(DosFileAttributeView.class));
        System.out.println("DONE");
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.io.IOException {
        attributes(null);
        wrong_attributes(null);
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

    public static void view(DosFileAttributeView v) throws java.io.IOException {
        String s = v.name();
        //@ check s.equals("dos");
        v.setHidden(false);
        v.setReadOnly(false);
        v.setSystem(false);
        v.setArchive(false);
    }

    public static void wrong_view(DosFileAttributeView v) throws java.io.IOException {
        String s = v.name();
        //@ check !(s.equals("dos"));
        v.setHidden(false);
        v.setReadOnly(false);
        v.setSystem(false);
        v.setArchive(false);
    }

    public static void attributes(DosFileAttributeView v) throws java.io.IOException {
        DosFileAttributes a = v.readAttributes();
        //@ check a != null;
    }

    public static void wrong_attributes(DosFileAttributeView v) throws java.io.IOException {
        DosFileAttributes a = v.readAttributes();
        //@ check a == null;
    }
}
