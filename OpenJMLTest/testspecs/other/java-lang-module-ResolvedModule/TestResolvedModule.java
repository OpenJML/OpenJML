import java.lang.module.*;
import java.util.*;
import java.io.*;
import java.net.URI;
import java.nio.ByteBuffer;

public class TestResolvedModule {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(ModuleLayer.boot().configuration().findModule("java.base").get());
        System.out.println("DONE");
    }

    public static void query(ResolvedModule r) {
        Configuration c = r.configuration();
        ModuleReference f = r.reference();
        String n = r.name();
        String m = r.name();
        Set<ResolvedModule> s = r.reads();
        boolean e = r.equals(null);
        int h = r.hashCode();
        String t = r.toString();
        //@ check n == m && c != null && f != null && s != null && !e;
    }
}
