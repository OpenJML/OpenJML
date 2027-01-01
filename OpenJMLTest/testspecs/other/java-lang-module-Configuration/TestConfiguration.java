import java.lang.module.*;
import java.util.*;
import java.io.*;
import java.net.URI;
import java.nio.ByteBuffer;

public class TestConfiguration {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(ModuleLayer.boot().configuration());
        empty();
        resolve(ModuleLayer.boot().configuration());
        resolveParents(ModuleLayer.boot().configuration());
        nullName(ModuleLayer.boot().configuration(), null);
        nullFinder(ModuleLayer.boot().configuration(), null);
        System.out.println("DONE");
    }

    public static void query(Configuration c) {
        List<Configuration> p = c.parents();
        Set<ResolvedModule> s = c.modules();
        Optional<ResolvedModule> f = c.findModule("java.base");
        String x = c.toString();
        //@ check p != null && s != null && f != null;
    }

    public static void empty() {
        Configuration c = Configuration.empty();
        boolean a = c.modules().isEmpty();
        boolean b = c.parents().isEmpty();
        //@ check a && b;
    }

    public static void resolve(Configuration c) {
        try {
            Configuration a = c.resolve(ModuleFinder.of(), ModuleFinder.of(), Set.of());
            Configuration b = c.resolveAndBind(ModuleFinder.of(), ModuleFinder.of(), Set.of());
            //@ check a != null && b != null;
        } catch (FindException | ResolutionException e) {
        }
    }

    public static void resolveParents(Configuration c) {
        try {
            Configuration a = Configuration.resolve(ModuleFinder.of(), List.of(c), ModuleFinder.of(), Set.of());
            Configuration b = Configuration.resolveAndBind(ModuleFinder.of(), List.of(c), ModuleFinder.of(), Set.of());
            //@ check a != null && b != null;
        } catch (FindException | ResolutionException | IllegalArgumentException e) {
        }
    }

    public static void nullName(Configuration c, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            c.findModule(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullFinder(Configuration c, /*@ nullable */ ModuleFinder z) {
        //@ assume z == null;
        try {
            c.resolve(z, ModuleFinder.of(), Set.of());
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (FindException | ResolutionException e) {
        }
    }
}
