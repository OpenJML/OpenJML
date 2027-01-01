import java.lang.module.*;
import java.util.*;
import java.io.*;
import java.net.URI;
import java.nio.ByteBuffer;

public class TestModuleDescriptorBuilder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        kinds();
        requires(ModuleDescriptor.newModule("m"));
        exports(ModuleDescriptor.newModule("m"));
        opens(ModuleDescriptor.newModule("m"));
        others(ModuleDescriptor.newModule("m"));
        objects(ModuleDescriptor.newModule("m"), full().requires().iterator().next(), full().exports().iterator().next(), full().opens().iterator().next(), full().provides().iterator().next());
        nullUses(ModuleDescriptor.newModule("m"), null);
        nullPackages(ModuleDescriptor.newModule("m"), null);
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc
    static ModuleDescriptor full() {
        return ModuleDescriptor.newModule("n").requires("a").exports("b").opens("c", Set.of("d")).provides("e.F", List.of("g.H")).build();
    }

    public static void kinds() {
        try {
            ModuleDescriptor.Builder a = ModuleDescriptor.newModule("m", Set.of());
            ModuleDescriptor.Builder b = ModuleDescriptor.newOpenModule("m");
            ModuleDescriptor.Builder c = ModuleDescriptor.newAutomaticModule("m");
            ModuleDescriptor d = a.build();
            //@ check a != b && b != c && d != null;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void requires(ModuleDescriptor.Builder b) {
        try {
            ModuleDescriptor.Builder c = b.requires("p").requires(Set.of(), "q").requires(Set.of(), "r", ModuleDescriptor.Version.parse("1"));
            //@ check c == b;
        } catch (IllegalArgumentException | IllegalStateException e) {
        }
    }

    public static void exports(ModuleDescriptor.Builder b) {
        try {
            ModuleDescriptor.Builder c = b.exports("p").exports(Set.of(), "q").exports("r", Set.of("x")).exports(Set.of(), "s", Set.of("x"));
            //@ check c == b;
        } catch (IllegalArgumentException | IllegalStateException e) {
        }
    }

    public static void opens(ModuleDescriptor.Builder b) {
        try {
            ModuleDescriptor.Builder c = b.opens("p").opens(Set.of(), "q").opens("r", Set.of("x")).opens(Set.of(), "s", Set.of("x"));
            //@ check c == b;
        } catch (IllegalArgumentException | IllegalStateException e) {
        }
    }

    public static void others(ModuleDescriptor.Builder b) {
        try {
            ModuleDescriptor.Builder c = b.uses("p.A").provides("p.B", List.of("p.C")).packages(Set.of("p")).version("1").version(ModuleDescriptor.Version.parse("2")).mainClass("p.D");
            //@ check c == b;
        } catch (IllegalArgumentException | IllegalStateException e) {
        }
    }

    public static void objects(ModuleDescriptor.Builder b, ModuleDescriptor.Requires r, ModuleDescriptor.Exports x, ModuleDescriptor.Opens o, ModuleDescriptor.Provides p) {
        try {
            ModuleDescriptor.Builder c = b.requires(r).exports(x).opens(o).provides(p);
            //@ check c == b;
        } catch (IllegalArgumentException | IllegalStateException e) {
        }
    }

    public static void nullUses(ModuleDescriptor.Builder b, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            b.uses(z);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        } catch (IllegalStateException e) {
        }
    }

    public static void nullPackages(ModuleDescriptor.Builder b, /*@ nullable */ Set<String> z) {
        //@ assume z == null;
        try {
            b.packages(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException | IllegalStateException e) {
        }
    }
}
