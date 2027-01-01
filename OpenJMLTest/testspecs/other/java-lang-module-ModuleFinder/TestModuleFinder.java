import java.lang.module.*;
import java.util.*;
import java.io.*;
import java.net.URI;
import java.nio.ByteBuffer;

public class TestModuleFinder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        find(ModuleFinder.ofSystem());
        nullName(ModuleFinder.ofSystem(), null);
        nullFinder(null);
        System.out.println("DONE");
    }

    public static void find(ModuleFinder f) {
        try {
            Optional<ModuleReference> a = f.find("java.base");
            Set<ModuleReference> s = f.findAll();
            ModuleFinder g = ModuleFinder.compose(f, ModuleFinder.of());
            //@ check a != null && s != null && g != null;
        } catch (FindException e) {
        }
    }

    public static void nullName(ModuleFinder f, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            f.find(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (FindException e) {
        }
    }

    public static void nullFinder(/*@ nullable */ ModuleFinder z) {
        //@ assume z == null;
        try {
            ModuleFinder.compose(z, ModuleFinder.of());
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
