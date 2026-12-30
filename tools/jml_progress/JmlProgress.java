// Helper for tools/jml_progress.py. Run by it with the built OpenJML JDK (single-file source launch).
//
// Usage: JmlProgress --declarations   parses (no attribution) each .jml file named on stdin, one per line, and prints
//                                     a line per public or protected Java method or constructor it declares:
//                                     <file> TAB <nested class path>#<name>(<erased simple parameter types>) TAB
//                                     cases | mods | none  (has a specification case, only JML modifiers, neither)
//        JmlProgress --totals         prints a line per public class of the exported java.* and javax.* packages:
//                                     <class> TAB <number of its public and protected methods and constructors>
// Both include nested classes, and omit private and package-private ones and the implicit values and valueOf of enums.

import java.io.BufferedReader;
import java.io.File;
import java.io.InputStreamReader;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.lang.module.ModuleFinder;
import java.lang.reflect.Executable;
import java.lang.reflect.Modifier;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.StringJoiner;

import com.sun.tools.javac.code.Flags;
import com.sun.tools.javac.file.JavacFileManager;
import com.sun.tools.javac.main.JmlCompiler;
import com.sun.tools.javac.tree.JCTree;
import com.sun.tools.javac.tree.JCTree.*;
import com.sun.tools.javac.util.Log;
import org.jmlspecs.openjml.JmlOptions;
import org.jmlspecs.openjml.JmlTree.JmlMethodDecl;
import org.jmlspecs.openjml.JmlTree.JmlModifiers;
import org.jmlspecs.openjml.Main;
import org.jmlspecs.openjml.Utils;

public class JmlProgress {

    static final long VISIBLE = Flags.PUBLIC | Flags.PROTECTED;

    public static void main(String[] args) throws Exception {
        if (args.length == 1 && args[0].equals("--totals")) {
            totals();
        } else if (args.length == 1 && args[0].equals("--declarations")) {
            var in = new BufferedReader(new InputStreamReader(System.in));
            for (String f; (f = in.readLine()) != null; ) declarations(f);
        } else {
            System.err.println("JmlProgress: expected --declarations or --totals");
            System.exit(2);
        }
    }

    static void declarations(String file) throws Exception {
        var errs = new StringWriter();
        var context = new Main("jml_progress", new PrintWriter(errs, true)).initialize(null);
        JmlOptions.instance(context).setupOptions();
        var fm = (JavacFileManager) context.get(javax.tools.JavaFileManager.class);
        var unit = JmlCompiler.instance(context).parse(fm.getJavaFileObjects(new File(file)).iterator().next());
        if (Log.instance(context).nerrors > 0) {
            System.err.println("JmlProgress: parse errors in " + file + "\n" + errs);
            System.exit(1);
        }
        for (JCTree t: unit.defs) {
            if (t instanceof JCClassDecl cd) declarations(file, cd, "", false, Map.of());
        }
    }

    static void declarations(String file, JCClassDecl cd, String prefix, boolean inInterface, Map<String, String> outer) {
        if (Utils.isJML(cd.mods)) return;
        if (!inInterface && (cd.mods.flags & VISIBLE) == 0) return;
        boolean isInterface = (cd.mods.flags & Flags.INTERFACE) != 0;
        String path = prefix + cd.name;
        var bounds = withBounds(outer, cd.typarams);
        for (JCTree t: cd.defs) {
            if (t instanceof JCClassDecl nested) {
                declarations(file, nested, path + ".", isInterface, bounds);
            } else if (t instanceof JmlMethodDecl d) {
                if (Utils.isJML(d.mods) || (d.mods.flags & Flags.GENERATEDCONSTR) != 0) continue;
                boolean implicitlyPublic = isInterface && (d.mods.flags & Flags.PRIVATE) == 0;
                if (!implicitlyPublic && (d.mods.flags & VISIBLE) == 0) continue;
                var specs = d.methodSpecs;
                boolean cases = specs != null && (specs.cases != null && specs.cases.nonEmpty()
                        || specs.impliesThatCases != null && specs.impliesThatCases.nonEmpty());
                boolean mods = d.mods instanceof JmlModifiers jm && !jm.jmlmods.isEmpty();
                var mbounds = withBounds(bounds, d.typarams);
                var params = new StringJoiner(",");
                for (var p: d.params) params.add(erased(p.vartype, mbounds));
                System.out.println(file + "\t" + path + "#" + d.name + "(" + params + ")\t"
                        + (cases ? "cases" : mods ? "mods" : "none"));
            }
        }
    }

    /** The erased simple name of each type variable in scope */
    static Map<String, String> withBounds(Map<String, String> outer, List<JCTypeParameter> typarams) {
        var map = new HashMap<>(outer);
        for (var tp: typarams) map.put(tp.name.toString(), "Object");
        for (var tp: typarams) {
            if (tp.bounds.nonEmpty()) map.put(tp.name.toString(), erased(tp.bounds.head, map));
        }
        return map;
    }

    static String erased(JCTree type, Map<String, String> bounds) {
        return switch (type) {
            case JCAnnotatedType t -> erased(t.underlyingType, bounds);
            case JCTypeApply t -> erased(t.clazz, bounds);
            case JCArrayTypeTree t -> erased(t.elemtype, bounds) + "[]";
            case JCFieldAccess t -> t.name.toString();
            case JCIdent t -> bounds.getOrDefault(t.name.toString(), t.name.toString());
            default -> type.toString();
        };
    }

    static void totals() throws Exception {
        for (var ref: ModuleFinder.ofSystem().findAll()) {
            for (var e: ref.descriptor().exports()) {
                String pkg = e.source();
                if (e.isQualified() || !(pkg.startsWith("java.") || pkg.startsWith("javax."))) continue;
                String dir = pkg.replace('.', '/') + "/";
                try (var reader = ref.open()) {
                    for (String f: reader.list().filter(n -> n.startsWith(dir) && n.endsWith(".class")
                            && n.indexOf('/', dir.length()) < 0 && !n.contains("$") && !n.contains("-info")).toList()) {
                        String name = f.substring(0, f.length() - ".class".length()).replace('/', '.');
                        Class<?> c = Class.forName(name, false, ClassLoader.getPlatformClassLoader());
                        if (isVisible(c.getModifiers())) System.out.println(name + "\t" + total(c));
                    }
                }
            }
        }
    }

    static boolean isVisible(int modifiers) {
        return Modifier.isPublic(modifiers) || Modifier.isProtected(modifiers);
    }

    static int total(Class<?> c) {
        if (!isVisible(c.getModifiers())) return 0;
        var members = new ArrayList<Executable>(Arrays.asList(c.getDeclaredConstructors()));
        members.addAll(Arrays.asList(c.getDeclaredMethods()));
        int n = 0;
        for (var m: members) {
            boolean implicit = c.isEnum() && (m.getName().equals("values") && m.getParameterCount() == 0
                    || m.getName().equals("valueOf") && Arrays.equals(m.getParameterTypes(), new Class<?>[]{String.class}));
            if (isVisible(m.getModifiers()) && !m.isSynthetic() && !implicit) n++;
        }
        for (var nested: c.getDeclaredClasses()) n += total(nested);
        return n;
    }
}
