// Helper for tools/jml_review.py: loads library classes with their .jml specs and prints, as one JSON object per
// line, each class and its public and protected members, with what the .jml says about them.
// Run by jml_review.py with the built OpenJML JDK (single-file source launch); not meant to be run by hand.
//
// Usage: JmlMembers --members <class>...   one JSON line per class (see describeClass)
//        JmlMembers --inventory <module>... one line per public top-level class of the modules' exported packages
//        JmlMembers --calls <file.java>...  per file, one JSON line: the methods and constructors it calls,
//                                           in Java code and in JML (as attributed by --check), by erased signature

import java.io.PrintWriter;
import java.lang.module.ModuleFinder;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;

import com.sun.tools.javac.code.Flags;
import com.sun.tools.javac.code.Symbol;
import com.sun.tools.javac.code.Symbol.ClassSymbol;
import com.sun.tools.javac.code.Symbol.MethodSymbol;
import com.sun.tools.javac.code.Symbol.VarSymbol;
import com.sun.tools.javac.code.Symtab;
import com.sun.tools.javac.tree.JCTree.JCVariableDecl;
import com.sun.tools.javac.util.Context;
import com.sun.tools.javac.util.Names;
import org.jmlspecs.openjml.JmlPretty;
import org.jmlspecs.openjml.JmlSpecs;
import org.jmlspecs.openjml.JmlTree;
import org.jmlspecs.openjml.Main;
import org.jmlspecs.openjml.Utils;
import org.jmlspecs.openjml.ext.Modifiers;

public class JmlMembers {

    static Context context;
    static JmlSpecs specs;
    static Utils utils;

    public static void main(String[] args) throws Exception {
        if (args.length > 0 && args[0].equals("--inventory")) {
            inventory(List.of(args).subList(1, args.length));
            return;
        }
        if (args.length > 0 && args[0].equals("--calls")) {
            for (String f: List.of(args).subList(1, args.length)) calls(f);
            return;
        }
        // Each class is loaded in its own compilation: specs cannot be loaded after a compile error (#1142), so one
        // .jml with errors would otherwise stop the review of every class
        Path dir = Files.createTempDirectory("jml_review");
        for (String c: List.of(args).subList(1, args.length)) {
            Class<?> cl;
            try {
                cl = Class.forName(c, false, ClassLoader.getPlatformClassLoader());
            } catch (Throwable t) {
                System.out.println("{\"class\":" + q(c) + ",\"error\":\"not a loadable JDK class\"}");
                continue;
            }
            if (!java.lang.reflect.Modifier.isPublic(cl.getModifiers())) {
                System.out.println("{\"class\":" + q(c) + ",\"skip\":\"not public\"}");
                continue;
            }
            Path file = dir.resolve("AJDK.java");
            Files.writeString(file, "@SuppressWarnings(\"all\") class AJDK { " + c + " o; }\n");
            var errs = new java.io.StringWriter();
            Main main = new Main("jml_review", new PrintWriter(errs, true));
            context = main.initialize(null);
            int ex = main.compile(new String[]{"--check", "-nowarn", "-d", dir.toString(), file.toString()}, context).exitCode;
            if (ex != 0) {
                System.out.println("{\"class\":" + q(c) + ",\"error\":" + q("the .jml has errors:\n" + errs) + "}");
                continue;
            }
            specs = JmlSpecs.instance(context);
            utils = Utils.instance(context);
            ClassSymbol csym = null;
            for (var cs: Symtab.instance(context).getClassesForName(Names.instance(context).fromString(c))) csym = cs;
            System.out.println(csym == null ? "{\"class\":" + q(c) + ",\"error\":\"not found\"}" : describeClass(csym));
        }
    }

    /** One JSON object: the class's own facts and its members (nested classes included, by path) */
    static String describeClass(ClassSymbol csym) {
        var ts = specs.getLoadedSpecs(csym);
        var decl = ts == null ? null : ts.specDecl;
        var sb = new StringBuilder("{");
        sb.append("\"class\":").append(q(csym.flatName().toString()));
        sb.append(",\"jml\":").append(fromJml(decl));
        sb.append(",\"jmlFile\":").append(q(decl == null || decl.source() == null ? null : decl.source().getName()));
        sb.append(",\"deprecated\":").append((csym.flags() & Flags.DEPRECATED) != 0);
        sb.append(",\"interface\":").append((csym.flags() & Flags.INTERFACE) != 0);
        var syms = Symtab.instance(context);
        sb.append(",\"throwable\":").append(com.sun.tools.javac.code.Types.instance(context).isSubtype(csym.type, syms.throwableType));
        sb.append(",\"superclass\":").append(q(csym.getSuperclass() == null ? null : csym.getSuperclass().tsym == null ? null : csym.getSuperclass().tsym.getQualifiedName().toString()));
        boolean nn = decl != null && utils.hasMod(decl.mods, Modifiers.NON_NULL_BY_DEFAULT);
        boolean na = decl != null && utils.hasMod(decl.mods, Modifiers.NULLABLE_BY_DEFAULT);
        sb.append(",\"nullDefault\":").append(q(nn ? "non_null" : na ? "nullable" : null));
        sb.append(",\"members\":[");
        var out = new ArrayList<String>();
        members(csym, "", out);
        sb.append(String.join(",", out)).append("]}");
        return sb.toString();
    }

    static void members(ClassSymbol csym, String prefix, List<String> out) {
        for (Symbol s: csym.members().getSymbols()) {
            long flags = s.flags();
            if ((flags & (Flags.SYNTHETIC | Flags.BRIDGE)) != 0) continue;
            boolean jmlOnly = Utils.isJML(flags);
            String access = (flags & Flags.PUBLIC) != 0 ? "public" : (flags & Flags.PROTECTED) != 0 ? "protected"
                    : (flags & Flags.PRIVATE) != 0 ? "private" : "package";
            var m = new StringBuilder("{");
            m.append("\"name\":").append(q(prefix + s));
            m.append(",\"owner\":").append(q(csym.getQualifiedName().toString()));
            m.append(",\"access\":").append(q(access));
            m.append(",\"jmlOnly\":").append(jmlOnly);
            m.append(",\"static\":").append((flags & Flags.STATIC) != 0);
            m.append(",\"abstract\":").append((flags & Flags.ABSTRACT) != 0);
            m.append(",\"deprecated\":").append((flags & Flags.DEPRECATED) != 0);
            if (s instanceof MethodSymbol ms) {
                var mspecs = specs.getLoadedSpecs(ms);
                var d = mspecs == null ? null : mspecs.specDecl;
                m.append(",\"kind\":").append(q(ms.isConstructor() ? "constructor" : "method"));
                m.append(",\"erased\":").append(q(erased(ms)));
                m.append(",\"declared\":").append(fromJml(d));
                m.append(",\"overrides\":").append(!utils.parents(ms, false).isEmpty());
                m.append(",\"returnRef\":").append(!ms.isConstructor() && !ms.getReturnType().isPrimitiveOrVoid());
                if (fromJml(d)) {
                    var cases = d.methodSpecs;
                    boolean hasCases = cases != null && (cases.cases.nonEmpty()
                            || (cases.impliesThatCases != null && cases.impliesThatCases.nonEmpty()));
                    m.append(",\"hasCases\":").append(hasCases);
                    m.append(",\"mods\":").append(mods(d.mods));
                    var ps = new ArrayList<String>();
                    for (JCVariableDecl p: d.params) {
                        ps.add("{\"name\":" + q(p.name.toString()) + ",\"ref\":" + !p.sym.type.isPrimitive()
                                + ",\"mods\":" + mods(p.mods) + "}");
                    }
                    m.append(",\"params\":[").append(String.join(",", ps)).append("]");
                    m.append(",\"spec\":").append(q(hasCases ? JmlPretty.write(cases) : ""));
                }
            } else if (s instanceof VarSymbol v) {
                var fs = specs.getLoadedSpecs(v);
                var d = fs == null ? null : fs.decl;
                m.append(",\"kind\":\"field\"");
                m.append(",\"declared\":").append(fromJml(d));
                m.append(",\"ref\":").append(!v.type.isPrimitive());
                if (fromJml(d)) m.append(",\"mods\":").append(mods(d.mods));
            } else if (s instanceof ClassSymbol c && c.owner == csym) {
                var cs = specs.getLoadedSpecs(c);
                m.append(",\"kind\":\"class\"");
                m.append(",\"declared\":").append(fromJml(cs == null ? null : cs.specDecl));
                if (cs != null && fromJml(cs.specDecl)) members(c, prefix + c.name + ".", out);
            } else {
                continue;
            }
            out.add(m.append("}").toString());
        }
    }

    /** name(erased parameter types), with <init> for a constructor; matches what --calls prints */
    static String erased(MethodSymbol ms) {
        var ps = new ArrayList<String>();
        for (var t: com.sun.tools.javac.code.Types.instance(context).erasure(ms.type).getParameterTypes()) ps.add(t.toString());
        return ms.name + "(" + String.join(",", ps) + ")";
    }

    /** Attributes one Java file with --check and prints the methods it calls, as {"file":..,"calls":["owner#erased",..]} */
    static void calls(String file) throws Exception {
        var err = new PrintWriter(System.err, true);
        Main main = new Main("jml_review", err);
        context = main.initialize(null);
        var units = new ArrayList<com.sun.source.tree.CompilationUnitTree>();
        com.sun.tools.javac.api.MultiTaskListener.instance(context).add(new com.sun.source.util.TaskListener() {
            public void finished(com.sun.source.util.TaskEvent e) {
                if (e.getKind() == com.sun.source.util.TaskEvent.Kind.PARSE && e.getCompilationUnit() != null
                        && e.getSourceFile().getName().endsWith(".java")) units.add(e.getCompilationUnit());
            }
        });
        Path dir = Files.createTempDirectory("jml_review");
        int ex = main.compile(new String[]{"--check", "-nowarn", "-d", dir.toString(), file}, context).exitCode;
        var found = new java.util.TreeSet<String>();
        var scanner = new org.jmlspecs.openjml.visitors.JmlTreeScanner() {
            void add(Symbol sym) {
                if (sym instanceof MethodSymbol ms) found.add(ms.owner.getQualifiedName() + "#" + erased(ms));
            }
            @Override public void visitApply(com.sun.tools.javac.tree.JCTree.JCMethodInvocation t) {
                add(com.sun.tools.javac.tree.TreeInfo.symbol(t.meth));
                super.visitApply(t);
            }
            @Override public void visitNewClass(com.sun.tools.javac.tree.JCTree.JCNewClass t) {
                add(t.constructor);
                super.visitNewClass(t);
            }
            @Override public void visitReference(com.sun.tools.javac.tree.JCTree.JCMemberReference t) {
                add(t.sym);
                super.visitReference(t);
            }
        };
        for (var u: units) scanner.scan((com.sun.tools.javac.tree.JCTree) u);
        var qs = new ArrayList<String>();
        for (String c: found) qs.add(q(c));
        System.out.println("{\"file\":" + q(file) + ",\"exit\":" + ex + ",\"calls\":[" + String.join(",", qs) + "]}");
    }

    /** The JML modifiers (as written) of a declaration */
    static String mods(com.sun.tools.javac.tree.JCTree.JCModifiers mods) {
        var names = new ArrayList<String>();
        if (mods instanceof JmlTree.JmlModifiers jm) {
            for (var t: jm.jmlmods) names.add(q(t.toString()));
        }
        for (var a: mods.annotations) names.add(q("@" + a.annotationType));
        return "[" + String.join(",", names) + "]";
    }

    static boolean fromJml(JmlTree.JmlSource decl) {
        var src = decl == null ? null : decl.source();
        return src != null && src.getName().endsWith(".jml");
    }

    /** Prints the public top-level classes of the unqualified exported packages of each module */
    static void inventory(List<String> modules) throws Exception {
        for (String mod: modules) {
            var ref = ModuleFinder.ofSystem().find(mod).orElseThrow();
            for (var e: ref.descriptor().exports()) {
                if (e.isQualified()) continue;
                try (var reader = ref.open()) {
                    String pdir = e.source().replace('.', '/') + "/";
                    for (String n: reader.list().filter(n -> n.startsWith(pdir) && n.endsWith(".class")
                            && n.indexOf('/', pdir.length()) < 0 && !n.contains("$")).sorted().toList()) {
                        String cn = n.substring(0, n.length() - 6).replace('/', '.');
                        try {
                            Class<?> c = Class.forName(cn, false, ClassLoader.getPlatformClassLoader());
                            if (!java.lang.reflect.Modifier.isPublic(c.getModifiers())) continue;
                            boolean dep = c.isAnnotationPresent(Deprecated.class);
                            System.out.println(mod + " " + cn + (dep ? " deprecated" : ""));
                        } catch (Throwable t) {
                            // not loadable here: skip
                        }
                    }
                }
            }
        }
    }

    static String q(String s) {
        if (s == null) return "null";
        var sb = new StringBuilder("\"");
        for (char c: s.toCharArray()) {
            switch (c) {
                case '"' -> sb.append("\\\"");
                case '\\' -> sb.append("\\\\");
                case '\n' -> sb.append("\\n");
                case '\t' -> sb.append("\\t");
                default -> { if (c < 0x20) sb.append(String.format("\\u%04x", (int) c)); else sb.append(c); }
            }
        }
        return sb.append('"').toString();
    }
}
