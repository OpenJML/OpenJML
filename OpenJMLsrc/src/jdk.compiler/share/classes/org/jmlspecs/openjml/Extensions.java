/*
 * This file is part of the OpenJML project. 
 * Author: David R. Cok
 */
package org.jmlspecs.openjml;

import java.io.File;
import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.net.URL;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Enumeration;
import java.util.Collection;
import java.util.Collections;
import java.util.TreeSet;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.jar.JarEntry;
import java.util.jar.JarFile;

import org.jmlspecs.openjml.IJmlClauseKind;
import org.jmlspecs.openjml.ext.*;

import com.sun.tools.javac.parser.JmlToken;
import com.sun.tools.javac.parser.Tokens.Token;
import com.sun.tools.javac.parser.Tokens.TokenKind;
import com.sun.tools.javac.util.Context;
import com.sun.tools.javac.util.Log;
import com.sun.tools.javac.util.Name;

/** This class manages classes that define extensions. It finds them at application startup, and
 * creates instances of individual extension classes for compilation contexts.
 * This class is a tool in the compiler tool chain, though without a
 * corresponding OpenJDK tool to mimic. This class is not expected to be
 * derived.
 *  */
public class Extensions {
	@SuppressWarnings("unused")
	private Extensions() {}
	
	public static @interface NonNull {}
	public static @interface Nullable {}
    protected static final Context.Key<Extensions> extensionsKey =
            new Context.Key<Extensions>();

    /** The compilation context, set when the class is instantiated */
    protected /*@ non_null */ Context context;

    //@ public constraint context == \old(context);
    
    /** A constructor for the class; this class should not be
     * instantiated directly by users - use instance instead to get a
     * singleton instance (for each compilation context).
     */
    protected Extensions(Context context) {
        context.put(extensionsKey, this);
        this.context = context;
    }
    
    /** A factory that returns a singleton instance of the class for the
     * given compilation context.
     */
    static public Extensions instance(Context context) {
        Extensions instance = context.get(extensionsKey);
        if (instance == null)
            instance = new Extensions(context);
        return instance;
    }
    
    // NOTE: The set of extensions is stored in allKinds and is independent 
    // of context.
    
    /** Finds the clause kind for the given token, if any */
    public @Nullable IJmlClauseKind findKeyword(Token token) {
    	if (token instanceof JmlToken) {
    		JmlToken jt = (JmlToken)token;
    		if (jt.jmlclausekind == null) return jt.jmlclausekind;
            String id = jt.jmlclausekind.keyword();
            IJmlClauseKind k = allKinds.get(id);
            jt.jmlclausekind = k;
            return k;    		
    	} else if (token.kind == TokenKind.IDENTIFIER){
            return allKinds.get(token.name().toString());
    	} else {
    		return null;
    	}
    }
    
    public static void synonym(String name, IJmlClauseKind kind) {
        allKinds.put(name, kind);
    }
    
    /** Finds the clause kind for the given keyword, if any */
    public @Nullable IJmlClauseKind findKeyword(Name name) {
        return allKinds.get(name.toString());
    }
    
    /** Finds the clause kind for the given keyword, if any */
    public @Nullable IJmlClauseKind findKeyword(String name) {
        return allKinds.get(name);
    }
    
    /** Finds a type or method clause kind for the given keyword, if any */
    public @Nullable IJmlClauseKind findTM(String keyword) {
        IJmlClauseKind ext = findKeyword(keyword);
        if (ext instanceof IJmlClauseKind.TypeClause || ext instanceof IJmlClauseKind.MethodClauseKind) return ext;
        return null;
    }
    
    /** Finds a statement or method clause kind for the given keyword, if any */
    public @Nullable IJmlClauseKind findSM(String keyword) {
        IJmlClauseKind ext = findKeyword(keyword);
        if (ext instanceof IJmlClauseKind.IStatementKind || ext instanceof IJmlClauseKind.MethodClauseKind) return ext;
        return null;
    }
    
    public @Nullable IJmlClauseKind.ModifierKind findModifier(String name) {
        String dotName = name;
        if (name.indexOf('.') == -1) dotName = "." + name;
        for (var k: allKinds.values()) {
            if (k instanceof IJmlClauseKind.ModifierKind mk && mk.fullAnnotation.endsWith(dotName)) return mk;
        }
        return null;
    }
    
    /** Last resort list of the extension classes in org.jmlspecs.openjml.ext, used when
     *  findClasses cannot list that package; must name every concrete JmlExtension there */
    public static final java.util.List<Class<?>> fallbackExtensions = java.util.List.of(
            // Expressions
            FrameExpressions.class,
            Functional.class,
            FunctionLikeExpressions.class,
            LocsetExtensions.class,
            MiscExpressions.class,
            MiscExtensions.class,
            Operators.class,
            QuantifiedExpressions.class,
            SingletonExpressions.class,
            StateExpressions.class,
            
            // Modifiers
            Modifiers.class,
            
            // Method clauses
            AssignableClauseExtension.class, 
            CallableClauseExtension.class, 
            ChooseClause.class, 
            MethodResourceClauseExtension.class,
            MethodDeclClauseExtension.class, 
            MethodExprClauseExtensions.class, 
            MethodExprListClauseExtensions.class, 
            MethodSimpleClauseExtensions.class, 
            RecommendsClause.class,
            SignalsClauseExtension.class, 
            SignalsOnlyClauseExtension.class, 
            
            // Statements
            Refining.class, 
            GhostModelStatement.class,
            InlinedLoopStatement.class, 
            ReachableStatement.class, 
            SetStatement.class, 
            ShowStatement.class,
            StatementExprExtensions.class, 
            
            // Type Clauses
            TypeDeclClauseExtension.class, 
            TypeExprClauseExtension.class, 
            TypeInClauseExtension.class, 
            TypeInitializerClauseExtension.class, 
            TypeMapsClauseExtension.class, 
            TypeMonitorsForClauseExtension.class, 
            TypeRepresentsClauseExtension.class, 
            TypeRWClauseExtension.class, 
            
            // Class-like data types
            DatatypeExt.class,
            
            // Field-like extensions
            ArrayFieldExtension.class,
            
            // Types
            JmlPrimitiveTypes.class,
            
            LineAnnotationClauses.class,
            MatchExt.class,
            StatementLocationsExtension.class
            );
    
    /** All clause kinds by keyword, shared by all contexts. Concurrent, so it may be read (and
     *  iterated) while an extension class registers kinds, whichever thread does so (#1176). */
    private static final Map<String,IJmlClauseKind> allKinds = new ConcurrentHashMap<>();

    /** A live, read-only view of all registered clause kinds */
    public static Collection<IJmlClauseKind> kinds() {
        return Collections.unmodifiableCollection(allKinds.values());
    }

    /** Guards one-time registration of the built-in extensions. Volatile so the flag write is
     *  visible to all threads without acquiring the lock on the fast path. */
    private static volatile boolean registered = false;

    /** The --extensions names (classes or packages) loaded in this JVM, fixed by the first compilation
     *  that registers extensions; null until then; guarded by Extensions.class */
    private static Set<String> jvmExtensions = null;

    /** The --extensions value last checked in a context, so the check runs once per context and value */
    protected static final Context.Key<String> checkedExtensionsKey = new Context.Key<>();

    // This static method runs through all the extension classes and adds
    // appropriate information to allKinds above, so extensions can be
    // looked up at runtime. The extension classes include the predefined
    // package org.jmlspecs.openjml.ext and any classes or packages given in the
    // extensions option.
    // allKinds is shared across all contexts. The built-in package is registered once per JVM
    // (the double-checked lock ensures that runs exactly once across all concurrent callers).
    // Extensions register themselves through static initializers, so they cannot be unloaded or
    // kept per compilation. Hence the first compilation in a JVM fixes the set of --extensions,
    // and a later compilation that asks for a different set is an error (#1026). A name that
    // fails to load is reported in each compilation that asks for it, and is not part of the set.
    public static void register(Context context) {
        if (!registered) {
            synchronized (Extensions.class) {
                if (!registered) {
                    Package p = ClassLoader.getSystemClassLoader().getDefinedPackage("org.jmlspecs.openjml.ext");
                    try {
                        registerPackage(context,p);
                        // \max is both a quantifier and \max(\lockset); MiscExpressions' kind handles both,
                        // so it must own the keyword, whatever the registration order (#1035)
                        synonym(MiscExpressions.bsmaxID, MiscExpressions.bsmaxKind);
                    } catch (java.io.IOException e) {
                        throw new RuntimeException(e);
                    }
                    registered = true;
                }
            }
        }
        String exts = JmlOption.langJML.equals(JmlOption.LANG.value(context)) ? null : JmlOption.EXTENSIONS.value(context);
        if (exts == null) exts = "";
        if (exts.equals(context.get(checkedExtensionsKey))) return;
        context.put(checkedExtensionsKey, exts);
        Set<String> requested = new TreeSet<>();
        for (String extname : exts.split(",")) {
            if (!extname.isEmpty()) requested.add(extname);
        }
        synchronized (Extensions.class) {
            if (jvmExtensions == null) {
                jvmExtensions = new TreeSet<>();
                for (String extname : requested) {
                    if (registerExtension(context, extname)) jvmExtensions.add(extname);
                }
                return;
            }
            boolean differs = !requested.containsAll(jvmExtensions);
            for (String extname : requested) {
                if (jvmExtensions.contains(extname)) continue;
                if (exists(extname)) differs = true;
                else Log.instance(context).error("jml.extension.failed", extname, "No such package found");
            }
            if (differs) {
                Log.instance(context).error("jml.extensions.differ", names(requested), names(jvmExtensions));
            }
        }
    }

    private static String names(Set<String> exts) {
        return exts.isEmpty() ? "none" : String.join(",", exts);
    }

    /** Whether extname names a class or a package, without initializing anything */
    private static boolean exists(String extname) {
        try {
            Class.forName(extname, false, ClassLoader.getSystemClassLoader());
            return true;
        } catch (ClassNotFoundException e) {
            return ClassLoader.getSystemClassLoader().getDefinedPackage(extname) != null;
        }
    }

    /** Registers the extension class or package named by an --extensions entry; reports and returns false on failure */
    private static boolean registerExtension(Context context, String extname) {
        try {
            Class<?> cl = Class.forName(extname);
            if (cl == null || !registerClass(context,cl)) {
                Log.instance(context).error("jml.extension.failed", extname, "Improperly formed extension");
                return false;
            }
            return true;
        } catch (ClassNotFoundException e) {
            // OK - go on to see if it is a package
        }
        try {
            Package p = ClassLoader.getSystemClassLoader().getDefinedPackage(extname); // Package.getPackage(extname);
            if (p != null) {
                registerPackage(context,p);
                return true;
            }
            Log.instance(context).error("jml.extension.failed", extname,"No such package found");
        } catch (Exception e) {
            Log.instance(context).error("jml.extension.failed", extname, e.toString());
        }
        return false;
    }
    
    /** Register all the classes in the given package, as found by findClasses() */
    public static void registerPackage(Context context, Package p) throws java.io.IOException {
        java.util.List<Class<?>> extensions;
        extensions = findClasses(context,p);
        for (Class<?> cc: extensions) {
            registerClass(context,cc);
        }
    }
    
    public static boolean registerClass(Context context, Class<?> cce) {
        // This block catches nested classes. These do not derive from JmlExtension. But as long
        // as they are nested within a JmlExtension, the class is accepted, but is already 
        // static-initialized by virtue of its containing class.
        if (!JmlExtension.class.isAssignableFrom(cce)) {
            //Utils.instance(context).note("Skipped " + cce); // debugging only
            String s = cce.toString();
            int k = s.indexOf('$');
            if (k > 0) s = s.substring(0, k);
            try { Class.forName(s); return true; } catch (ClassNotFoundException e) { 
            //Utils.instance(context).note("Not found " + s);
            }
        	return false; // Extension classes must inherit from JmlExtensionn
        }
        
        // Initializes extension classes that have just a default constructor or a no-argument constructor
        @SuppressWarnings("unchecked")
        var cc = (Class<? extends JmlExtension>)cce;
        try {
            cc.getConstructor().newInstance(); // Instance created only to perform static initialization
            //Utils.instance(context).note("Registered-A " + cc);
            return true;
        } catch (Exception e) {
        }

        // For nested extension classes that lack their own no-arg constructor,
        // loading the outer class is sufficient (static initialization runs there).
        {
            String s = cce.toString();
            int k = s.indexOf('$');
            if (k > 0) s = s.substring(0, k);
            try {
                Class.forName(s);
                //Utils.instance(context).note("Registered-C " + cc);
                return true;
            } catch (ClassNotFoundException ee) {
                Utils.instance(context).note("Not found " + s);
            }
        }
        return false;
    }
    
    // This method finds all the classes in a given package that are OpenJML
    // extensions.
    // 0) When running from the command-line jar file mode, the first method works - iterating over the contents of the jar file
    //    at least for built-in extension classes
    // 1) In the development environment, the first method of finding elements
    //    of a class works, but that does not work in an Eclipse plug-in.
    public static java.util.List<Class<?>> findClasses(Context context, Package p) throws java.io.IOException {
        ClassLoader classLoader = Thread.currentThread().getContextClassLoader();
        assert classLoader != null;
        String packageName = p.getName();
        String path = packageName.replace('.', '/');
        ArrayList<String> foundClassNames = new ArrayList<String>();
        int methodThatWorked = -1;
        String prefix = "jar:file:";
       
        // This approach works in the development environment and for the released environment.
        // It finds all the relevant classes that are compiled into the executable.
        Enumeration<URL> resources = classLoader.getResources(path);
        while (resources.hasMoreElements()) {
            URL resource = resources.nextElement();
            
            JarFile jar = null;
            try {
                String n = resource.toString().replace('\\', '/').replaceAll("%20"," "); // FIXME - use toExternalForm?
                if (n.startsWith(prefix)) {
                    int k = n.indexOf("!");
                    if (k < 0) continue;
                    jar = new JarFile(n.substring(prefix.length(),k));
                    Enumeration<JarEntry> entries = jar.entries();
                    // Really would like to iterate over the directory named
                    // by 'path', instead of over every entry in the jar file
                    while (entries.hasMoreElements()) {
                        JarEntry entry = entries.nextElement();
                        String name = entry.getName();
                        if (name.startsWith(path)) {
                            name = name.substring(path.length()+1);
                            k = name.indexOf('.');
                            if (k < 0) continue;
                            name = name.substring(0,k);
                            foundClassNames.add(name);
                        }
                    }
                    methodThatWorked = 1;

                } else {

                    File dir = new File(resource.getFile().replaceAll("%20"," ")); // FIXME - use toExternalForm?
                    File[] files = dir.listFiles();
                    if (files == null) continue;
                    for (File f: files) {
                        if (f.isDirectory()) continue;
                        String name = f.getName();
                        int k = name.indexOf('.');
                        if (k < 0) continue;
                        name = name.substring(0,k);
                        foundClassNames.add(name);
                    }
                    methodThatWorked = 2;
                }
            } catch (Exception e) {
                // Just continue - this method does not work
            } finally {
                if (jar != null) jar.close();
            }
        }

//        bl: {
//            // This approach works when running the plug-in in development mode
//            try {
//                Bundle b = Platform.getBundle("org.jmlspecs.OpenJMLUI");
//                if (b == null) break bl;
//                Enumeration<String> paths = b.getEntryPaths("/bin/" + path);
//                while (paths.hasMoreElements()) {
//                    String pn = paths.nextElement();
//                    int k = pn.lastIndexOf('/');
//                    if (k > 0) pn = pn.substring(k+1);
//                    k = pn.lastIndexOf('.');
//                    if (k > 0) pn = pn.substring(0,k);
//                    //System.out.println("FOUND3 " + pn);
//                    foundClassNames.add(pn);
//                }
//                methodThatWorked = 3;
//            } catch (Throwable e) {
//                // This will happen if we are not in a plug-in
//            }
//        }
        // Sorted, so classes initialize, and so register their keywords, in the same order on every platform
        // (directory listing order differs between file systems; #1035)
        java.util.Collections.sort(foundClassNames);
        ArrayList<Class<?>> classes = new ArrayList<Class<?>>();
        if (foundClassNames.isEmpty()) {
            // Last resort
            //Utils.instance(context).note("Last resort loading of extensions");
            for (Class<?> cl : fallbackExtensions) {
                 classes.add(cl);
            }
            methodThatWorked = 4;

        } else {
        
            for (String name: foundClassNames) {
                String fullname = packageName + "." + name;
                try {
                    Class<?> c = Class.forName(fullname);
                    if (Modifier.isAbstract(c.getModifiers())) continue;
                    classes.add(c);
                } catch (Throwable e) {
                    // Just skip if there is any exception, such as a
                    // Class or Method not found
                	//Utils.instance(context).note(true,"Failed to register " + fullname);
                }
            }
            methodThatWorked = 5;
        }
        //Utils.instance(context).note(true,"Registered extensions using technique " + methodThatWorked);
        return classes;
    }
    
    /** For debugging, prints out the contents of 'allKinds' */
    public static void dump() {
        for (var e: allKinds.entrySet()) {
            Utils.debugOut().println(e.getKey() + "\t" + e.getValue());
        }
    }
}
