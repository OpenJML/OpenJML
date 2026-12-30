/*
 * This file is part of the OpenJML project. 
 * Author: David R. Cok
 */

package org.jmlspecs.runtime;
import java.lang.reflect.Constructor;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.math.BigInteger;
import java.util.Arrays;
import java.util.HashMap;
import java.util.Iterator;
import java.util.Map;

import org.jmlspecs.lang.*;
import org.jmlspecs.annotation.NonNull;
import org.jmlspecs.annotation.Nullable;
import org.jmlspecs.runtime.JmlAssertionError.Precondition;
import org.jmlspecs.lang.internal.TYPE;

/** 
 * This class contains utility methods used in internal translations for both
 * ESC and RAC.  In RAC, these functions are executed to provide the built-in
 * functionality; in ESC, the specifications written here are used to provide
 * background predicate logic for built-in functionality. 
 * @author David Cok
 */
public class Utils {
    public static int numVerificationErrors = 0;   

    public static final String RUNTIME = "org.jmlspecs.runtime";
    public static final String ASSERTION_FAILURE = "assertionFailureL"; // Must match the method name
    public static final String ASSERTION_FAILURE_EX = "assertionFailureE"; // Must match the method name
    // (The line numbers of assertionFailureL and createException are in RacBase)
    public static final String racpropertyname = "org.jmlspecs.openjml.rac";
    public static final String racpropertyvalue = System.getProperty(racpropertyname);

    public Utils() {
        // TODO Auto-generated constructor stub
    }
    /** Determines whether to report assertion failures as exceptions (true)
     * or error messages (false).
     */
    public static boolean useExceptions = "exception".equals(racpropertyvalue);
    
    /** Determines whether to report assertion failures as AssertionError (true)
     * or error messages (false).
     */
    public static boolean useJavaException = "assertionerror".equals(racpropertyvalue);

    public static boolean useJavaAssert = "javaassert".equals(racpropertyvalue);

    /** If true, then error messages reporting assertion failures are 
     * accompanied with a stack trace to log.errorWriter.
     */
    public static boolean showStack = "showstack".equals(racpropertyvalue);
    
    public static boolean useStdout = racpropertyvalue == null || "stdout".equals(racpropertyvalue);
    static {
        if (!useStdout && !showStack && !useExceptions && !useJavaException && !useJavaAssert) {
            System.out.println("Invalid value for property " + racpropertyname + ": " + racpropertyvalue);
        }
    }
    /** If defined, gives the exit code to use if there are RAC errors */
    public static String racExitCodeString = "org.jmlspecs.openjml.racexitcode";
    
    // FIXME - what are these for - are they used?
    static final public String invariantMethodString = "_JML$$$checkInvariant";
    static final public String staticinvariantMethodString = "_JML$$$checkStaticInvariant";
    
    /** Reports a JML assertion without a specific label indicating the kind of assertion failure */
    public static void assertionFailure(String message) {
        assertionFailureL(message,null);
    }
    
    /** Reports a JML assertion failure with optional additional information
     * @param message the message to report
     * @param optMessage possibly null additional information
     */
    public static void assertionFailure2(String message, /*@ nullable*/ String optMessage) {
        if (optMessage != null) message = message + " (" + optMessage + ")";
        assertionFailure(message);
    }
    
    /** Reports a JML assertion (any JML precondition, postcondition, etc.)
     * failure with the given message.
     * @param message The message to report
     */
    // This one is declared first to minimize changes to its location 
    public static void assertionFailureL(String message, /*@ nullable */String label) {
        countVerificationErrors(); 
        if (Utils.useExceptions) {
            throw createException(message,label); // locB in RacBase
        } else if (Utils.showStack) { 
        	Error e = createException(message,label); // locC in RacBase
        	e.printStackTrace(System.out);
        } else if (Utils.useJavaException) {
            throw new java.lang.AssertionError(message);
        } else if (Utils.useJavaAssert) {
            assert false: message;
        } else {
    	   System.out.println(message); System.out.flush();
        }
    }
    
    /** This version of runtime assertion reporting reports only using exceptions */
    public static void assertionFailureE(String message, /*@ nullable */String label) {
        countVerificationErrors();
        throw createException(message,label);
    }
    
    /** Helper method to create the appropriate class of JmlAssertion */
    static private Error createException(String message, /*@ nullable */String label) {
        String exname = System.getProperty("org.openjml.exception."+label);
        if (exname == null) {
            exname = "org.jmlspecs.runtime.JmlAssertionError" + "$" + label;
        }
        Class<?> c;
        try { c = Class.forName(exname); } catch (ClassNotFoundException e) { c = null; }
        if (c != null) {
            try {
                @SuppressWarnings("unchecked")
                Constructor<? extends Error> cc = ((Class<? extends Error>)c).getConstructor(String.class,String.class);
                if (cc != null) {
                    Error e = cc.newInstance(message,label); userErrors.add(c);
                    e.fillInStackTrace(); // locD in RacBase
                    return e;
                }
            } catch (ClassCastException e) {
                return new JmlAssertionError("User-defined JML assertion is not a subtype of java.lang.Error: " + exname
                        + System.getProperty("line.separator") + "    " + message, label);
            } catch (NoSuchMethodException e) {
                return new JmlAssertionError(message,label);
            } catch (InstantiationException e) {
                return new JmlAssertionError(message,label);
            } catch (InvocationTargetException e) {
                return new JmlAssertionError(message,label);
            } catch (IllegalAccessException e) {
                return new JmlAssertionError(message,label);
            }
        }
        return new JmlAssertionError(message,label); // locA in RacBase
    }
    
    // Handling of JML that is not well-defined (#1429): a well-definedness check fails or the evaluation throws a Throwable.
    // Either is reported once, as any assertion failure, and ends the evaluation. The code generated for RAC catches
    // the Throwable and calls the methods here, which hold the policy. (It finds them by name only: no overloading.)

    /** Thrown to end the evaluation of JML that is not well-defined, when that has been reported and assertion failures are
     * not reported by throwing errors; it is always caught by the code generated for the JML statement or clause */
    private static class Undefined extends Error {
        private static final long serialVersionUID = 1L;
        final String label;
        Undefined(String message, String label, /*@ nullable */ Throwable cause) {
            super(message, cause, false, false);
            this.label = label;
        }
    }

    /** Must match Label.UNDEFINED_EXCEPTION */
    private static final String UNDEFINED_EXCEPTION = "UndefinedException";

    /** Reports a failed well-definedness check and returns what to throw to end the evaluation */
    public static Error undefinedFailure(String message, String label) {
        assertionFailureL(message, label);
        return undefined(message, label);
    }

    /** Returns what to throw to end the evaluation after a failed well-definedness check has been reported */
    public static Error undefined(String message, String label) {
        return new Undefined(message, label, null);
    }

    /** Returns what to throw to end an evaluation after t has ended a part of it and has been reported */
    public static Error undefinedPart(Throwable t) {
        return t instanceof Undefined u ? u : new Undefined(t.toString(), UNDEFINED_EXCEPTION, t);
    }

    /** True if t says that a JML member is not in the class file, since the class was compiled without OpenJML.
     * (AbstractMethodError: the member is abstract in a supertype that was compiled with OpenJML.) */
    private static boolean isMissing(Throwable t) {
        return t instanceof NoSuchMethodError || t instanceof NoSuchFieldError || t instanceof AbstractMethodError;
    }

    /** The report for t; associated is a further line for it, or null */
    public static String undefinedMessage(Throwable t, String message, @Nullable String associated) {
        if (t instanceof NoImplementation n) return withText(message, NO_IMPLEMENTATION + "; the clause is skipped: " + n.member) + (associated == null ? "" : associated) + optionHint();
        message = message + exceptionDescription(t);
        return associated == null ? message : message + associated;
    }

    /** For JML that the program can continue without: reports t, unless that has been done. Does not return if execution
     * must not continue (cf. isUndefined). If t says that a library model member has no executable code, that is
     * reported, but not as a failure; the methods named ...Quiet do not report it. */
    public static void skipUndefined(Throwable t, String message, @Nullable String associated) {
        if (isUndefined(t, message)) assertionFailureL(undefinedMessage(t, message, associated), UNDEFINED_EXCEPTION);
    }

    public static void skipUndefinedQuiet(Throwable t, String message, @Nullable String associated) {
        if (isUndefinedQuiet(t, message)) assertionFailureL(undefinedMessage(t, message, associated), UNDEFINED_EXCEPTION);
    }

    /** For a part of an evaluation that cannot continue without it: as skipUndefined, and returns what to throw to end the
     * whole evaluation */
    public static Error leaveUndefined(Throwable t, String message, @Nullable String associated) {
        skipUndefined(t, message, associated);
        return undefinedPart(t);
    }

    public static Error leaveUndefinedQuiet(Throwable t, String message, @Nullable String associated) {
        skipUndefinedQuiet(t, message, associated);
        return undefinedPart(t);
    }

    /** Within the evaluation of other JML: ends that too, after t has been handled, unless t only says that a library
     * model member has no executable code */
    public static void endUndefined(Throwable t) {
        if (!isMissing(t)) throw undefinedPart(t);
    }

    /** Returns true if t is to be reported; false if that has been done, or if t says that a library model member has no
     * executable code, which is reported here. Does not return if execution must not continue: if t
     * is itself the report of an assertion failure, or an error of the virtual machine (continuing after a stack overflow
     * at each level of a recursive specification might take exponential time). */
    public static boolean isUndefined(Throwable t, String message) {
        if (isUndefinedQuiet(t, message)) return true;
        if (t instanceof Undefined) return false;
        int k = message.indexOf(" verify: "); // after the location, if that is shown
        String location = k < 0 ? null : message.substring(0, k);
        if (t instanceof NoSuchFieldError e) reportNoSuchField(e, location);
        else reportNoSuchMethod(t, location);
        return false;
    }

    public static boolean isUndefinedQuiet(Throwable t, String message) {
        if (t instanceof NoImplementation n) {
            boolean report = n.report;
            n.report = false;
            return report;
        }
        if (t instanceof Undefined) return false;
        if (isAssertionFailure(t)) throw (Error)t;
        if (t instanceof VirtualMachineError) throw evaluationError(t, message, true);
        return !isMissing(t);
    }

    /** For ghost code, after which execution cannot continue: reports t, if report is true and it has not been reported, and
     * returns the error for the caller to throw. If assertion failures are reported as errors, that error is the report. */
    public static Error evaluationError(Throwable t, String message, boolean report) {
        if (isAssertionFailure(t)) return (Error)t;
        String label = UNDEFINED_EXCEPTION;
        Throwable cause = t;
        if (t instanceof NoImplementation) {
            message = withText(message, t.getMessage()) + optionHint();
        } else if (t instanceof Undefined u) {
            message = u.getMessage();
            label = u.label;
            cause = u.getCause();
            report = false;
        } else {
            message = undefinedMessage(t, message, null);
        }
        if (report && useJavaException) {
            countVerificationErrors();
            return new java.lang.AssertionError(message, t);
        }
        if (report) {
            if (useExceptions) countVerificationErrors();
            else try {
                assertionFailureL(message, label);
            } catch (java.lang.AssertionError e) { // useJavaAssert
                if (e.getCause() == null) e.initCause(t);
                return e;
            }
        }
        Error e = createException(message, label);
        if (e.getCause() == null && cause != null) e.initCause(cause);
        return e;
    }

    /** For an \old expression, evaluated at its label: returns t, to be thrown where the value is used, unless t is itself
     * the report of an assertion failure */
    public static Throwable deferred(Throwable t) {
        if (isAssertionFailure(t)) throw (Error)t;
        return t;
    }

    /** The user-defined classes (org.openjml.exception.<label>) of which createException has made instances */
    private static final java.util.Set<Class<?>> userErrors = java.util.concurrent.ConcurrentHashMap.newKeySet();

    /** True if t was thrown to report an assertion failure. If assertion failures are reported as java.lang.AssertionError,
     * the failure of a Java assert statement cannot be told from one. */
    private static boolean isAssertionFailure(Throwable t) {
        return t instanceof JmlAssertionError
            || (t instanceof java.lang.AssertionError && (useJavaException || useJavaAssert))
            || userErrors.contains(t.getClass());
    }

    /** The text for an exception in the report of an assertion failure */
    public static String exceptionDescription(Throwable t) {
        return System.lineSeparator() + "    " + t;
    }

    static public void convertPrecondition(Precondition ex) {
        throw new Precondition(ex);
    }
    
    /** Used to create empty lists for RAC handling of loops */
    //@ public normal_behavior
    //@    ensures \result.size() == 0;
    static public /*@non_null pure */ <E> org.jmlspecs.lang.JMLList<E> defaultEmpty() {
        return null;
    }
    
    /** Returns true if the given class, found on the current classpath, if compiled with RAC */
    public static boolean isRACCompiled(Class<?> clazz) {
    	// The class named here must match that used in JmlCompiler.java 
        return null != clazz.getAnnotation(org.jmlspecs.annotation.RACCompiled.class);
    }

    /** Reports a JML assertion failure with the given message if the second argument is null
     * @param message the message to report if the second argument is null
     * @param v value to be tested 
     * @return the object which is the last argument
     */
    //@ ensures \result == v;
    public static <T> @Nullable T nonNullCheck(@Nullable String message, @Nullable T v) {
        if (v == null) assertionFailure(message);
        return v;
    }
    
    /** Reports a JML assertion failure with the given message if the second argument is false
     * @param message the message to report if the second argument is false
     * @param b value to be tested 
     * @param v value to be returned 
     * @return the object which is the last argument
     */
    public static <T> T trueCheck(String message, boolean b, T v) {
        if (!b) assertionFailure(message);
        return v;
    }
    
    /** Reports a JML assertion failure with the given message if the second argument 
     * is not equal to the third (this is a test for object non-equality)
     * @param message the message to report if the second argument and third arguments are not equal
     * @param o value to be tested 
     * @param v value to be returned 
     * @return the object which is the last argument
     */
    public static <T> T eqCheck(String message, Object o, T v) {
        if (o != v) assertionFailure(message);
        return v;
    }
    
    /** Reports a JML assertion with the given message if the given value is
     * not within the given range (inclusive), otherwise returns the last argument.
     */
    public static int intRangeCheck(String message, int low, int high, int v) {
        if (!(low <= v && v <= high)) assertionFailure(message);
        return v;
    }
    
    /** Reports a JML assertion with the given message if the given value is 0,
     * otherwise returns the value.
     */
    public static int zeroIntCheck(String message, int v) {
        if (v == 0) assertionFailure(message);
        return v;
    }
    
    /** Reports a JML assertion with the given message if the given value is 0,
     * otherwise returns the value.
     */
    public static long zeroLongCheck(String message, long v) {
        if (v == 0) assertionFailure(message);
        return v;
    }
    
    /** Reports a JML assertion with the given message if the given value is 0,
     * otherwise returns the value.
     */
    public static double zeroDoubleCheck(String message, double v) {
        if (v == 0) assertionFailure(message);
        return v;
    }
    
    /** Reports a JML assertion with the given message if the given value is 0,
     * otherwise returns the value.
     */
    public static float zeroFloatCheck(String message, float v) {
        if (v == 0) assertionFailure(message);
        return v;
    }
    
    /** Reports a JML assertion with the given message if the given value is 0,
     * otherwise returns the value.
     */
    public static short zeroShortCheck(String message, short v) {
        if (v == 0) assertionFailure(message);
        return v;
    }
    
    /** Reports a JML assertion with the given message if the given value is 0,
     * otherwise returns the value.
     */
    public static byte zeroByteCheck(String message, byte v) {
        if (v == 0) assertionFailure(message);
        return v;
    }
    
    /** Reports a JML assertion with the given message if the given value is 0,
     * otherwise returns the value.
     */
    public static char zeroCharCheck(String message, char v) {
        if (v == 0) assertionFailure(message);
        return v;
    }
    
    /** Returns the name of the class of the argument */
    public static String typeName(Throwable t) {
        return t.getClass().toString();
    }
    
    /** Tests that an array and all the elements of the array are non-null 
     * @param array the array to test
     * @return true if all elements are not null, false if at least one is
     */
    public static boolean nonnullElementCheck(Object[] array) {
        if (array == null) return false;        
        for (Object o: array) {
            if (o == null || (o instanceof Object[] oo && !nonnullElementCheck(oo))) return false;
        }
        return true;
    }

    /** Whether no element at the given depth of nested arrays is null (depth 1: the array's own elements); null
     *  arrays have no elements */
    public static boolean noNullElements(Object array, int depth) {
        if (!(array instanceof Object[] a)) return true;
        for (Object o: a) {
            if (depth == 1 ? o == null : !noNullElements(o, depth-1)) return false;
        }
        return true;
    }
    
    // The report... methods provide a mechanism for reporting
    // values encountered during execution.
    
    /** Just prints out a message */
    public static void report(String str) {
        System.out.println(str);
    }
    
    /** The missing ghost/model fields and model methods already reported, so each is reported once per run (#1050) */
    private static final java.util.Set<String> reportedMissing = java.util.concurrent.ConcurrentHashMap.newKeySet();

    public static void reportNoSuchField(NoSuchFieldError t, @Nullable String location) {
        reportMissing(t, location, "Skipping a specification clause because it contains an uncompiled ghost or model field: ");
    }
    
    /** Must match Strings.modelFieldMethodPrefix */
    private static final String MODEL_FIELD_METHOD_PREFIX = "`model$";

    /** Reports a missing model method (location is then not shown), or model field, which is compiled as a method */
    private static void reportNoSuchMethod(Throwable t, @Nullable String location) {
        if (String.valueOf(t.getMessage()).contains(MODEL_FIELD_METHOD_PREFIX)) {
            reportMissing(t, location, "Skipping a specification clause because it contains an uncompiled model field: ");
        } else {
            reportMissing(t, null, "Skipping a specification clause because it contains an uncompiled model method: "); // FIXME - the location of the call
        }
    }

    /** Reports a clause skipped for a missing member, once per member and location; the stack only with showstack */
    private static void reportMissing(Throwable t, @Nullable String location, String prefix) {
        String full = String.valueOf(t.getMessage()).replace(MODEL_FIELD_METHOD_PREFIX, "");
        if (t instanceof AbstractMethodError) full = full.replaceFirst("^.* resolved method (?=')", ""); // cf. HotSpot's message
        if (!reportedMissing.add(full + "|" + location)) return;
        String msg = full;
        int k = msg.indexOf('(');
        if (k >= 0) msg = msg.substring(0,k);
        msg = prefix + msg;
        if (location != null) msg = msg + " (" + location + ")";
        if (showStack) t.printStackTrace(System.out);
        report(msg);
    }
    
    /** Reports a byte value under the given key
     * @param key the identifier for the value
     * @param v the value to report
     * @return the value of v
     */
    public static byte reportByte(String key, byte v) {
        report("LABEL " + key + " = " + v);
        return v;
    }

    /** Reports a short value under the given key
     * @param key the identifier for the value
     * @param v the value to report
     * @return the value of v
     */
    public static short reportShort(String key, short v) {
        report("LABEL " + key + " = " + v);
        return v;
    }

    /** Reports a char value under the given key
     * @param key the identifier for the value
     * @param v the value to report
     * @return the value of v
     */
    public static char reportChar(String key, char v) {
        report("LABEL " + key + " = " + v);
        return v;
    }

    /** Reports a long value under the given key
     * @param key the identifier for the value
     * @param v the value to report
     * @return the value of v
     */
    public static long reportLong(String key, long v) {
        report("LABEL " + key + " = " + v);
        return v;
    }

    /** Reports a float value under the given key
     * @param key the identifier for the value
     * @param v the value to report
     * @return the value of v
     */
    public static float reportFloat(String key, float v) {
        report("LABEL " + key + " = " + v);
        return v;
    }

    /** Reports a double value under the given key
     * @param key the identifier for the value
     * @param v the value to report
     * @return the value of v
     */
    public static double reportDouble(String key, double v) {
        report("LABEL " + key + " = " + v);
        return v;
    }

    /** Reports a boolean value under the given key
     * @param key the identifier for the value
     * @param v the value to report
     * @return the value of v
     */
    public static boolean reportBoolean(String key, boolean v) {
        report("LABEL " + key + " = " + v);
        return v;
    }

    /** Reports a int value under the given key
     * @param key the identifier for the value
     * @param v the value to report
     * @return the value of v
     */
    public static int reportInt(String key, int v) {
        report("LABEL " + key + " = " + v);
        return v;
    }

    /** Reports a Object value under the given key
     * @param key the identifier for the value
     * @param v the value to report
     * @return the value of v
     */
    public static Object reportObject(String key, Object v) {
        report("LABEL " + key + " = " + v);
        return v;
    }


    static public void callClassInvariant(Object o, String fqClassName) {
        String ms = "???";
        try {
            Class<?> clazz = Class.forName(fqClassName);
            ms = invariantMethodString + "$$" + fqClassName.replace(".","$");
            Method m = clazz.getMethod(ms);
            m.invoke(o);
        } catch (Exception e) {
            // If no class or method found, we ignore
            //System.out.println("FAILED TO CALL INVARIANT FOR " + ms + " " + e.getMessage());
            //e.printStackTrace(System.out);
        }
    }
    
    static public void callStaticClassInvariant(String fqClassName) {
        try {
            Class<?> clazz = Class.forName(fqClassName);
            Method m = clazz.getMethod(staticinvariantMethodString);
            m.invoke(null);
        } catch (Exception e) {
            //System.out.println("FAILED TO CALL STATIC INVARIANT FOR " + fqClassName);
            //e.printStackTrace(System.out);
            // If no class or method found, we ignore
        }
    }
    
//    public static boolean equalTYPE(IJMLTYPE t1, IJMLTYPE t2) {
//        if (t1 == t2) return true;
//        if (t1 == null || t2 == null) return false;
//        return t1.equals(t2);
//    }
//    
//
//    // TODO - document - this and following
//    public static @NonNull IJMLTYPE makeTYPE(@NonNull Class<?> base, @NonNull IJMLTYPE... args) {
//        return JmlTypeRac.make(base,args);
//    }
//    
//    public static  IJMLTYPE makeTYPEN(Class<?> base) {
//        return JmlTypeRac.make(base,null);
//    }
//    
//    public static  IJMLTYPE makeTYPEQ() {
//        return JmlTypeRac.make(null,null);
//    }
//    
//    public static final IJMLTYPE[] emptyArgs = {};
//    
//    public static @NonNull IJMLTYPE makeTYPE0(@NonNull Class<?> base) {
//        if (base == null) return null;
//        return JmlTypeRac.make(base,emptyArgs);
//    }
//    
//    public static @NonNull IJMLTYPE makeTYPE1(@NonNull Class<?> base, @NonNull IJMLTYPE a0) {
//        if (base == null) return null;
//        return JmlTypeRac.make(base,new IJMLTYPE[]{a0});
//    }
//    
//    public static @NonNull IJMLTYPE makeTYPE2(@NonNull Class<?> base, @NonNull IJMLTYPE a0, @NonNull IJMLTYPE a1) {
//        if (base == null) return null;
//        return JmlTypeRac.make(base,new IJMLTYPE[]{a0,a1});
//    }
//    
//    public static  Class<?> erasure(IJMLTYPE t) {
//        return t.erasure();
//    }
//    
//    public static IJMLTYPE[] typeargs(IJMLTYPE t) {
//        return t.typeargs();
//    }
//    
//    public static boolean isArray(IJMLTYPE t) {
//        return t.erasure().isArray();
//    }
//    
//    public static Class<?> getJavaComponentType(Class<?> t) {
//        return (t.getComponentType());
//    }
//    
//    public static IJMLTYPE getJMLComponentType(IJMLTYPE t) {
//        return makeTYPE0(t.erasure().getComponentType());
//    }
//    
//    
    public static String getClassName(Object o) {
        return o.getClass().getName();
    }
    
    public static String concat(String s1, String s2) {
        return s1 + s2;
    }
//    
//    public static boolean isSubTypeOf(IJMLTYPE t, IJMLTYPE tt) {
//        try {
//            return tt.erasure().isAssignableFrom(t.erasure());
//        } catch (java.lang.IncompatibleClassChangeError e) {
//            System.err.println("ISTO: " + t.erasure() + " " + tt.erasure());
//            return false;
//        }
//    }
//    
//    public static boolean isEqualTo(IJMLTYPE t, IJMLTYPE tt) {
//        if (t == tt) return true;
//        if (t == null || tt == null) return false;
//        return tt.erasure() == t.erasure();
//    }
    
    public static <T> Iterator<T> iterator(Iterable<T> iterable) {
        return iterable.iterator();
    }
    
    public static <T> T next(Iterator<T> iterable) {
        return iterable.next();
    }
    
    public static boolean hasNext(Iterator<?> iterable) {
        return iterable.hasNext();
    }
    
//    // TODO - document this and following
//    private static class JmlTypeRac implements IJMLTYPE {
//
//        final private Class<?> base;
//        final private IJMLTYPE[] args;
//        final private static Map<IJMLTYPE,IJMLTYPE> internSet = new HashMap<IJMLTYPE,IJMLTYPE>();
//        
//        public static IJMLTYPE make(Class<?> base, IJMLTYPE[] args) {
//            JmlTypeRac t = new JmlTypeRac(base,args);
//            return t.intern();
//        }
//        
//        public String toString() {
//            if (base == null) return "?"; // FIXME - really this is just unknown, not a wildcard
//            String s = base.toString();
//            if (args != null && args.length > 0) {
//                s = s + "<";
//                boolean first = true;
//                for (IJMLTYPE t: args) {
//                    if (first) first = false; else s = s + ",";
//                    s = s + t.toString();
//                }
//                s = s + ">";
//            }
//            return s;
//        }
//        
//        private IJMLTYPE intern() {
//            IJMLTYPE tt = internSet.get(this);
//            if (tt == null) {
//                tt = this;
//                internSet.put(this,this);
//            }
//            return tt;
//        }
//        
//        private JmlTypeRac(Class<?> base, IJMLTYPE... args) {
//            this.base = base;
//            this.args = args;
//        }
//
//        @Override
//        public IJMLTYPE[] typeargs() {
//            return args;
//        }
//
//        @Override
//        public boolean equals(IJMLTYPE t) {
//            return isEqualTo(this,t);
//        }
//        
//        //JAVA16  @Override
//        public int hashCode() {
//            if (base == null) return 0;
//            int i = base.hashCode();
//            int k = 0;
//            for (IJMLTYPE t: args) i = i + (t.hashCode()<< (++k));
//            return i;
//        }
//
//        @Override
//        public Class<?> erasure() {
//            return base;
//        }
//
//        @Override
//        public boolean isArray() {
//            return base.isArray();
//        }
//
//        @Override
//        public boolean isSubtypeOf(IJMLTYPE t) {
//            return t.erasure().isAssignableFrom(this.base);
//        }
//        
//        @Override  // FIXME - does not work for arrays of JML types with type arguments.
//        public IJMLTYPE getComponentType() {
//            if (!base.isArray()) return null;
//            return Utils.getJMLComponentType(this);
//        }
//
//    }
    
    public static interface ValueBool {
        public boolean value(final Object[] args);
    }

    public static interface ValueInt {
        public int value(final Object[] args);
    }

    public static interface ValueShort {
        public short value(final Object[] args);
    }

    public static interface ValueChar {
        public char value(final Object[] args);
    }

    public static interface ValueLong {
        public long value(final Object[] args);
    }

    public static interface ValueByte {
        public byte value(final Object[] args);
    }

    public static interface ValueFloat {
        public float value(final Object[] args);
    }

    public static interface ValueDouble {
        public double value(final Object[] args);
    }

    public static interface Value<T> {
        public T value(final Object[] args);
    }
    

    /** Makes a new copy of the argument */
    public static <T> T[] copyArray(T[] o) {
        T[] n = Arrays.copyOf(o,o.length);
        return n;
    }
    
    /** Makes a new copy of the argument */
    public static byte[] copyByteArray(byte[] o) {
        return Arrays.copyOf(o,o.length);
    }
    
    /** Makes a new copy of the argument */
    public static int[] copyIntArray(int[] o) {
        return Arrays.copyOf(o,o.length);
    }
    
    /** Makes a new copy of the argument */
    public static short[] copyShortArray(short[] o) {
        return Arrays.copyOf(o,o.length);
    }
    
    /** Makes a new copy of the argument */
    public static char[] copyCharArray(char[] o) {
        return Arrays.copyOf(o,o.length);
    }
    
    /** Makes a new copy of the argument */
    public static boolean[] copyBooleanArray(boolean[] o) {
        return Arrays.copyOf(o,o.length);
    }
    
    /** Makes a new copy of the argument */
    public static double[] copyDoubleArray(double[] o) {
        return Arrays.copyOf(o,o.length);
    }
    
    /** Makes a new copy of the argument */
    public static float[] copyFloatArray(float[] o) {
        return Arrays.copyOf(o,o.length);
    }
    
    public static String toStringObject(Object o) {
        return o == null ? "null" : o.toString();
    }
    
    public static String toStringBoolean(boolean b) {
        return Boolean.toString(b);
    }
    
    public static String toStringInt(int b) {
        return Integer.toString(b);
    }
    
    public static String toStringLong(long b) {
        return Long.toString(b);
    }
    
    public static String toStringShort(short b) {
        return Short.toString(b);
    }
    
    public static String toStringByte(byte b) {
        return Byte.toString(b);
    }
    
    public static String toStringFloat(float b) {
        return Float.toString(b);
    }
    
    public static String toStringDouble(double b) {
        return Double.toString(b);
    }
    
    public static String toStringChar(char b) {
        return Character.toString(b);
    }
    
    /** Thrown to end the evaluation of JML that uses a model field without a represents clause or a model method without a
     *  body, in the class of the object or its supertypes (#1098) */
    private static class NoImplementation extends Undefined {
        private static final long serialVersionUID = 1L;
        final String member;
        boolean report; // whether it is still to be reported
        NoImplementation(String member, boolean report) {
            super(NO_IMPLEMENTATION + ": " + member, UNDEFINED_EXCEPTION, null);
            this.member = member;
            this.report = report;
        }
    }

    private static final String NO_IMPLEMENTATION = "JML model field or method has no implementation";

    /** The default implementation of a model field or method: the JML statement or clause that uses it is skipped, which is
     *  reported if report is true. A ghost statement cannot be skipped: that ends the program. */
    public static void noImplementation(String member, boolean report) {
        throw new NoImplementation(member, report);
    }

    private static final java.util.concurrent.atomic.AtomicBoolean optionHintGiven = new java.util.concurrent.atomic.AtomicBoolean();

    /** A line, for the first report of a missing implementation only, that refers to the option that controls it */
    private static String optionHint() {
        return optionHintGiven.getAndSet(true) ? "" : "\n    (see the option --rac-missing-model-rep)";
    }

    /** The location and source line of message, the report of an undefined expression, but with the given text */
    private static String withText(String message, String text) {
        int k = message.indexOf(" verify: ");
        int begin = k < 0 ? 0 : k + " verify: ".length();
        int end = message.indexOf('\n', begin);
        return message.substring(0, begin) + text + (end < 0 ? "" : message.substring(end));
    }

    /** True if e is RAC's signal that an evaluation of JML is to end: not an exception of the program, so it is not checked
     *  against signals and signals_only clauses (#1380, #1098) */
    public static boolean isEndOfEvaluation(Throwable e) {
        return e instanceof Undefined;
    }

    /** Used just for debugging - a breakpoint is kept set within the method */
    public boolean print(String msg) {
        System.out.println(msg);
        return true;
    }
    
    public static void countVerificationErrors() {
        final String racExitCode = System.getProperty(racExitCodeString);
        if (numVerificationErrors == 0 && racExitCode != null) {
            Thread t = new Thread() {
                @Override
                public void run() {
                    int exitcode = 1;
                    try {
                        exitcode = Integer.parseInt(racExitCode);
                    } catch (Exception e) {
                        // just continue
                    }
                    System.out.println(numVerificationErrors + " verification error" +
                            (numVerificationErrors>1?"s":""));
                    java.lang.Runtime.getRuntime().halt(exitcode);
                }
            };
            java.lang.Runtime.getRuntime().addShutdownHook(t);
        }
        numVerificationErrors++;
    }
    
    // FIXME - get rid of this and use TYPE.of in JmlTreeUtils
    public TYPE makeTYPE0(Class<?> clazz) {
        return TYPE.of(clazz, TYPE.noargs);
    }
    
    public static void println(Object ... exprs) {
        if (exprs != null && exprs.length > 0) {
            System.out.print(java.util.Objects.toString(exprs[0]));
            for (int i = 1; i < exprs.length; i++) {
                System.out.print(" ");
                System.out.print(java.util.Objects.toString(exprs[i]));
            }
        }
        System.out.println();
    }
    
}
