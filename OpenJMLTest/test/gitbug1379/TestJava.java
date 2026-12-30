// #1379: a for-each loop with a non-null variable checks each element it reads, if the element type is nullable;
// an element of a non-null type is assumed non-null. The null reports are PossiblyNullInitialization at the variable.
// Each 'check false' must fail: it shows that the loop body is feasible.
import org.jmlspecs.annotation.*;
import java.util.*;

public class TestJava {

    // Arrays

    public static void arrayBreak() {
        @Nullable String[] arr = new String[2];
        arr[0] = "a";
        //@ loop_invariant \count == 0;
        for (String s : arr) { break; } // OK: only arr[0] is read
    }

    public static void arrayBreakNoInvariant() {
        @Nullable String[] arr = new String[2];
        arr[0] = "a";
        for (String s : arr) { break; } // null: without the invariant, any element may be the one read
    }

    public static void array(@Nullable String[] arr) {
        for (String s : arr) { // null
            //@ check s != null;
            //@ check false; // must fail
        }
    }

    //@ requires \nonnullelements(arr);
    public static void arrayNonNullElements(@Nullable String[] arr) {
        for (String s : arr) { }
    }

    //@ requires arr.length == 2 && arr[0] != null && arr[1] != null;
    public static void arrayChanged(@Nullable String[] arr) {
        //@ loop_modifies arr[*];
        for (String s : arr) { // null, in the second iteration
            arr[1] = null;
        }
    }

    public static void arrayNonNullType(String[] arr) {
        //@ loop_modifies arr[*];
        for (String s : arr) {
            arr[0] = "x";
            //@ check s != null;
            //@ check false; // must fail
        }
    }

    public static void arrayNullableVariable(@Nullable String[] arr) {
        for (@Nullable String s : arr) {
            //@ check s != null; // must fail
        }
    }

    public static void arrayUnbox(@Nullable Integer[] arr) {
        for (int i : arr) { } // PossiblyNullUnbox
    }

    public static void arrayUnboxNonNullType(Integer[] arr) {
        for (int i : arr) { }
    }

    // Iterables

    public static void list(List<@Nullable String> c) {
        for (String s : c) { // null
            //@ check s != null;
            //@ check false; // must fail
        }
    }

    public static void listExplicit(List<@Nullable String> c) {
        for (@NonNull String s : c) { // null
            int k = s.length();
        }
    }

    public static void listNonNullType(List<String> c) {
        for (String s : c) {
            //@ check s != null;
            //@ check false; // must fail
        }
    }

    public static void listNullableVariable(List<@Nullable String> c) {
        for (@Nullable String s : c) {
            //@ check s != null; // must fail
        }
    }

    public static void listVar(List<@Nullable String> c) {
        for (var s : c) { // null: as in 'var s = x;', s has the default nullity
            //@ check s != null;
        }
    }

    public static void listUnbox(List<@Nullable Integer> c) {
        for (int i : c) { } // PossiblyNullUnbox
    }

    public static void listWildcard(List<? extends @Nullable String> c) {
        for (String s : c) { } // null
    }

    // Type variables have no nullity of their own

    public static <T> void typeVariable(List<T> c, T[] arr) {
        for (T t : c) { }
        for (T t : arr) { }
    }

    // The element type is the type argument of Iterable, not of the expression's own type

    public static void noTypeArgument(NullableStrings c) {
        for (String s : c) { // null
            int k = s.length();
        }
    }

    public static void secondNullable(Second<String, @Nullable Integer> c) {
        for (Integer i : c) { } // null
    }

    public static void secondNonNull(Second<@Nullable String, Integer> c) {
        for (Integer i : c) {
            //@ check i != null;
            //@ check false; // must fail
        }
    }
}

abstract class NullableStrings implements Iterable<@Nullable String> { }

abstract class Second<K, V> implements Iterable<V> { }
