// #1372: an array whose element type allows null (e.g. a new array without an initializer) stored where the
// element type is non-null must have no null elements; reads of the elements assume they are non-null
import org.jmlspecs.annotation.*;

public class TestJava {
    public static void newArray() {
        Integer[] t = new Integer[3]; // NullElement
    }

    public static void newArrayEmpty() {
        Integer[] t = new Integer[0];
    }

    //@ requires n >= 0;
    public static void newArrayParam(int n) {
        Integer[] t = new Integer[n]; // NullElement
    }

    //@ requires n == 0;
    public static void newArrayParamZero(int n) {
        Integer[] t = new Integer[n];
    }

    public static void newArrayNullable() {
        @Nullable Integer[] t = new @Nullable Integer[3];
        @Nullable Integer x = t[0];
        //@ check x == null;
    }

    public static void newPrimitive() {
        int[] t = new int[3];
        //@ check t[0] == 0;
    }

    public static void newMulti() {
        Integer[][] t = new Integer[2][3]; // NullElement
    }

    public static void newMultiEmpty() {
        Integer[][] t = new Integer[2][0];
    }

    public static void newMultiNullable() {
        @Nullable Integer[][] t = new Integer[2][3];
    }

    public static void newMultiPartial() {
        Integer[][] t = new Integer[2][]; // NullElement
    }

    public static void newMultiPartialNullable() {
        Integer [] @Nullable [] t = new Integer [2] @Nullable [];
    }

    public static void newMultiPrimitive() {
        int[][] t = new int[2][3];
        //@ check t[1][2] == 0;
    }

    public static void initializer(@Nullable Integer y) {
        Integer[] t = new Integer[]{1, y}; // NullElement
    }

    public static void initializerOK(Integer y) {
        Integer[] t = new Integer[]{1, y};
        //@ check t[1] == y;
    }

    public static void nullableToNonNull(@Nullable Integer[] a) {
        Integer[] t = a; // NullElement
    }

    //@ requires \nonnullelements(a);
    public static void nullableToNonNullOK(@Nullable Integer[] a) {
        Integer[] t = a;
    }

    //@ requires \nonnullelements(a);
    public static void loop(@Nullable Integer[] a) { // the for-each check uses the same NullElement test
        for (Integer x : a) {}
    }

    public static void loopEmpty() {
        @Nullable Integer[] a = new Integer[0];
        for (Integer x : a) {}
    }

    public static void take(Integer[] a) {}

    public static void argument() {
        take(new Integer[2]); // NullElement
    }

    public static Integer[] result() {
        return new Integer[2]; // NullElement
    }

    public static void assignment(@Nullable Integer[] a, Integer[] b) {
        b = a; // NullElement
    }
}
