// Boxing and valueOf give the same object for equal values in the range that Java guarantees: all bytes, chars up to 127,
// and -128..127 for short, int and long. Only the checks marked ERROR are to be reported.
@SuppressWarnings("removal")
public class TestJava {
    static void constantInteger() {
        Integer i = 127, j = 127, k = -128, l = -128;
        //@ check i == j & k == l & i != k;
    }
    //@ requires -128 <= a <= 127 & -128 <= b <= 127;
    static void variableInteger(int a, int b) {
        Integer i = a, j = b;
        //@ check (i == j) == (a == b);
    }
    //@ requires -128 <= a <= 127 & -128 <= b <= 127;
    static void valueOfInteger(int a, int b) {
        Integer i = Integer.valueOf(a), j = Integer.valueOf(b), k = a;
        //@ check (i == j) == (a == b);
        //@ check i == k;
    }
    static void constructedInteger(int a) {
        Integer before = new Integer(a);
        Integer i = a;
        Integer after = new Integer(a);
        //@ check -128 <= a <= 127 ==> (i != before & i != after);
        //@ check i.equals(before);
    }
    static void wrongSameInteger() {
        Integer i = 1, j = 1;
        //@ check i != j; // ERROR
    }
    static void wrongConstantInteger() {
        Integer i = 128, j = 128;
        //@ check i == j; // ERROR
    }
    static void wrongDistinctInteger() {
        Integer i = 128, j = 128;
        //@ check i != j; // ERROR: the cache may be larger
    }
    static void wrongVariableInteger(int a) {
        Integer i = a, j = a;
        //@ check i == j; // ERROR
    }
    static void wrongValueOfInteger(int a) {
        Integer i = Integer.valueOf(a), j = Integer.valueOf(a);
        //@ check i == j; // ERROR
    }
    static void constantLong() {
        Long i = 127L, j = 127L, k = -128L, l = -128L;
        //@ check i == j & k == l & i != k;
    }
    //@ requires -128 <= a <= 127 & -128 <= b <= 127;
    static void variableLong(long a, long b) {
        Long i = a, j = b;
        //@ check (i == j) == (a == b);
    }
    //@ requires -128 <= a <= 127 & -128 <= b <= 127;
    static void valueOfLong(long a, long b) {
        Long i = Long.valueOf(a), j = Long.valueOf(b), k = a;
        //@ check (i == j) == (a == b);
        //@ check i == k;
    }
    static void constructedLong(long a) {
        Long before = new Long(a);
        Long i = a;
        Long after = new Long(a);
        //@ check -128 <= a <= 127 ==> (i != before & i != after);
        //@ check i.equals(before);
    }
    static void wrongSameLong() {
        Long i = 1L, j = 1L;
        //@ check i != j; // ERROR
    }
    static void wrongConstantLong() {
        Long i = 128L, j = 128L;
        //@ check i == j; // ERROR
    }
    static void wrongDistinctLong() {
        Long i = 128L, j = 128L;
        //@ check i != j; // ERROR: the cache may be larger
    }
    static void wrongVariableLong(long a) {
        Long i = a, j = a;
        //@ check i == j; // ERROR
    }
    static void wrongValueOfLong(long a) {
        Long i = Long.valueOf(a), j = Long.valueOf(a);
        //@ check i == j; // ERROR
    }
    static void constantShort() {
        Short i = 127, j = 127, k = -128, l = -128;
        //@ check i == j & k == l & i != k;
    }
    //@ requires -128 <= a <= 127 & -128 <= b <= 127;
    static void variableShort(short a, short b) {
        Short i = a, j = b;
        //@ check (i == j) == (a == b);
    }
    //@ requires -128 <= a <= 127 & -128 <= b <= 127;
    static void valueOfShort(short a, short b) {
        Short i = Short.valueOf(a), j = Short.valueOf(b), k = a;
        //@ check (i == j) == (a == b);
        //@ check i == k;
    }
    static void constructedShort(short a) {
        Short before = new Short(a);
        Short i = a;
        Short after = new Short(a);
        //@ check -128 <= a <= 127 ==> (i != before & i != after);
        //@ check i.equals(before);
    }
    static void wrongSameShort() {
        Short i = 1, j = 1;
        //@ check i != j; // ERROR
    }
    static void wrongConstantShort() {
        Short i = 128, j = 128;
        //@ check i == j; // ERROR
    }
    static void wrongDistinctShort() {
        Short i = 128, j = 128;
        //@ check i != j; // ERROR: the cache may be larger
    }
    static void wrongVariableShort(short a) {
        Short i = a, j = a;
        //@ check i == j; // ERROR
    }
    static void wrongValueOfShort(short a) {
        Short i = Short.valueOf(a), j = Short.valueOf(a);
        //@ check i == j; // ERROR
    }
    static void constantByte() {
        Byte i = 127, j = 127, k = -128, l = -128;
        //@ check i == j & k == l & i != k;
    }
    static void variableByte(byte a, byte b) {
        Byte i = a, j = b;
        //@ check (i == j) == (a == b);
    }
    static void valueOfByte(byte a, byte b) {
        Byte i = Byte.valueOf(a), j = Byte.valueOf(b), k = a;
        //@ check (i == j) == (a == b);
        //@ check i == k;
    }
    static void constructedByte(byte a) {
        Byte before = new Byte(a);
        Byte i = a;
        Byte after = new Byte(a);
        //@ check (i != before & i != after);
        //@ check i.equals(before);
    }
    static void wrongSameByte() {
        Byte i = 1, j = 1;
        //@ check i != j; // ERROR
    }
    static void constantCharacter() {
        Character i = 127, j = 127, k = 0, l = 0;
        //@ check i == j & k == l & i != k;
    }
    //@ requires a <= 127 & b <= 127;
    static void variableCharacter(char a, char b) {
        Character i = a, j = b;
        //@ check (i == j) == (a == b);
    }
    //@ requires a <= 127 & b <= 127;
    static void valueOfCharacter(char a, char b) {
        Character i = Character.valueOf(a), j = Character.valueOf(b), k = a;
        //@ check (i == j) == (a == b);
        //@ check i == k;
    }
    static void constructedCharacter(char a) {
        Character before = new Character(a);
        Character i = a;
        Character after = new Character(a);
        //@ check a <= 127 ==> (i != before & i != after);
        //@ check i.equals(before);
    }
    static void wrongSameCharacter() {
        Character i = 1, j = 1;
        //@ check i != j; // ERROR
    }
    static void wrongConstantCharacter() {
        Character i = 128, j = 128;
        //@ check i == j; // ERROR
    }
    static void wrongDistinctCharacter() {
        Character i = 128, j = 128;
        //@ check i != j; // ERROR: the cache may be larger
    }
    static void wrongVariableCharacter(char a) {
        Character i = a, j = a;
        //@ check i == j; // ERROR
    }
    static void wrongValueOfCharacter(char a) {
        Character i = Character.valueOf(a), j = Character.valueOf(a);
        //@ check i == j; // ERROR
    }
    static void toObject() {
        Object o = 42, p = 42;
        //@ check o == p & o instanceof Integer;
    }
    static int f;
    //@ assignable \everything;
    static void havoc() { f = 1; }
    static void acrossCall() {
        Integer i = 100;
        havoc();
        Integer j = 100;
        //@ check i == j;
    }
    static void inArray(byte b) {
        Byte[] a = { b, b };
        //@ check a[0] == a[1];
    }
    //@ requires 0 <= n < 100;
    //@ ensures \result == Integer.cached(n + 1);
    static Integer returned(int n) { return n + 1; }

    static void wrongFloating() {
        Double d = 1.0, e = 1.0;
        //@ check d == e; // ERROR
    }
}
