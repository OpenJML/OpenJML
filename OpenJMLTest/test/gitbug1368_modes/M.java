// An exception while RAC evaluates JML (check statement, precondition, postcondition) follows the RAC reporting mode:
// stdout and showstack report it and continue; exception, assertionerror and javaassert rethrow it (#1368)
public class M {
    //@ requires 10/i > 0;
    static void pre(int i) {}

    //@ ensures 10/(i-1) >= 0;
    static void post(int i) {}

    public static void main(String... args) {
        Object o = "abc";
        switch (args[0]) {
            case "check" -> { /*@ check ((Integer)o) > 0; */ }
            case "pre" -> pre(0);
            case "post" -> post(1);
        }
        System.out.println("END");
    }
}
