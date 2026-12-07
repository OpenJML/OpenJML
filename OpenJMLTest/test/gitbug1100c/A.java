// Issue #1100: definite-assignment errors in a model class declared in the .jml of a class
// compiled from source are reported (they were silently skipped)

public class A {
    public int m() {
        return 1;
    }
}
