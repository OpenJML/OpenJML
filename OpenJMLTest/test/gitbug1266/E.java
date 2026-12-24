// An enum whose constants implement its abstract method is implicitly abstract; that is not a
// modifier mismatch when the .java is its own specification (#1266)
public enum E {
    A { int f() { return 1; } },
    B { int f() { return 2; } };
    abstract int f();
}
