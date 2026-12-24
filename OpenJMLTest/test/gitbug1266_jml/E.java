// Same, with a separate .jml (#1266)
public enum E {
    A { int f() { return 1; } },
    B { int f() { return 2; } };
    abstract int f();
}
