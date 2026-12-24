// 'abstract' is not allowed on an enum declaration, in a .jml as in a .java (#1266)
public enum E {
    A { int f() { return 1; } },
    B { int f() { return 2; } };
    abstract int f();
}
