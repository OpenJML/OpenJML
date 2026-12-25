// A Java method declared in a .jml that the source class only inherits is an error, not a crash (#1375)
public class A {
    public int m() { return 0; }
}
