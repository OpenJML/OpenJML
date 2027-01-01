// Issue #1536: a signature without parameters, as an item of --method or --exclude, matches only that overload;
// * is a wildcard; an item that matches only methods that other items also match is not reported as unmatched
public class MethodItems {
    public MethodItems() {}
    public MethodItems(int i) {}

    public void m() {}
    public void m(int i) {}
    public void xm() {}
    public void other() {}
}
