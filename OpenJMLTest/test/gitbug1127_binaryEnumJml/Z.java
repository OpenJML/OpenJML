// W.class is compiled from:
//   public enum W { P("p"), Q("q"); private final String name; W(String n) { name = n; } }
// Only the class file is on the classpath; specs/W.jml omits the private field 'name', which hides
// java.lang.Enum's name. That gave a warning per constant (twice) about 'name' (#1127).
public class Z {
    public void m() {
        //@ assert W.P != W.Q;
        //@ assert W.P.name() == "P" && W.Q.ordinal() == 1;
    }
}
