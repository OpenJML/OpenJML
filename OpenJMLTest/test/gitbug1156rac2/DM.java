// RAC: the implicit default constructor is pure, so <clinit> creating the class's own non-null static
// field does not report "non-null field is null" (#1156, cf. returnNullity)
public class DM {
    public static void main(String... args) {
        System.out.println(D.INST != null);
    }
}

class D {
    public static D INST = new D();
}
