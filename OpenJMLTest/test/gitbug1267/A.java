// A use of an annotation member, where the annotation type's source (Z.java) is processed after this file (#1267)
@Z(ser = true)
public class A {
    //@ ensures \result == 1;
    public int m() { return 1; }
}
