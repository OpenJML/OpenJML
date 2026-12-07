// Issue #1100: a method with a body and parameters, in a model class declared in the .jml of a
// class compiled from source, crashed javac's Flow analysis when the class declaration in this
// file starts later than the method's position in the .jml

public class A {
    public int m() {
        return 1;
    }
}
