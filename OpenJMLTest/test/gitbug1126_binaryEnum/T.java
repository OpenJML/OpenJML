import java.lang.annotation.RetentionPolicy;

// RetentionPolicy is known only from its class file and has no .jml (#1126)
public class T {
    public void distinct() {
        //@ assert RetentionPolicy.SOURCE != RetentionPolicy.CLASS;
        //@ assert RetentionPolicy.CLASS != RetentionPolicy.RUNTIME;
        //@ assert RetentionPolicy.SOURCE != null;
    }
    public void ordinals() {
        //@ assert RetentionPolicy.SOURCE.ordinal() == 0;
        //@ assert RetentionPolicy.CLASS.ordinal() == 1;
        //@ assert RetentionPolicy.RUNTIME.ordinal() == 2;
    }
    public void names() {
        //@ assert RetentionPolicy.CLASS.name() == "CLASS";
    }
    public void oneOf(RetentionPolicy p) {
        //@ assume p != null && p != RetentionPolicy.SOURCE && p != RetentionPolicy.CLASS;
        //@ assert p == RetentionPolicy.RUNTIME;
    }
    public void values() {
        RetentionPolicy[] v = RetentionPolicy.values();
        //@ assert v.length == 3 && v[1] == RetentionPolicy.CLASS;
        //@ assert RetentionPolicy._JMLvalues.length == 3 && RetentionPolicy._JMLvalues[2] == RetentionPolicy.RUNTIME;
    }
    public void wrongOrdinal() {
        //@ assert RetentionPolicy.SOURCE.ordinal() == 1; // ERROR
    }
}
