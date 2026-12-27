// -Xlint:serial does not warn about ghost and model fields of JML types, but still warns about Java types
public class S implements java.io.Serializable {
    private static final long serialVersionUID = 1L;

    //@ public model \string text;
    //@ public ghost \string gtext;
    //@ public ghost \bigint big;
    //@ public ghost \real real;
    //@ public ghost \TYPE type;
    //@ public ghost \seq<String> seq;
    //@ public ghost \string[] texts;

    static class N {}
    public N bad = new N(); // WARNS
    public N[] bads = new N[1]; // WARNS
}
