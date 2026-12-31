public class A {
    //@ model public int mf;
    //@ public represents mf = v;
    //@ model public static int sf;
    //@ public static represents sf = s;
    //@ model public \bigint big;
    //@ public represents big = v;
    //@ model public String str;
    //@ public represents str = t;
    //@ model public int norep;
    public int v = 5; //@ in mf, big;
    public static int s = 6; //@ in sf;
    public String t = "abc"; //@ in str;
}
