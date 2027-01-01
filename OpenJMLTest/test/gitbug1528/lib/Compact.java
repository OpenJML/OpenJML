public record Compact(int x) {
    //@ public normal_behavior
    //@   requires x >= 0;
    //@   ensures this.x == x;
    //@ pure
    public Compact { if (x < 0) throw new IllegalArgumentException(); }

    //@ public normal_behavior
    //@   requires x < 100;
    //@   ensures \result == x + 1;
    //@ pure
    public int next() { return x + 1; }

    public static final int Q = 2;
}
