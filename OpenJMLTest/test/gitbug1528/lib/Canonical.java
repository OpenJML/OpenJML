public record Canonical(int x) {
    //@ public normal_behavior
    //@   ensures this.x == x;
    //@ pure
    public Canonical(int x) { this.x = x; }

    //@ public normal_behavior
    //@   ensures this.x == 0;
    //@ pure
    public Canonical() { this(0); }
}
