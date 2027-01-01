public enum Op {
    PLUS { public int h() { return 4; } }, MINUS { public int h() { return 5; } };
    //@ ensures \result > 0;
    //@ pure
    public abstract int h();
}
