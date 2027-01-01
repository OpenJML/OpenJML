public enum Color {
    RED(1), GREEN(2) { public int h() { return 4; } };
    private final int c;
    Color(int c) { this.c = c; }
    //@ ensures \result > 0;
    //@ pure
    public int h() { return 3; }
}
