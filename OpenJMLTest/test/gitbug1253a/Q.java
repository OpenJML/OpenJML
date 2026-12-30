public record Q(int lo, int hi) {
    public Q {
        if (lo < 0 || lo > hi) throw new IllegalArgumentException();
    }

    public int length() {
        return hi - lo;
    }
}
