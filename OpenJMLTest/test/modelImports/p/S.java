package p;
public class S {
  public static final int sx = 1;
  //@ ensures \result == 2;
  public static /*@ pure */ int sm() { return 2; }
  public static class N {}
}
