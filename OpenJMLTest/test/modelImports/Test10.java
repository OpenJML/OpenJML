public class Test10 {
  public int m() {
    return sx + sm(); // ERROR x2 - the .jml imports are not visible to Java
  }
}
