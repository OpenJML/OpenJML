// RAC keeps the line numbers of a record's generated methods, as javac does (#905)
public class A {
  record R(Object o) {}

  static class Bad {
    //@ skiprac
    public int hashCode() { throw new RuntimeException("bad"); }
  }

  //@ skiprac
  static void hash(R r) {
    try {
      r.hashCode();
    } catch (RuntimeException e) {
      for (var f: e.getStackTrace()) if (f.getClassName().equals("A$R")) System.out.println(f);
    }
  }

  public static void main(String... args) {
    hash(new R(new Bad()));
  }
}
