// Issue #1354: every assertion fails in Java, so each method gets a warning
import java.io.File;
import java.net.*;
import java.nio.file.*;
import java.util.*;

public class TestJava {
  static void uri7() throws URISyntaxException { new URI("http", "ui", "example.org", 80, "/p", "q", "f"); assert false; }
  static void uri5() throws URISyntaxException { new URI("http", "example.org", "/p", "q", "f"); assert false; }
  static void uri4() throws URISyntaxException { new URI("http", "example.org", "/p", "f"); assert false; }
  static void uri3() throws URISyntaxException { new URI("mailto", "a@example.org", "f"); assert false; }

  static void uriGetHost()    { String s = URI.create("a").getHost();    assert s != null; }
  static void fileGetParent() { String s = new File("a").getParent();    assert s != null; }
  static void pathGetParent() { Path p = Paths.get("a").getParent();     assert p != null; }
  static void pathGetRoot()   { Path p = Paths.get("a").getRoot();       assert p != null; }
  static void pathFileName()  { Path p = Paths.get("/").getFileName();   assert p != null; }
  static void control()       { String s = new HashMap<String,String>().get("a"); assert s != null; }
}
