// (#1489) The result of toString changes when the text does
public class TestJava {
    public void builder(char c) {
        StringBuilder s = new StringBuilder();
        s.append(c);
        String e = s.toString();
        s.append('z');
        String t = s.toString();
        //@ check e.length() == 1 & t.length() == 2;
    }

    public void buffer() {
        StringBuffer s = new StringBuffer("a");
        String e = s.toString();
        s.append("z");
        String t = s.toString();
        //@ check e.length() == 1 & t.length() == 2;
    }

    public void wrong(StringBuilder s) {
        String e = s.toString();
        s.append('z');
        String t = s.toString();
        //@ check e.length() == t.length(); // ERROR
    }
}
