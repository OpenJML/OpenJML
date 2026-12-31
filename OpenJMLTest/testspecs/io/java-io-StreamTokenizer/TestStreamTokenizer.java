import java.io.*;

public class TestStreamTokenizer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        next(new StreamTokenizer(new StringReader("a 1")));
        wrong_next_1(new StreamTokenizer(new StringReader("a 1")));
        wrong_next_2(new StreamTokenizer(new StringReader("a 1")));
        pushBack(new StreamTokenizer(new StringReader("a 1")));
        wrong_pushBack_1(new StreamTokenizer(new StringReader("a 1")));
        wrong_pushBack_2(new StreamTokenizer(new StringReader("a 1")));
        syntax(new StreamTokenizer(new StringReader("a 1")));
        wrong_syntax_1(new StreamTokenizer(new StringReader("a 1")));
        wrong_syntax_2(new StreamTokenizer(new StringReader("a 1")));
        ofStream();
        wrong_ofStream();
        System.out.println("DONE");
    }

    public static void construct() throws IOException {
        StreamTokenizer t = new StreamTokenizer(new StringReader("a 1"));
        //@ check t.lineno() == 1;
        //@ check t.sval == null;
        //@ check t.ttype == -4;
    }

    public static void next(StreamTokenizer t) throws IOException {
        int k = t.nextToken();
        //@ check k == t.ttype;
        if (k == StreamTokenizer.TT_WORD) {
            //@ check t.sval != null;
        }
    }

    public static void pushBack(StreamTokenizer t) throws IOException {
        int k = t.nextToken();
        //@ assume k == StreamTokenizer.TT_WORD;
        /*@ nullable */ String s = t.sval;
        t.pushBack();
        int m = t.nextToken();
        //@ check m == k;
        //@ check t.sval == s;
    }

    public static void syntax(StreamTokenizer t) throws IOException {
        int n = t.lineno();
        t.resetSyntax();
        t.wordChars('a', 'z');
        t.whitespaceChars(0, ' ');
        t.ordinaryChars('0', '9');
        t.ordinaryChar('/');
        t.commentChar('#');
        t.quoteChar('"');
        t.parseNumbers();
        t.eolIsSignificant(true);
        t.slashStarComments(true);
        t.slashSlashComments(true);
        t.lowerCaseMode(true);
        //@ check t.lineno() == n;
        String s = t.toString();
        //@ check s != null;
    }

    public static void wrong_construct_1() throws IOException {
        StreamTokenizer t = new StreamTokenizer(new StringReader("a 1"));
        //@ check t.lineno() != 1;
    }

    public static void wrong_construct_2() throws IOException {
        StreamTokenizer t = new StreamTokenizer(new StringReader("a 1"));
        //@ check t.sval != null;
    }

    public static void wrong_construct_3() throws IOException {
        StreamTokenizer t = new StreamTokenizer(new StringReader("a 1"));
        //@ check t.ttype != -4;
    }

    public static void wrong_next_1(StreamTokenizer t) throws IOException {
        int k = t.nextToken();
        //@ check k != t.ttype;
    }

    public static void wrong_next_2(StreamTokenizer t) throws IOException {
        int k = t.nextToken();
        if (k == StreamTokenizer.TT_WORD) {
            //@ check t.sval == null;
        }
    }

    public static void wrong_pushBack_1(StreamTokenizer t) throws IOException {
        int k = t.nextToken();
        //@ assume k == StreamTokenizer.TT_WORD;
        t.pushBack();
        int m = t.nextToken();
        //@ check m != k;
    }

    public static void wrong_pushBack_2(StreamTokenizer t) throws IOException {
        int k = t.nextToken();
        //@ assume k == StreamTokenizer.TT_WORD;
        /*@ nullable */ String s = t.sval;
        t.pushBack();
        int m = t.nextToken();
        //@ check t.sval != s;
    }

    public static void wrong_syntax_1(StreamTokenizer t) throws IOException {
        int n = t.lineno();
        t.resetSyntax();
        t.wordChars('a', 'z');
        t.whitespaceChars(0, ' ');
        t.ordinaryChars('0', '9');
        t.ordinaryChar('/');
        t.commentChar('#');
        t.quoteChar('"');
        t.parseNumbers();
        t.eolIsSignificant(true);
        t.slashStarComments(true);
        t.slashSlashComments(true);
        t.lowerCaseMode(true);
        //@ check t.lineno() != n;
    }

    public static void wrong_syntax_2(StreamTokenizer t) throws IOException {
        int n = t.lineno();
        t.resetSyntax();
        t.wordChars('a', 'z');
        t.whitespaceChars(0, ' ');
        t.ordinaryChars('0', '9');
        t.ordinaryChar('/');
        t.commentChar('#');
        t.quoteChar('"');
        t.parseNumbers();
        t.eolIsSignificant(true);
        t.slashStarComments(true);
        t.slashSlashComments(true);
        t.lowerCaseMode(true);
        String s = t.toString();
        //@ check s == null;
    }

    public static void ofStream() throws IOException {
        StreamTokenizer t = new StreamTokenizer(new ByteArrayInputStream(new byte[]{ 'a' }));
        int n = t.lineno();
        //@ check n == 1 & t.ttype == -4 & t.sval == null;
    }

    public static void wrong_ofStream() throws IOException {
        StreamTokenizer t = new StreamTokenizer(new ByteArrayInputStream(new byte[]{ 'a' }));
        int n = t.nextToken();
        //@ check n == -1;
    }
}
