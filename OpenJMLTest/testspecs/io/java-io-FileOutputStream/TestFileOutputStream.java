import java.io.*;

public class TestFileOutputStream {

    public static void append(File f, boolean append) throws IOException {
        FileOutputStream out = new FileOutputStream(f, append);
        //-RAC@ check out.isOpen & !out.wasClosed;
        //-RAC@ check out.append_flag == append;
        out.write(1);
        out.close();
        //-RAC@ check !out.isOpen & out.wasClosed;
    }

    public static boolean notFound(File f) {
        try {
            new FileOutputStream(f);
            return false;
        } catch (FileNotFoundException e) {
            return true;
        }
    }

    public static void wrong_open(String s) throws IOException {
        FileOutputStream out = new FileOutputStream(s);
        //-RAC@ check !out.isOpen;
        out.close();
    }

    public static void wrong_close(String s) throws IOException {
        FileOutputStream out = new FileOutputStream(s);
        out.close();
        //-RAC@ check !out.wasClosed;
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestFileOutputStream", null);
        f.deleteOnExit();
        append(f, false); append(f, true); wrong_open(f.getPath()); wrong_close(f.getPath());
        System.out.println("not found " + notFound(new File(f, "x"))); // f is not a directory
        System.out.println("length " + f.length());
        System.out.println("END");
    }
}
