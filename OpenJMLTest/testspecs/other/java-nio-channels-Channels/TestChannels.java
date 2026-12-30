import java.nio.channels.*;
import java.io.*;

public class TestChannels {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        convert();
        wrong_convert_1();
        wrong_convert_2();
        wrong_convert_3();
        wrong_convert_4();
        wrong_convert_5();
        System.out.println("DONE");
    }

    public static void convert() throws java.io.IOException {
        ReadableByteChannel c = Channels.newChannel(new ByteArrayInputStream(new byte[4]));
        //@ check c.isOpen();
        InputStream i = Channels.newInputStream(c);
        //-RAC@ check i.isOpen;
        WritableByteChannel w = Channels.newChannel(new ByteArrayOutputStream());
        //@ check w.isOpen();
        OutputStream o = Channels.newOutputStream(w);
        //-RAC@ check o.isOpen;
        Writer x = Channels.newWriter(w, java.nio.charset.StandardCharsets.UTF_8);
        //-RAC@ check x.isOpen;
    }

    public static void wrong_convert_1() throws java.io.IOException {
        ReadableByteChannel c = Channels.newChannel(new ByteArrayInputStream(new byte[4]));
        //@ check !c.isOpen();
    }

    public static void wrong_convert_2() throws java.io.IOException {
        ReadableByteChannel c = Channels.newChannel(new ByteArrayInputStream(new byte[4]));
        InputStream i = Channels.newInputStream(c);
        //-RAC@ check !i.isOpen;
    }

    public static void wrong_convert_3() throws java.io.IOException {
        ReadableByteChannel c = Channels.newChannel(new ByteArrayInputStream(new byte[4]));
        InputStream i = Channels.newInputStream(c);
        WritableByteChannel w = Channels.newChannel(new ByteArrayOutputStream());
        //@ check !w.isOpen();
    }

    public static void wrong_convert_4() throws java.io.IOException {
        ReadableByteChannel c = Channels.newChannel(new ByteArrayInputStream(new byte[4]));
        InputStream i = Channels.newInputStream(c);
        WritableByteChannel w = Channels.newChannel(new ByteArrayOutputStream());
        OutputStream o = Channels.newOutputStream(w);
        //-RAC@ check !o.isOpen;
    }

    public static void wrong_convert_5() throws java.io.IOException {
        ReadableByteChannel c = Channels.newChannel(new ByteArrayInputStream(new byte[4]));
        InputStream i = Channels.newInputStream(c);
        WritableByteChannel w = Channels.newChannel(new ByteArrayOutputStream());
        OutputStream o = Channels.newOutputStream(w);
        Writer x = Channels.newWriter(w, java.nio.charset.StandardCharsets.UTF_8);
        //-RAC@ check !x.isOpen;
    }
}
