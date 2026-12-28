import java.io.ByteArrayInputStream;
import java.io.IOException;
public class TestByteArrayInputStream {
    
    public static void main(String... args) {
        try {
            try { t1(); } catch (NullPointerException e) { System.out.println(e); }
            t2();
            wrong_t2();
            t2b();
            wrong_t2b_1();
            wrong_t2b_2();
            t3();
            wrong_t3_1();
            wrong_t3_2();
            t3a();
            wrong_t3a_1();
            wrong_t3a_2();
            wrong_t3a_3();
            wrong_t3a_4();
            t3b();
            wrong_t3b_1();
            wrong_t3b_2();
            wrong_t3b_3();
            wrong_t3b_4();
            t3c();
            wrong_t3c();
            t5();
            wrong_t5_1();
            wrong_t5_2();
            wrong_t5_3();
            t6();
            wrong_t6_1();
            wrong_t6_2();
            wrong_t6_3();
            t7();
            wrong_t7_1();
            wrong_t7_2();
            t8();
            wrong_t8_1();
            wrong_t8_2();
            wrong_t8_3();
            wrong_t8_4();
            wrong_t8_5();
            t9();
            wrong_t9_1();
            wrong_t9_2();
            wrong_t9_3();
            wrong_t9_4();
            wrong_t9_5();
            wrong_t9_6();
            t10();
            wrong_t10_1();
            wrong_t10_2();
            closed();
            closedArrays();
            wrong_closedRead();
            wrong_closedRange();
            wrong_closedReadAll();
            wrong_closedAvailable();
            closed_readRangeValue();
            wrong_closed_readRangeValue();
            closed_readEmptyRange();
            wrong_closed_readEmptyRange();
            closed_readNRange();
            wrong_closed_readNRange();
            closed_readAllValue();
            wrong_closed_readAllValue();
            closed_readNNegative();
            wrong_closed_readNNegative();
            closed_readNBadRange();
            wrong_closed_readNBadRange();
            closed_transferTo();
            wrong_closed_transferTo_throws();
            wrong_closed_transferTo_works();
            closed_readArray();
            wrong_closed_readArray_throws();
            wrong_closed_readArray_works();
            closed_readN();
            wrong_closed_readN_throws();
            wrong_closed_readN_works();
            closed_skipN();
            wrong_closed_skipN_throws();
            wrong_closed_skipN_works();
            closed_skipValue();
            wrong_closed_skipValue();
            closed_skip0();
            wrong_closed_skip0();
            closed_mark();
            wrong_closed_mark();
            closed_reset();
            wrong_closed_reset();
            closed_close();
            wrong_closed_close();
            closed_markSupported();
            wrong_closed_markSupported();
        } catch (Exception e) {
            System.out.println("Unexpected Exception: " + e);
        }
    }
    
    /*@ signals_only NullPointerException; */ /*@ pure */ public static void t1() {
        // Null input
        var st = new ByteArrayInputStream(null);
        st.read();
    }
    
    /*@ pure */ public static void t2() {
        // Empty input
        var st = new ByteArrayInputStream(new byte[0]);
        var k = st.read();
        //@ check k == -1;
    }
    
    /*@ signals_only IOException; */ /*@ pure */ public static void t2b() throws IOException {
        // Read into empty array
        var st = new ByteArrayInputStream(new byte[] {(byte)'a', (byte)'b'});
        var j = st.read();
        var k = st.read(new byte[0]);
        //@ check k == 0;
        j = st.read();
        j = st.read();
        //@ check j == -1;
    }
    
    /*@ pure */ public static void t3() {
        // Conventional successive read
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        //@ check k == 'a'; 
        var n = st.read();
        //@ check n == 'b'; 
    }
    
    /*@ signals_only IOException; */ /*@ pure */ public static void t3a() throws IOException {
        // Read into overly long array
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        //@ check k == 'a'; 
        var r = new byte[5];
        k = st.read(r);
        //@ check k <= 3; 
        //@ check k > 0 ==> r[0] == 'b';
        //@ check k > 2 ==> r[2] == 'd';
    }
    
    /*@ signals_only IOException; */ /*@ pure */ public static void t3b() throws IOException {
        // Read into short array
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        //@ check k == 'a'; 
        var r = new byte[2];
        k = st.read(r);
        //@ check k <= 2; 
        //@ check k > 0 ==> r[0] == 'b';
        //@ check k > 1 ==> r[1] == 'c';
    }
    
    /*@ signals_only IOException; */ /*@ pure */ public static void t3c() throws IOException {
        // Read into empty array at EOF
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        st.skip(4);
        int k = st.read(new byte[0]);
        //@ check k <= 0;
        //+RAC@ check k == -1;
    }
    
    /*@ pure */ public static void t5() {
        // Read with skip(n)
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        //@ check k == 'a'; 
        var j = st.skip(2);
        //@ check j == 2;
        k = st.read();
        //@ check k == 'd'; 
    }
    
    /*@ pure */ public static void t6() {
        // Read with skip(n) and large n
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        //@ check k == 'a'; 
        var j = st.skip(5);
        //@ check j == 3;
        k = st.read();
        //@ check k == -1; 
    }
    
    /*@ pure */ public static void t7() {
        // Constructor with offset
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba, 1, 1);
        var k = st.read();
        //@ check k == 'b'; 
        var j = st.read();
        //@ check j == -1;
    }
    
    /*@ pure */ public static void t8() {
        // Constructor with offset
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        //@ check st.markSupported();
        var k = st.read();  // read 'a'
        //@ check k == 'a'; 
        st.mark(10);
        k = st.read();   // read 'b'
        //@ check k == 'b';
        st.mark(10);
        k = st.read();   // read 'c'
        //@ check k == 'c';
        st.reset();
        //@ reachable
        k = st.read();   // read 'c' again
        //@ check k == 'c';
    }
    
    /*@ pure */ public static void t9() {
        // Constructor with offset
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.readAllBytes();
        //@ check k.length == 4;
        //@ check k[0] == 'a';
        //@ check k[3] == 'd';
        st = new ByteArrayInputStream(ba, 1, 2);
        k = st.readAllBytes();
        //@ check k.length == 2;
        //@ check k[0] == 'b';
        //@ check k[1] == 'c';
    }
    
    /*@ signals_only IOException; */ /*@ pure */ public static void t10() throws IOException {
        // Constructor with offset
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba, 1, 1);
        var k = st.readNBytes(10);
        //@ check k.length == 1;
        //@ check k[0] == 'b';
    }
    
    // FIXME
    // Needs test for close
    // Needs test for transferTo

    /*@ pure */ public static void wrong_t2() {
        // Empty input
        var st = new ByteArrayInputStream(new byte[0]);
        var k = st.read();
        //@ check k != -1;
    }

    /*@ signals_only IOException; */ /*@ pure */ public static void wrong_t2b_1() throws IOException {
        var st = new ByteArrayInputStream(new byte[] {(byte)'a', (byte)'b'});
        var j = st.read();
        var k = st.read(new byte[0]);
        //@ check k != 0;
    }

    /*@ signals_only IOException; */ /*@ pure */ public static void wrong_t2b_2() throws IOException {
        var st = new ByteArrayInputStream(new byte[] {(byte)'a', (byte)'b'});
        var j = st.read();
        var k = st.read(new byte[0]);
        j = st.read();
        j = st.read();
        //@ check j != -1;
    }

    /*@ pure */ public static void wrong_t3_1() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        //@ check !(k == 'a');
    }

    /*@ pure */ public static void wrong_t3_2() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        var n = st.read();
        //@ check !(n == 'b');
    }

    /*@ signals_only IOException; */ /*@ pure */ public static void wrong_t3a_1() throws IOException {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        //@ check !(k == 'a');
    }

    /*@ signals_only IOException; */ /*@ pure */ public static void wrong_t3a_2() throws IOException {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        var r = new byte[5];
        k = st.read(r);
        //@ check !(k <= 3);
    }

    /*@ signals_only IOException; */ /*@ pure */ public static void wrong_t3a_3() throws IOException {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        var r = new byte[5];
        k = st.read(r);
        //@ check !(k > 0 ==> r[0] == 'b');
    }

    /*@ signals_only IOException; */ /*@ pure */ public static void wrong_t3a_4() throws IOException {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        var r = new byte[5];
        k = st.read(r);
        //@ check !(k > 2 ==> r[2] == 'd');
    }

    /*@ signals_only IOException; */ /*@ pure */ public static void wrong_t3b_1() throws IOException {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        //@ check !(k == 'a');
    }

    /*@ signals_only IOException; */ /*@ pure */ public static void wrong_t3b_2() throws IOException {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        var r = new byte[2];
        k = st.read(r);
        //@ check !(k <= 2);
    }

    /*@ signals_only IOException; */ /*@ pure */ public static void wrong_t3b_3() throws IOException {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        var r = new byte[2];
        k = st.read(r);
        //@ check !(k > 0 ==> r[0] == 'b');
    }

    /*@ signals_only IOException; */ /*@ pure */ public static void wrong_t3b_4() throws IOException {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        var r = new byte[2];
        k = st.read(r);
        //@ check !(k > 1 ==> r[1] == 'c');
    }

    /*@ signals_only IOException; */ /*@ pure */ public static void wrong_t3c() throws IOException {
        // Read into empty array at EOF
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        st.skip(4);
        int k = st.read(new byte[0]);
        //@ check !(k <= 0);
        //+RAC@ check k == -1;
    }

    /*@ pure */ public static void wrong_t5_1() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        //@ check !(k == 'a');
    }

    /*@ pure */ public static void wrong_t5_2() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        var j = st.skip(2);
        //@ check j != 2;
    }

    /*@ pure */ public static void wrong_t5_3() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        var j = st.skip(2);
        k = st.read();
        //@ check !(k == 'd');
    }

    /*@ pure */ public static void wrong_t6_1() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        //@ check !(k == 'a');
    }

    /*@ pure */ public static void wrong_t6_2() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        var j = st.skip(5);
        //@ check j != 3;
    }

    /*@ pure */ public static void wrong_t6_3() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();
        var j = st.skip(5);
        k = st.read();
        //@ check k != -1;
    }

    /*@ pure */ public static void wrong_t7_1() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba, 1, 1);
        var k = st.read();
        //@ check !(k == 'b');
    }

    /*@ pure */ public static void wrong_t7_2() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba, 1, 1);
        var k = st.read();
        var j = st.read();
        //@ check j != -1;
    }

    /*@ pure */ public static void wrong_t8_1() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        //@ check !st.markSupported();
    }

    /*@ pure */ public static void wrong_t8_2() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();  // read 'a'
        //@ check !(k == 'a');
    }

    /*@ pure */ public static void wrong_t8_3() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();  // read 'a'
        st.mark(10);
        k = st.read();   // read 'b'
        //@ check !(k == 'b');
    }

    /*@ pure */ public static void wrong_t8_4() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();  // read 'a'
        st.mark(10);
        k = st.read();   // read 'b'
        st.mark(10);
        k = st.read();   // read 'c'
        //@ check !(k == 'c');
    }

    /*@ pure */ public static void wrong_t8_5() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.read();  // read 'a'
        st.mark(10);
        k = st.read();   // read 'b'
        st.mark(10);
        k = st.read();   // read 'c'
        st.reset();
        //@ reachable
        k = st.read();   // read 'c' again
        //@ check !(k == 'c');
    }

    /*@ pure */ public static void wrong_t9_1() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.readAllBytes();
        //@ check k.length != 4;
    }

    /*@ pure */ public static void wrong_t9_2() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.readAllBytes();
        //@ check !(k[0] == 'a');
    }

    /*@ pure */ public static void wrong_t9_3() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.readAllBytes();
        //@ check !(k[3] == 'd');
    }

    /*@ pure */ public static void wrong_t9_4() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.readAllBytes();
        st = new ByteArrayInputStream(ba, 1, 2);
        k = st.readAllBytes();
        //@ check k.length != 2;
    }

    /*@ pure */ public static void wrong_t9_5() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.readAllBytes();
        st = new ByteArrayInputStream(ba, 1, 2);
        k = st.readAllBytes();
        //@ check !(k[0] == 'b');
    }

    /*@ pure */ public static void wrong_t9_6() {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba);
        var k = st.readAllBytes();
        st = new ByteArrayInputStream(ba, 1, 2);
        k = st.readAllBytes();
        //@ check !(k[1] == 'c');
    }

    /*@ signals_only IOException; */ /*@ pure */ public static void wrong_t10_1() throws IOException {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba, 1, 1);
        var k = st.readNBytes(10);
        //@ check k.length != 1;
    }

    /*@ signals_only IOException; */ /*@ pure */ public static void wrong_t10_2() throws IOException {
        var ba = new byte[] {(byte)'a', (byte)'b', (byte)'c', (byte)'d' };
        var st = new ByteArrayInputStream(ba, 1, 1);
        var k = st.readNBytes(10);
        //@ check !(k[0] == 'b');
    }

    public static void closed() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ -1, 2, 3, 4 });
        s.close();
        //-RAC@ check !s.isOpen;
        int b = s.read();
        //@ check b == 255;
        long j = s.skip(1);
        //@ check j == 1;
        int n = s.available();
        //@ check n == 2;
        s.reset();
        n = s.available();
        //@ check n == 4;
    }

    public static void closedArrays() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ -1, 2, 3, 4 });
        s.close();
        int k = s.read(new byte[3], 0, 3);
        //@ check k == 3;
        byte[] r = s.readAllBytes();
        //@ check r.length == 1;
    }

    public static void wrong_closedRead() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ -1, 2, 3, 4 });
        s.close();
        int b = s.read();
        //@ check b == -1;
    }

    public static void wrong_closedRange() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ -1, 2, 3, 4 });
        s.close();
        int k = s.read(new byte[3], 0, 3);
        //@ check k == -1;
    }

    public static void wrong_closedReadAll() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ -1, 2, 3, 4 });
        s.close();
        byte[] r = s.readAllBytes();
        //@ check r.length == 0;
    }

    public static void wrong_closedAvailable() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ -1, 2, 3, 4 });
        s.close();
        int n = s.available();
        //@ check n == 0;
    }

    public static void closed_readRangeValue() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.read(new byte[2], 0, 2);
        //@ check r == 2;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readRangeValue() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.read(new byte[2], 0, 2);
        //@ check !(r == 2);
    }

    public static void closed_readEmptyRange() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.read(new byte[2], 0, 0);
        //@ check r == 0;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readEmptyRange() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.read(new byte[2], 0, 0);
        //@ check !(r == 0);
    }

    public static void closed_readNRange() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.readNBytes(new byte[2], 0, 2);
        //@ check r == 2;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNRange() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.readNBytes(new byte[2], 0, 2);
        //@ check !(r == 2);
    }

    public static void closed_readAllValue() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.readAllBytes();
        //@ check r.length == 3;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readAllValue() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.readAllBytes();
        //@ check !(r.length == 3);
    }

    public static void closed_readNNegative() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.readNBytes(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNNegative() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.readNBytes(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readNBadRange() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNBadRange() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_transferTo() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.transferTo(new java.io.ByteArrayOutputStream()); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_transferTo_throws() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.transferTo(new java.io.ByteArrayOutputStream()); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_transferTo_works() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.transferTo(new java.io.ByteArrayOutputStream()); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readArray() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readArray_throws() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readArray_works() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readN() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.readNBytes(2); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readN_throws() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.readNBytes(2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readN_works() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.readNBytes(2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skipN() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(1); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skipN_throws() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(1); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_skipN_works() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(1); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skipValue() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.skip(2);
        //@ check r == 2;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skipValue() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.skip(2);
        //@ check !(r == 2);
    }

    public static void closed_skip0() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.skip(0);
        //@ check r == 0;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skip0() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.skip(0);
        //@ check !(r == 0);
    }

    public static void closed_mark() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_mark() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_reset() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_reset() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_close() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_markSupported() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.markSupported();
        //@ check r;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_markSupported() throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        s.close();
        var r = s.markSupported();
        //@ check !(r);
    }
}
