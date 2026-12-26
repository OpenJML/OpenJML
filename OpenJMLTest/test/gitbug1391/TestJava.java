// Bitwise operations with a constant operand have exact Int forms: none of these methods needs bit-vectors (#1391)
public class TestJava {
    //@ requires 0 <= x && x <= 1000;
    public void andMask(int x) {
        int y = x & 0xF0;
        //@ check 0 <= y && y <= 0xF0;
        //@ check y <= x;
        //@ check (y & 0x0F) == 0;
        //@ check y == 0; // ERROR
    }

    public void negativeMask(int x) {
        int y = x & -16;
        //@ check y <= x && x - y < 16;
        //@ check y % 16 == 0;
        //@ check y == x; // ERROR
    }

    public void orMask(int x) {
        int y = x | 0x10;
        //@ check (y & 0x10) == 0x10;
        //@ check y != 0;
        //@ check y == x; // ERROR
    }

    public void xorMask(int x) {
        int y = x ^ 0xFF;
        //@ check (y ^ 0xFF) == x;
        //@ check (x ^ -1) == ~x;
        //@ check y == x; // ERROR
    }

    public void longMask(long x) {
        long y = x & 0xFF00L;
        //@ check 0 <= y && y <= 0xFF00L;
        long z = x | 0x8000000000000000L;
        //@ check z < 0;
        //@ check y == 1; // ERROR
    }

    public void charMask(char c) {
        int y = c & 0xDF;
        //@ check 0 <= y && y <= 0xDF;
        //@ check y == 1; // ERROR
    }

    public void constants() {
        int a = 0x1234;
        //@ check (a & 0xF0) == 0x30;
        //@ check (a | 0x0F) == 0x123F;
        //@ check (a ^ 0xFFFF) == 0xEDCB;
        //@ check (0x7F & -1) == 0x7F;
        //@ check (a & 0xF0) == 0; // ERROR
    }

    static final int MASK = 0x0FF0;

    //@ requires 0 <= x && x <= 0xFFFF;
    public void compoundAndNamed(int x) {
        int y = x;
        y &= 0xF0F0;
        y |= 1;
        y ^= 0x8;
        y <<= 2;
        y >>= 1;
        //@ check (y & 1) == 0;
        //@ check (y & 0x10) == 0x10;
        int z = x & MASK;
        //@ check 0 <= z && z <= MASK;
        //@ check z == x; // ERROR
    }
}
