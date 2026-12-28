// Conversion of strings to short (#1353)
@org.jmlspecs.annotation.NullableByDefault
public class TestShortParse {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        parseGood();
        wrong_parseGood();
        parseSign();
        wrong_parseSign();
        parseBad();
        wrong_parseBad();
        parseEmpty();
        wrong_parseEmpty();
        parseOnlySign();
        wrong_parseOnlySign();
        valueOfBad();
        wrong_valueOfBad();
        decodeSharp();
        wrong_decodeSharp();
        decodeOctalBad();
        wrong_decodeOctalBad();
        decodeLetterO();
        wrong_decodeLetterO();
        toStringParse();
        wrong_toStringParse();
        wrong_parseOutOfRange();
        System.out.println("DONE");
    }

    public static void parseGood() {
        boolean threw = false;
        try {
            Short.parseShort("12");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_parseGood() {
        boolean threw = false;
        try {
            Short.parseShort("12");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void parseSign() {
        boolean threw = false;
        try {
            Short.parseShort("+5");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_parseSign() {
        boolean threw = false;
        try {
            Short.parseShort("+5");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void parseBad() {
        boolean threw = false;
        try {
            Short.parseShort("abc");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void wrong_parseBad() {
        boolean threw = false;
        try {
            Short.parseShort("abc");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void parseEmpty() {
        boolean threw = false;
        try {
            Short.parseShort("");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void wrong_parseEmpty() {
        boolean threw = false;
        try {
            Short.parseShort("");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void parseOnlySign() {
        boolean threw = false;
        try {
            Short.parseShort("-");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void wrong_parseOnlySign() {
        boolean threw = false;
        try {
            Short.parseShort("-");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void valueOfBad() {
        boolean threw = false;
        try {
            Short.valueOf("x1");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void wrong_valueOfBad() {
        boolean threw = false;
        try {
            Short.valueOf("x1");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void decodeSharp() {
        boolean threw = false;
        try {
            Short.decode("#F");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_decodeSharp() {
        boolean threw = false;
        try {
            Short.decode("#F");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void decodeOctalBad() {
        boolean threw = false;
        try {
            Short.decode("08");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void wrong_decodeOctalBad() {
        boolean threw = false;
        try {
            Short.decode("08");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void decodeLetterO() {
        boolean threw = false;
        try {
            Short.decode("O7");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void wrong_decodeLetterO() {
        boolean threw = false;
        try {
            Short.decode("O7");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void toStringParse() {
        String s = Short.toString((short) -7);
        //@ check Short.parseShort(s) == -7;
    }

    public static void wrong_toStringParse() {
        String s = Short.toString((short) -7);
        //@ check Short.parseShort(s) != -7;
    }

    public static void wrong_parseOutOfRange() {
        boolean threw = false;
        try {
            Short.parseShort("32768");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ check !threw;
    }
}
