/** JML modifiers after 'sealed' and 'non-sealed' */
public abstract sealed /*@ pure */ class Test permits Test.T, Test.U, Test.V {
    static final class T extends Test { }
    static non-sealed /*@ pure nullable_by_default */ class U extends Test {
        static Object none() { return null; }
    }
    static abstract sealed /*@ pure */ /*@ nullable_by_default */ class V extends Test permits W {
        static Object none() { return null; }
    }
    static final class W extends V { }
    sealed /*@ nullable_by_default */ interface I permits J { }
    non-sealed /*@ nullable_by_default */ interface J extends I { }

    static Object none() { return null; } // ERROR

    // 'sealed' is only a contextual keyword
    static int name(int sealed) {
        sealed = sealed / 2;
        return sealed;
    }
}
