import java.text.Format;

// In a method that is pure by inheritance (an equals override), the first call of a method whose
// specs are not yet loaded got the wrong type, here int, from the nested spec attribution (#1128)
public class U {
    private Format.Field attribute; //@ maps attribute.privateState \into privateState;

    public U(Format.Field attribute) {
        this.attribute = attribute;
    }

    public boolean equals(Object obj) {
        if (!(obj instanceof U other))
            return false;
        if (!attribute.equals(other.attribute)) return false;
        return true;
    }
}
