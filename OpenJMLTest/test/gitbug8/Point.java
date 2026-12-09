// Object.equals is not pure (#8): an override may cache in privateState; specs use the model method isEqualTo
public class Point {
    private /*@ spec_public */ final int x; //-RAC@ in equalityState;
    private /*@ spec_public */ final int y; //-RAC@ in equalityState;
    private int cache; //@ in privateState;

    //@ ensures this.x == x && this.y == y;
    //@ pure
    public Point(int x, int y) { this.x = x; this.y = y; }

    //-RAC@ also public normal_behavior
    //-RAC@   reads this.equalityState, obj.equalityState;
    //-RAC@   ensures \result == (obj instanceof Point && x == ((Point)obj).x && y == ((Point)obj).y);
    //-RAC@ public model pure boolean isEqualTo(nullable Object obj);

    //-RAC@ also public normal_behavior
    //-RAC@   assignable privateState;
    //-RAC@   ensures \result == isEqualTo(obj);
    @Override
    public boolean equals(/*@ nullable */ Object obj) {
        cache = 1;
        if (this == obj) return true;
        if (!(obj instanceof Point p)) return false;
        return x == p.x && y == p.y;
    }
}
