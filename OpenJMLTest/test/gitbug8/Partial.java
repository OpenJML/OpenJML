// An override whose isEqualTo is not fully defined restates the equals postcondition, so that it refers to this
// class's isEqualTo (#8)
public abstract class Partial {
    public int k; //-RAC@ in equalityState;
    public int w;

    //-RAC@ also public normal_behavior
    //-RAC@   reads this.equalityState, obj.equalityState;
    //-RAC@   ensures \result ==> obj instanceof Partial;
    //-RAC@ public model pure boolean isEqualTo(nullable Object obj);

    //-RAC@ also public normal_behavior
    //-RAC@   assignable privateState;
    //-RAC@   ensures \result == isEqualTo(o);
    @Override
    public abstract boolean equals(/*@ nullable */ Object o);

    //@ public normal_behavior
    //@   assignable w;
    public void setW(int v) { w = v; }
}
