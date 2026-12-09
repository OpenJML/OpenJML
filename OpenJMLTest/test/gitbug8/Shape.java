// An interface may override the model method isEqualTo, though Java forbids a default method that overrides an
// Object method (#8)
public interface Shape {
    //@ public model instance int sides; in equalityState;

    //-RAC@ also public normal_behavior
    //-RAC@   reads this.equalityState, obj.equalityState;
    //-RAC@   ensures \result ==> obj instanceof Shape && sides == ((Shape)obj).sides;
    //-RAC@ public model pure boolean isEqualTo(nullable Object obj);
}
