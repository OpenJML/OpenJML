// #723: identical but for the class name; both must verify (only getf changed, @Pure -> spec_pure)
import org.jmlspecs.annotation.CodeBigintMath;
import org.jmlspecs.annotation.NonNull;
import org.jmlspecs.annotation.Nullable;
import org.jmlspecs.annotation.NullableByDefault;
import org.jmlspecs.annotation.Pure;
import org.jmlspecs.annotation.SpecBigintMath;

@SpecBigintMath @CodeBigintMath @NullableByDefault
public class AssignmentBug {
    static class Node {

      public @NonNull Object owner_;
      public @NonNull Object payload_;
      public Node next_;

      /*@ normal_behavior 
        ensures owner_ == owner;
        ensures payload_ == payload;
        ensures next_ == next;
      */ 
      @Pure
      public Node(@NonNull Object owner, @NonNull Object payload, Node next) {
        owner_ = owner;
        payload_ = payload;
        next_ = next;
      }

      /*@ public normal_behavior 
        requires 0<=n;  

        assignable \nothing;
        // this is the base set.
        ensures (\forall int j,k; 0<=j<k && getf(j) == null; getf(k) == null); //1 stable
        ensures \result==(n==0?this: (getf(n-1) == null? null:getf(n-1).next_)); //2 rev_ind
        // ensures (\forall int i; 1<=i;getf(i)==(next_==null?null:next_.getf(i-1))); //3 ind
      
        // this is the right version of the sum axiom, do not refer to size.
        ensures (\forall int i,j; getf(i)!=null; getf(i).getf(j)==getf(i+j)); //4_0 //sum
        // ensures (\forall int i,j; 0<=i<j;getf(j)==(j==0?this:getf(i)==null?null:getf(i).getf(j-i))); //4_1//sum
        // Key additional ensures:
        // ensures (\forall int z,i,j; z==size()&&0<=j<z&&0<=i<=z-j; getf(j).getf(i)==getf(i+j)); //4_2 sum
        measured_by(n);
      */
      /*@ spec_pure */
      public Node getf(final int n) {
        int i = 0;
        Node o = this;
        /*@
          ghost Node prev=null;
          loop_invariant 0<=i; 
          loop_invariant i<=n; 
          loop_invariant o==getf(i);
          loop_invariant 0<i ==> prev==getf(i-1);
          loop_invariant 0<i ==> prev!=null;
          loop_invariant 0<i ==> o==getf(i-1).next_;
          loop_invariant (\forall int j;0<=j<i; getf(j)!=null); 
          loop_invariant o==null ==> i>0;
          decreases n-i;
        */
        while (i < n && o != null) {
          //@ set prev = o;
          o = o.next_;
          i++;
        }
        return o;
      }
     
      /*@ public normal_behavior
          ensures getf(0) == this;
          ensures getf(1) == next_;
      */
      @Pure
      public void lemma_getf_basics() {}

      /*@ public normal_behavior 
         ensures 0<\result;
         ensures getf(\result-1)!=null;  
         ensures getf(\result)==null;  
      */
      @Pure
      public int size() {
        // TODO: There is no guarantee of termination. This needs an extra assumption.
        int i=1;
        /*@ 
          loop_invariant 1<=i; 
          loop_invariant (\forall int ii; (1<=ii && ii<i); getf(ii) != null);
         */
        while (getf(i) != null)
            i++;
        // this is truly bizarre. With just 1,2 and this assert, proof takes 7s, without it, does not terminate for at least 30s.
        //@ assert getf(i)==null;
        return i;
      } 

      /*@ public normal_behavior 
         ensures \result == size();   
      */
      @Pure
      public int alt_size() {
        int i=1;
        @Nullable Node next = next_;
        /*@
            ghost Node prev=this;
            loop_invariant 1<=i; 
            loop_invariant next == getf(i);
            loop_invariant 0<i ==> prev==getf(i-1);
            loop_invariant 0<i ==> prev!=null;
            // loop_invariant size() == i + (next==null?0:next.size());
        */
        while (next != null) {
          i++;
          //@ set prev = next;
          next = next.next_;
        }
        //@ assert getf(i-1)!=null;
        //@ assert getf(i)==null;
        return i;
      } 

      /*@ public normal_behavior
         ensures (\forall int i; 0<i&&getf(i-1)!=null&&getf(i)==null; size()==i);
      */
      @Pure
      public void lemma_size_iff0() {
      }

      /*@ public normal_behavior
        requires 0<=j<size();
        ensures (\forall int i; 0<i&&getf(j).getf(i-1)!=null&&getf(j).getf(i)==null; getf(j).size()==i);
      */
      @Pure
      public void lemma_size_iff(int j) {
        getf(j).lemma_size_iff0();
      }
     
      /*@ public normal_behavior
        requires 0<=j<size();
        ensures getf(j).getf(size()-j-1)!=null && getf(j).getf(size()-j)==null;
       */
      @Pure
      public void lemma_suffix_size(int j) {
        lemma_getf_basics();
        getf(j).lemma_getf_basics();
        // @ assert getf(j).getf(size()-j-1)==getf(size()-1);
        // @ assert getf(j).getf(size()-j)==getf(size());
        lemma_getf_basics();
      }
    
      /*@ public normal_behavior
        requires 0<=j<size();
        ensures getf(j).size()==size()-j;
      */
      @Pure
      public void lemma_getf_size(int j) {
        lemma_getf_basics();
        lemma_suffix_size(j);
        lemma_size_iff(j);
      }

      /*@ public normal_behavior
         ensures size()==(1+(next_==null? 0: next_.size()));
      */
      @Pure
      public void lemma_size_ind() {
        lemma_getf_basics();
        lemma_getf_size(0);
      }

      /*@ public normal_behavior
        //assignable this.next_;
        //requires z==(t==null?0:t.size());
        //ensures next_ ==t;
        //ensures size()==1+z;
      */
      public void set_tail(Node t, int z) {
        next_ = t;
        lemma_size_ind();
      }
  }
}
