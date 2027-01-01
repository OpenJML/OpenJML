public class UseMembers {
    public void t(Members b) {
        int k = Members.body();
        //@ assert k > 0;
        //@ assert Members.same(2) == 2;
        //@ assert Members.K == 7;
        int j = b.get();
        //@ assert j == b.f;
        //@ ghost int g = b.gh + b.mf;
    }
}
