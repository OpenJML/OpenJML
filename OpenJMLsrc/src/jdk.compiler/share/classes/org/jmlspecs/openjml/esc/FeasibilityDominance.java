package org.jmlspecs.openjml.esc;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Comparator;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;

import org.jmlspecs.openjml.JmlTree.JmlStatementExpr;

import com.sun.tools.javac.tree.JCTree.JCStatement;

/** Locates a method's feasibility checks in its basic-block program, so that a check is made after the checks
 *  that dominate it, and a check that every path reaches only through an infeasible check need not be made
 *  (#1271). The program is acyclic. */
final class FeasibilityDominance {

    /** An occurrence of a check: its block's reverse-postorder index and its statement index in the block */
    private record Site(int block, int stat) {
    }

    private static final Comparator<Site> SITE_ORDER = Comparator.comparingInt(Site::block).thenComparingInt(Site::stat);

    /** The predecessors of each block, by reverse-postorder index (only blocks reachable from the start) */
    private final int[][] preds;

    /** Immediate dominator of each block, by reverse-postorder index; the start block is its own */
    private final int[] idom;

    /** The occurrences of each check, by check number */
    private final Map<Integer, List<Site>> sites = new HashMap<>();

    FeasibilityDominance(BasicProgram program) {
        List<BasicProgram.BasicBlock> post = postorder(program.startBlock());
        int n = post.size();
        Map<BasicProgram.BasicBlock, Integer> rpo = new IdentityHashMap<>();
        for (int i = 0; i < n; i++) {
            rpo.put(post.get(n - 1 - i), i);
        }
        preds = new int[n][];
        for (int b = 0; b < n; b++) {
            preds[b] = post.get(n - 1 - b).preceders().stream().map(rpo::get)
                    .filter(java.util.Objects::nonNull).mapToInt(Integer::intValue).toArray();
        }

        // Cooper, Harvey and Kennedy's dominator algorithm: one pass in reverse postorder, as the graph is acyclic
        idom = new int[n];
        Arrays.fill(idom, -1);
        if (n > 0) idom[0] = 0;
        for (int b = 1; b < n; b++) {
            int d = -1;
            for (int p : preds[b]) {
                d = d < 0 ? p : intersect(d, p);
            }
            idom[b] = d;
        }

        for (BasicProgram.BasicBlock block : post) {
            int b = rpo.get(block);
            int k = 0;
            for (JCStatement st : block.statements()) {
                if (st instanceof JmlStatementExpr s && s.label == Label.FEASIBILITY_CHECK) {
                    sites.computeIfAbsent(s.associatedPos, x -> new ArrayList<>()).add(new Site(b, k));
                }
                k++;
            }
        }
    }

    /** The blocks reachable from start, in postorder */
    private static List<BasicProgram.BasicBlock> postorder(BasicProgram.BasicBlock start) {
        record Frame(BasicProgram.BasicBlock block, int next) {
        }
        List<BasicProgram.BasicBlock> out = new ArrayList<>();
        Map<BasicProgram.BasicBlock, Boolean> visited = new IdentityHashMap<>();
        ArrayDeque<Frame> stack = new ArrayDeque<>(); // iterative, since a method's program can be deep
        visited.put(start, true);
        stack.push(new Frame(start, 0));
        while (!stack.isEmpty()) {
            Frame f = stack.pop();
            List<BasicProgram.BasicBlock> fs = f.block().followers();
            if (f.next() < fs.size()) {
                stack.push(new Frame(f.block(), f.next() + 1));
                BasicProgram.BasicBlock c = fs.get(f.next());
                if (visited.put(c, true) == null) stack.push(new Frame(c, 0));
            } else {
                out.add(f.block());
            }
        }
        return out;
    }

    private int intersect(int a, int b) {
        while (a != b) {
            while (a > b) a = idom[a];
            while (b > a) b = idom[b];
        }
        return a;
    }

    /** Whether every path to b passes through a first */
    private boolean precedes(Site a, Site b) {
        if (a.block() == b.block()) return a.stat() < b.stat();
        int x = b.block();
        while (x > a.block()) x = idom[x];
        return x == a.block();
    }

    private Site first(int check) {
        List<Site> ss = sites.get(check);
        return ss == null ? null : ss.stream().min(SITE_ORDER).get();
    }

    /** The checks in their given order, except that a check is moved ahead of the checks it dominates */
    List<JmlStatementExpr> order(Collection<JmlStatementExpr> checks) {
        List<JmlStatementExpr> in = new ArrayList<>(checks);
        List<JmlStatementExpr> out = new ArrayList<>(in.size());
        Map<JmlStatementExpr, Boolean> placed = new IdentityHashMap<>();
        for (JmlStatementExpr c : in) {
            place(c, in, out, placed);
        }
        return out;
    }

    private void place(JmlStatementExpr c, List<JmlStatementExpr> in, List<JmlStatementExpr> out,
            Map<JmlStatementExpr, Boolean> placed) {
        if (placed.put(c, true) != null) return;
        Site sc = first(c.associatedPos);
        if (sc != null) {
            for (JmlStatementExpr d : in) {
                if (placed.containsKey(d)) continue;
                Site sd = first(d.associatedPos);
                if (sd != null && precedes(sd, sc)) place(d, in, out, placed);
            }
        }
        out.add(c);
    }

    /** The checks found infeasible so far */
    private final List<Integer> infeasible = new ArrayList<>();

    /** For each block, whether every path to its start passes an infeasible check; null when not yet computed */
    private boolean[] deadAtEntry;

    /** Records that a check is infeasible */
    void addInfeasible(int check) {
        infeasible.add(check);
        deadAtEntry = null;
    }

    /** Whether every path to every occurrence of the check passes a check found infeasible */
    boolean isDead(int check) {
        List<Site> ss = sites.get(check);
        if (ss == null || infeasible.isEmpty()) return false;
        if (deadAtEntry == null) computeDead();
        for (Site s : ss) {
            if (!deadAtEntry[s.block()] && !infeasibleBefore(s.block(), s.stat())) return false;
        }
        return true;
    }

    private boolean infeasibleBefore(int block, int stat) {
        for (int k : infeasible) {
            for (Site q : sites.getOrDefault(k, List.of())) {
                if (q.block() == block && q.stat() < stat) return true;
            }
        }
        return false;
    }

    private void computeDead() {
        int n = preds.length;
        deadAtEntry = new boolean[n];
        for (int b = 1; b < n; b++) { // predecessors come first in reverse postorder
            boolean dead = preds[b].length > 0;
            for (int p : preds[b]) {
                if (!deadAtEntry[p] && !infeasibleBefore(p, Integer.MAX_VALUE)) {
                    dead = false;
                    break;
                }
            }
            deadAtEntry[b] = dead;
        }
    }
}
