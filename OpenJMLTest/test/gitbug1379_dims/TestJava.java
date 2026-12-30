// #1379: initializers of 1-, 2- and 3-dimensional arrays, against declarations with each combination of nullable levels.
// ESC and RAC should report NullElement at the same places: each null, or row or plane with null elements, whose level the
// declaration does not make nullable. The levels: '/*@ nullable */ String[]' has nullable strings; the annotation in
// 'String[] /*@ nullable */ []' is about the rows; in 'String[] /*@ nullable */ [] /*@ nullable */ []' the first is about
// the planes, the second about the rows. An annotation just after String is about the array variable itself.
// Method names: dimensions, nullable levels (p, r, s: planes, rows, strings), kind of initializer.
// Each method is called with n == null, r == {"r"}, nr == {"r", null}.
import org.jmlspecs.annotation.*;

public class TestJava {

    // 1-dimensional, nullable: none
    static void d1_nonnull_full(@Nullable String n, String[] r, @Nullable String[] nr) { String[] a = {"a", "b"}; }
    static void d1_nonnull_empty(@Nullable String n, String[] r, @Nullable String[] nr) { String[] a = {}; }
    static void d1_nonnull_none(@Nullable String n, String[] r, @Nullable String[] nr) { String[] a = {null}; }
    static void d1_nonnull_mix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] a = {"a", n}; }

    // 1-dimensional, nullable: strings
    static void d1_s_full(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] a = {"a", "b"}; }
    static void d1_s_empty(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] a = {}; }
    static void d1_s_none(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] a = {null}; }
    static void d1_s_mix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] a = {"a", n}; }

    // 2-dimensional, nullable: none
    static void d2_nonnull_full(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] a = {{"a"}, {"b", "c"}}; }
    static void d2_nonnull_empty(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] a = {{}, {}}; }
    static void d2_nonnull_stringNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] a = {{n}}; }
    static void d2_nonnull_stringMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] a = {{"a"}, {"b", n}}; }
    static void d2_nonnull_rowNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] a = {null}; }
    static void d2_nonnull_rowMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] a = {{"a"}, null}; }
    static void d2_nonnull_bothMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] a = {{"a", n}, null}; }
    static void d2_nonnull_unfilled(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] a = {{"a"}, new String[2]}; }
    static void d2_nonnull_rowVar(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] a = {r, {"a"}}; }
    static void d2_nonnull_rowVarNull(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] a = {r, nr}; }

    // 2-dimensional, nullable: strings
    static void d2_s_full(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] a = {{"a"}, {"b", "c"}}; }
    static void d2_s_empty(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] a = {{}, {}}; }
    static void d2_s_stringNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] a = {{n}}; }
    static void d2_s_stringMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] a = {{"a"}, {"b", n}}; }
    static void d2_s_rowNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] a = {null}; }
    static void d2_s_rowMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] a = {{"a"}, null}; }
    static void d2_s_bothMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] a = {{"a", n}, null}; }
    static void d2_s_unfilled(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] a = {{"a"}, new String[2]}; }
    static void d2_s_rowVar(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] a = {r, {"a"}}; }
    static void d2_s_rowVarNull(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] a = {r, nr}; }

    // 2-dimensional, nullable: rows
    static void d2_r_full(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] a = {{"a"}, {"b", "c"}}; }
    static void d2_r_empty(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] a = {{}, {}}; }
    static void d2_r_stringNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] a = {{n}}; }
    static void d2_r_stringMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] a = {{"a"}, {"b", n}}; }
    static void d2_r_rowNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] a = {null}; }
    static void d2_r_rowMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] a = {{"a"}, null}; }
    static void d2_r_bothMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] a = {{"a", n}, null}; }
    static void d2_r_unfilled(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] a = {{"a"}, new String[2]}; }
    static void d2_r_rowVar(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] a = {r, {"a"}}; }
    static void d2_r_rowVarNull(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] a = {r, nr}; }

    // 2-dimensional, nullable: rows, strings
    static void d2_rs_full(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] a = {{"a"}, {"b", "c"}}; }
    static void d2_rs_empty(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] a = {{}, {}}; }
    static void d2_rs_stringNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] a = {{n}}; }
    static void d2_rs_stringMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] a = {{"a"}, {"b", n}}; }
    static void d2_rs_rowNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] a = {null}; }
    static void d2_rs_rowMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] a = {{"a"}, null}; }
    static void d2_rs_bothMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] a = {{"a", n}, null}; }
    static void d2_rs_unfilled(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] a = {{"a"}, new String[2]}; }
    static void d2_rs_rowVar(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] a = {r, {"a"}}; }
    static void d2_rs_rowVarNull(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] a = {r, nr}; }

    // 3-dimensional, nullable: none
    static void d3_nonnull_full(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] [] a = {{{"a"}, {"b", "c"}}, {{"d"}}}; }
    static void d3_nonnull_empty(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] [] a = {{{}}, {}}; }
    static void d3_nonnull_stringNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] [] a = {{{n}}}; }
    static void d3_nonnull_stringMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] [] a = {{{"a"}, {"b", n}}, {{"c"}}}; }
    static void d3_nonnull_rowNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] [] a = {{null}}; }
    static void d3_nonnull_rowMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] [] a = {{{"a"}, null}, {{"b"}}}; }
    static void d3_nonnull_planeNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] [] a = {null}; }
    static void d3_nonnull_planeMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] [] a = {{{"a"}}, null}; }
    static void d3_nonnull_allMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] [] a = {{{"a", n}, null}, null}; }
    static void d3_nonnull_unfilledRow(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] [] a = {{{"a"}, new String[2]}}; }
    static void d3_nonnull_unfilledPlane(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] [] a = {{{"a"}}, new String[2][2]}; }
    static void d3_nonnull_missingRows(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] [] a = {{{"a"}}, new String[2][]}; }
    static void d3_nonnull_rowVarNull(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] [] a = {{r}, {nr}}; }

    // 3-dimensional, nullable: strings
    static void d3_s_full(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] [] a = {{{"a"}, {"b", "c"}}, {{"d"}}}; }
    static void d3_s_empty(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] [] a = {{{}}, {}}; }
    static void d3_s_stringNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] [] a = {{{n}}}; }
    static void d3_s_stringMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] [] a = {{{"a"}, {"b", n}}, {{"c"}}}; }
    static void d3_s_rowNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] [] a = {{null}}; }
    static void d3_s_rowMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] [] a = {{{"a"}, null}, {{"b"}}}; }
    static void d3_s_planeNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] [] a = {null}; }
    static void d3_s_planeMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] [] a = {{{"a"}}, null}; }
    static void d3_s_allMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] [] a = {{{"a", n}, null}, null}; }
    static void d3_s_unfilledRow(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] [] a = {{{"a"}, new String[2]}}; }
    static void d3_s_unfilledPlane(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] [] a = {{{"a"}}, new String[2][2]}; }
    static void d3_s_missingRows(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] [] a = {{{"a"}}, new String[2][]}; }
    static void d3_s_rowVarNull(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] [] a = {{r}, {nr}}; }

    // 3-dimensional, nullable: rows
    static void d3_r_full(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] /*@ nullable */ [] a = {{{"a"}, {"b", "c"}}, {{"d"}}}; }
    static void d3_r_empty(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] /*@ nullable */ [] a = {{{}}, {}}; }
    static void d3_r_stringNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] /*@ nullable */ [] a = {{{n}}}; }
    static void d3_r_stringMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] /*@ nullable */ [] a = {{{"a"}, {"b", n}}, {{"c"}}}; }
    static void d3_r_rowNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] /*@ nullable */ [] a = {{null}}; }
    static void d3_r_rowMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] /*@ nullable */ [] a = {{{"a"}, null}, {{"b"}}}; }
    static void d3_r_planeNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] /*@ nullable */ [] a = {null}; }
    static void d3_r_planeMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] /*@ nullable */ [] a = {{{"a"}}, null}; }
    static void d3_r_allMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] /*@ nullable */ [] a = {{{"a", n}, null}, null}; }
    static void d3_r_unfilledRow(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] /*@ nullable */ [] a = {{{"a"}, new String[2]}}; }
    static void d3_r_unfilledPlane(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] /*@ nullable */ [] a = {{{"a"}}, new String[2][2]}; }
    static void d3_r_missingRows(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] /*@ nullable */ [] a = {{{"a"}}, new String[2][]}; }
    static void d3_r_rowVarNull(@Nullable String n, String[] r, @Nullable String[] nr) { String[] [] /*@ nullable */ [] a = {{r}, {nr}}; }

    // 3-dimensional, nullable: rows, strings
    static void d3_rs_full(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] /*@ nullable */ [] a = {{{"a"}, {"b", "c"}}, {{"d"}}}; }
    static void d3_rs_empty(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] /*@ nullable */ [] a = {{{}}, {}}; }
    static void d3_rs_stringNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] /*@ nullable */ [] a = {{{n}}}; }
    static void d3_rs_stringMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] /*@ nullable */ [] a = {{{"a"}, {"b", n}}, {{"c"}}}; }
    static void d3_rs_rowNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] /*@ nullable */ [] a = {{null}}; }
    static void d3_rs_rowMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] /*@ nullable */ [] a = {{{"a"}, null}, {{"b"}}}; }
    static void d3_rs_planeNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] /*@ nullable */ [] a = {null}; }
    static void d3_rs_planeMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] /*@ nullable */ [] a = {{{"a"}}, null}; }
    static void d3_rs_allMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] /*@ nullable */ [] a = {{{"a", n}, null}, null}; }
    static void d3_rs_unfilledRow(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] /*@ nullable */ [] a = {{{"a"}, new String[2]}}; }
    static void d3_rs_unfilledPlane(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] /*@ nullable */ [] a = {{{"a"}}, new String[2][2]}; }
    static void d3_rs_missingRows(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] /*@ nullable */ [] a = {{{"a"}}, new String[2][]}; }
    static void d3_rs_rowVarNull(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] [] /*@ nullable */ [] a = {{r}, {nr}}; }

    // 3-dimensional, nullable: planes
    static void d3_p_full(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] [] a = {{{"a"}, {"b", "c"}}, {{"d"}}}; }
    static void d3_p_empty(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] [] a = {{{}}, {}}; }
    static void d3_p_stringNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] [] a = {{{n}}}; }
    static void d3_p_stringMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] [] a = {{{"a"}, {"b", n}}, {{"c"}}}; }
    static void d3_p_rowNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] [] a = {{null}}; }
    static void d3_p_rowMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] [] a = {{{"a"}, null}, {{"b"}}}; }
    static void d3_p_planeNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] [] a = {null}; }
    static void d3_p_planeMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] [] a = {{{"a"}}, null}; }
    static void d3_p_allMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] [] a = {{{"a", n}, null}, null}; }
    static void d3_p_unfilledRow(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] [] a = {{{"a"}, new String[2]}}; }
    static void d3_p_unfilledPlane(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] [] a = {{{"a"}}, new String[2][2]}; }
    static void d3_p_missingRows(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] [] a = {{{"a"}}, new String[2][]}; }
    static void d3_p_rowVarNull(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] [] a = {{r}, {nr}}; }

    // 3-dimensional, nullable: planes, strings
    static void d3_ps_full(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] [] a = {{{"a"}, {"b", "c"}}, {{"d"}}}; }
    static void d3_ps_empty(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] [] a = {{{}}, {}}; }
    static void d3_ps_stringNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] [] a = {{{n}}}; }
    static void d3_ps_stringMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] [] a = {{{"a"}, {"b", n}}, {{"c"}}}; }
    static void d3_ps_rowNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] [] a = {{null}}; }
    static void d3_ps_rowMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] [] a = {{{"a"}, null}, {{"b"}}}; }
    static void d3_ps_planeNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] [] a = {null}; }
    static void d3_ps_planeMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] [] a = {{{"a"}}, null}; }
    static void d3_ps_allMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] [] a = {{{"a", n}, null}, null}; }
    static void d3_ps_unfilledRow(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] [] a = {{{"a"}, new String[2]}}; }
    static void d3_ps_unfilledPlane(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] [] a = {{{"a"}}, new String[2][2]}; }
    static void d3_ps_missingRows(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] [] a = {{{"a"}}, new String[2][]}; }
    static void d3_ps_rowVarNull(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] [] a = {{r}, {nr}}; }

    // 3-dimensional, nullable: planes, rows
    static void d3_pr_full(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}, {"b", "c"}}, {{"d"}}}; }
    static void d3_pr_empty(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{}}, {}}; }
    static void d3_pr_stringNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{n}}}; }
    static void d3_pr_stringMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}, {"b", n}}, {{"c"}}}; }
    static void d3_pr_rowNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] /*@ nullable */ [] a = {{null}}; }
    static void d3_pr_rowMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}, null}, {{"b"}}}; }
    static void d3_pr_planeNone(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] /*@ nullable */ [] a = {null}; }
    static void d3_pr_planeMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}}, null}; }
    static void d3_pr_allMix(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a", n}, null}, null}; }
    static void d3_pr_unfilledRow(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}, new String[2]}}; }
    static void d3_pr_unfilledPlane(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}}, new String[2][2]}; }
    static void d3_pr_missingRows(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}}, new String[2][]}; }
    static void d3_pr_rowVarNull(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] /*@ nullable */ [] a = {{r}, {nr}}; }

    // 3-dimensional, nullable: planes, rows, strings
    static void d3_prs_full(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}, {"b", "c"}}, {{"d"}}}; }
    static void d3_prs_empty(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{}}, {}}; }
    static void d3_prs_stringNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{n}}}; }
    static void d3_prs_stringMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}, {"b", n}}, {{"c"}}}; }
    static void d3_prs_rowNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] /*@ nullable */ [] a = {{null}}; }
    static void d3_prs_rowMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}, null}, {{"b"}}}; }
    static void d3_prs_planeNone(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] /*@ nullable */ [] a = {null}; }
    static void d3_prs_planeMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}}, null}; }
    static void d3_prs_allMix(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a", n}, null}, null}; }
    static void d3_prs_unfilledRow(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}, new String[2]}}; }
    static void d3_prs_unfilledPlane(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}}, new String[2][2]}; }
    static void d3_prs_missingRows(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] /*@ nullable */ [] a = {{{"a"}}, new String[2][]}; }
    static void d3_prs_rowVarNull(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] /*@ nullable */ [] /*@ nullable */ [] a = {{r}, {nr}}; }

    // The array variable itself is nullable
    static void var1(@Nullable String n, String[] r, @Nullable String[] nr) { String /*@ nullable */ [] a = {"a", n}; }
    static void var1null(@Nullable String n, String[] r, @Nullable String[] nr) { String /*@ nullable */ [] a = null; }
    static void var2(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String /*@ nullable */ [][] a = {{n}, null}; }

    // The new expression has its own nullness, which its initializer must meet
    static void new1(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] a = new String[]{"a", n}; }
    static void new1n(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[] a = new @Nullable String[]{"a", n}; }
    static void new1c(@Nullable String n, String[] r, @Nullable String[] nr) { String[] a = new @Nullable String[]{"a", n}; }
    static void new2(@Nullable String n, String[] r, @Nullable String[] nr) { String[][] a = new String[][]{{"a", n}, null}; }
    static void new2s(@Nullable String n, String[] r, @Nullable String[] nr) { /*@ nullable */ String[][] a = new @Nullable String[][]{{"a", n}, null}; }
    static void new2r(@Nullable String n, String[] r, @Nullable String[] nr) { String[] /*@ nullable */ [] a = new String[] @Nullable []{{"a", n}, null}; }
    static void new2c(@Nullable String n, String[] r, @Nullable String[] nr) { String[][] a = new String[] @Nullable []{{"a"}, null}; }
    static void new3(@Nullable String n, String[] r, @Nullable String[] nr) { String[][][] a = new String[][][]{{{"a", n}, null}, null}; }

    // Primitive elements
    static void int1(@Nullable String n, String[] r, @Nullable String[] nr) { int[] a = {1, 2}; }
    static void int2(@Nullable String n, String[] r, @Nullable String[] nr) { int[][] a = {{1}, null}; }
    static void int2n(@Nullable String n, String[] r, @Nullable String[] nr) { int[] /*@ nullable */ [] a = {{1}, null}; }
    static void int2d(@Nullable String n, String[] r, @Nullable String[] nr) { int[][] a = {{1}, new int[2]}; }
    static void int3(@Nullable String n, String[] r, @Nullable String[] nr) { int[][][] a = {{{1}, null}, null}; }
    static void int3m(@Nullable String n, String[] r, @Nullable String[] nr) { int[][][] a = {{{1}}, new int[2][]}; }
    static void int3n(@Nullable String n, String[] r, @Nullable String[] nr) { int[] /*@ nullable */ [][] a = {{{1}, null}, null}; }

    //@ skipesc
    public static void main(String... args) {
        String[] r = {"r"};
        @Nullable String[] nr = {"r", null};
        System.out.println("1-dimensional, nullable: none");
        d1_nonnull_full(null, r, nr); d1_nonnull_empty(null, r, nr); d1_nonnull_none(null, r, nr);
        d1_nonnull_mix(null, r, nr);
        System.out.println("1-dimensional, nullable: strings");
        d1_s_full(null, r, nr); d1_s_empty(null, r, nr); d1_s_none(null, r, nr); d1_s_mix(null, r, nr);
        System.out.println("2-dimensional, nullable: none");
        d2_nonnull_full(null, r, nr); d2_nonnull_empty(null, r, nr); d2_nonnull_stringNone(null, r, nr);
        d2_nonnull_stringMix(null, r, nr); d2_nonnull_rowNone(null, r, nr); d2_nonnull_rowMix(null, r, nr);
        d2_nonnull_bothMix(null, r, nr); d2_nonnull_unfilled(null, r, nr); d2_nonnull_rowVar(null, r, nr);
        d2_nonnull_rowVarNull(null, r, nr);
        System.out.println("2-dimensional, nullable: strings");
        d2_s_full(null, r, nr); d2_s_empty(null, r, nr); d2_s_stringNone(null, r, nr); d2_s_stringMix(null, r, nr);
        d2_s_rowNone(null, r, nr); d2_s_rowMix(null, r, nr); d2_s_bothMix(null, r, nr); d2_s_unfilled(null, r, nr);
        d2_s_rowVar(null, r, nr); d2_s_rowVarNull(null, r, nr);
        System.out.println("2-dimensional, nullable: rows");
        d2_r_full(null, r, nr); d2_r_empty(null, r, nr); d2_r_stringNone(null, r, nr); d2_r_stringMix(null, r, nr);
        d2_r_rowNone(null, r, nr); d2_r_rowMix(null, r, nr); d2_r_bothMix(null, r, nr); d2_r_unfilled(null, r, nr);
        d2_r_rowVar(null, r, nr); d2_r_rowVarNull(null, r, nr);
        System.out.println("2-dimensional, nullable: rows, strings");
        d2_rs_full(null, r, nr); d2_rs_empty(null, r, nr); d2_rs_stringNone(null, r, nr); d2_rs_stringMix(null, r, nr);
        d2_rs_rowNone(null, r, nr); d2_rs_rowMix(null, r, nr); d2_rs_bothMix(null, r, nr); d2_rs_unfilled(null, r, nr);
        d2_rs_rowVar(null, r, nr); d2_rs_rowVarNull(null, r, nr);
        System.out.println("3-dimensional, nullable: none");
        d3_nonnull_full(null, r, nr); d3_nonnull_empty(null, r, nr); d3_nonnull_stringNone(null, r, nr);
        d3_nonnull_stringMix(null, r, nr); d3_nonnull_rowNone(null, r, nr); d3_nonnull_rowMix(null, r, nr);
        d3_nonnull_planeNone(null, r, nr); d3_nonnull_planeMix(null, r, nr); d3_nonnull_allMix(null, r, nr);
        d3_nonnull_unfilledRow(null, r, nr); d3_nonnull_unfilledPlane(null, r, nr); d3_nonnull_missingRows(null, r, nr);
        d3_nonnull_rowVarNull(null, r, nr);
        System.out.println("3-dimensional, nullable: strings");
        d3_s_full(null, r, nr); d3_s_empty(null, r, nr); d3_s_stringNone(null, r, nr); d3_s_stringMix(null, r, nr);
        d3_s_rowNone(null, r, nr); d3_s_rowMix(null, r, nr); d3_s_planeNone(null, r, nr); d3_s_planeMix(null, r, nr);
        d3_s_allMix(null, r, nr); d3_s_unfilledRow(null, r, nr); d3_s_unfilledPlane(null, r, nr);
        d3_s_missingRows(null, r, nr); d3_s_rowVarNull(null, r, nr);
        System.out.println("3-dimensional, nullable: rows");
        d3_r_full(null, r, nr); d3_r_empty(null, r, nr); d3_r_stringNone(null, r, nr); d3_r_stringMix(null, r, nr);
        d3_r_rowNone(null, r, nr); d3_r_rowMix(null, r, nr); d3_r_planeNone(null, r, nr); d3_r_planeMix(null, r, nr);
        d3_r_allMix(null, r, nr); d3_r_unfilledRow(null, r, nr); d3_r_unfilledPlane(null, r, nr);
        d3_r_missingRows(null, r, nr); d3_r_rowVarNull(null, r, nr);
        System.out.println("3-dimensional, nullable: rows, strings");
        d3_rs_full(null, r, nr); d3_rs_empty(null, r, nr); d3_rs_stringNone(null, r, nr); d3_rs_stringMix(null, r, nr);
        d3_rs_rowNone(null, r, nr); d3_rs_rowMix(null, r, nr); d3_rs_planeNone(null, r, nr);
        d3_rs_planeMix(null, r, nr); d3_rs_allMix(null, r, nr); d3_rs_unfilledRow(null, r, nr);
        d3_rs_unfilledPlane(null, r, nr); d3_rs_missingRows(null, r, nr); d3_rs_rowVarNull(null, r, nr);
        System.out.println("3-dimensional, nullable: planes");
        d3_p_full(null, r, nr); d3_p_empty(null, r, nr); d3_p_stringNone(null, r, nr); d3_p_stringMix(null, r, nr);
        d3_p_rowNone(null, r, nr); d3_p_rowMix(null, r, nr); d3_p_planeNone(null, r, nr); d3_p_planeMix(null, r, nr);
        d3_p_allMix(null, r, nr); d3_p_unfilledRow(null, r, nr); d3_p_unfilledPlane(null, r, nr);
        d3_p_missingRows(null, r, nr); d3_p_rowVarNull(null, r, nr);
        System.out.println("3-dimensional, nullable: planes, strings");
        d3_ps_full(null, r, nr); d3_ps_empty(null, r, nr); d3_ps_stringNone(null, r, nr); d3_ps_stringMix(null, r, nr);
        d3_ps_rowNone(null, r, nr); d3_ps_rowMix(null, r, nr); d3_ps_planeNone(null, r, nr);
        d3_ps_planeMix(null, r, nr); d3_ps_allMix(null, r, nr); d3_ps_unfilledRow(null, r, nr);
        d3_ps_unfilledPlane(null, r, nr); d3_ps_missingRows(null, r, nr); d3_ps_rowVarNull(null, r, nr);
        System.out.println("3-dimensional, nullable: planes, rows");
        d3_pr_full(null, r, nr); d3_pr_empty(null, r, nr); d3_pr_stringNone(null, r, nr); d3_pr_stringMix(null, r, nr);
        d3_pr_rowNone(null, r, nr); d3_pr_rowMix(null, r, nr); d3_pr_planeNone(null, r, nr);
        d3_pr_planeMix(null, r, nr); d3_pr_allMix(null, r, nr); d3_pr_unfilledRow(null, r, nr);
        d3_pr_unfilledPlane(null, r, nr); d3_pr_missingRows(null, r, nr); d3_pr_rowVarNull(null, r, nr);
        System.out.println("3-dimensional, nullable: planes, rows, strings");
        d3_prs_full(null, r, nr); d3_prs_empty(null, r, nr); d3_prs_stringNone(null, r, nr);
        d3_prs_stringMix(null, r, nr); d3_prs_rowNone(null, r, nr); d3_prs_rowMix(null, r, nr);
        d3_prs_planeNone(null, r, nr); d3_prs_planeMix(null, r, nr); d3_prs_allMix(null, r, nr);
        d3_prs_unfilledRow(null, r, nr); d3_prs_unfilledPlane(null, r, nr); d3_prs_missingRows(null, r, nr);
        d3_prs_rowVarNull(null, r, nr);
        System.out.println("The array variable itself is nullable");
        var1(null, r, nr); var1null(null, r, nr); var2(null, r, nr);
        System.out.println("The new expression has its own nullness, which its initializer must meet");
        new1(null, r, nr); new1n(null, r, nr); new1c(null, r, nr); new2(null, r, nr); new2s(null, r, nr);
        new2r(null, r, nr); new2c(null, r, nr); new3(null, r, nr);
        System.out.println("Primitive elements");
        int1(null, r, nr); int2(null, r, nr); int2n(null, r, nr); int2d(null, r, nr); int3(null, r, nr);
        int3m(null, r, nr); int3n(null, r, nr);
    }
}
