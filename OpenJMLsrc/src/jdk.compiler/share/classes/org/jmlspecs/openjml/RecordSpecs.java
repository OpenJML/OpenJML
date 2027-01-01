/*
 * This file is part of the OpenJML project.
 */
package org.jmlspecs.openjml;

import static org.jmlspecs.openjml.ext.AssignableClauseExtension.*;
import static org.jmlspecs.openjml.ext.MethodExprClauseExtensions.*;
import static org.jmlspecs.openjml.ext.MethodSimpleClauseExtensions.alsoClause;
import static org.jmlspecs.openjml.ext.MethodSimpleClauseExtensions.normalBehaviorClause;

import java.util.HashSet;
import java.util.Set;

import org.jmlspecs.openjml.JmlSpecs.MethodSpecs;
import org.jmlspecs.openjml.JmlTree.*;
import org.jmlspecs.openjml.ext.JmlPrimitiveTypes;
import org.jmlspecs.openjml.ext.Modifiers;
import org.jmlspecs.openjml.ext.SingletonExpressions;

import com.sun.tools.javac.code.*;
import com.sun.tools.javac.code.Symbol.*;
import com.sun.tools.javac.comp.Enter;
import com.sun.tools.javac.tree.*;
import com.sun.tools.javac.tree.JCTree.*;
import com.sun.tools.javac.util.*;

/** Generates, for ESC, the specification of a record's implicit equals method and, for a record whose components are
 *  all immutable, the model method isEqualTo (#1253). Both compare the components as the implicit equals does. */
public class RecordSpecs {

    protected static final Context.Key<RecordSpecs> key = new Context.Key<>();

    protected final Context context;
    protected final JmlSpecs specs;
    protected final JmlTreeUtils treeutils;
    protected final Symtab syms;
    protected final Types types;
    protected final Names names;
    protected final Name isEqualTo;

    public static RecordSpecs instance(Context context) {
        RecordSpecs r = context.get(key);
        return r != null ? r : new RecordSpecs(context);
    }

    protected RecordSpecs(Context context) {
        context.put(key, this);
        this.context = context;
        this.specs = JmlSpecs.instance(context);
        this.treeutils = JmlTreeUtils.instance(context);
        this.syms = Symtab.instance(context);
        this.types = Types.instance(context);
        this.names = Names.instance(context);
        this.isEqualTo = names.fromString("isEqualTo");
    }

    /** Called when the implicit members of a record have been entered */
    public void implicitMembersEntered(JmlClassDecl decl) {
        setAccessorNullness(decl);
        addAccessorBodies(decl);
        enterIsEqualTo(decl.sym);
    }

    /** For a record read from its class file, along with the .java file as its specifications: gives the members that the .java
     *  file does not declare the specifications of implicit members. The class file does not say which members are implicit,
     *  except that there is a declaration for any other member (#1528). */
    public void implicitBinaryMembers(ClassSymbol record) {
        if (!Utils.instance(context).esc) return;
        for (RecordComponent rc: record.getRecordComponents()) { // ClassReader does not mark the fields
            if (record.members().findFirst(rc.name, s -> s instanceof VarSymbol) instanceof VarSymbol f) f.flags_field |= Flags.RECORD;
        }
        List<VarSymbol> fields = componentFields(record);
        List<Type> componentTypes = types.erasure(fields.map(f -> f.type));
        ListBuffer<MethodSymbol> implicit = new ListBuffer<>();
        for (Symbol s: record.members().getSymbols(s -> s instanceof MethodSymbol && !Utils.isJML(s.flags()))) {
            MethodSymbol m = (MethodSymbol)s;
            MethodSpecs mspecs = specs.get(m);
            if (mspecs != null && mspecs.specDecl != null) continue;
            if (!m.isConstructor()) {
                m.flags_field |= Flags.GENERATED_MEMBER;
            } else if (types.isSameTypes(types.erasure(m.type.getParameterTypes()), componentTypes)) {
                m.flags_field |= Flags.GENERATEDCONSTR;
                List<VarSymbol> params = m.params();
                for (VarSymbol field: fields) { // The class file might not have the names
                    params.head.name = field.name;
                    params = params.tail;
                }
            }
            implicit.add(m);
        }
        enterIsEqualTo(record);
        JmlTree.Maker M = JmlTree.Maker.fixedPosInstance(context).at(Position.NOPOS);
        for (MethodSymbol m: implicit) specs.putAttrSpecs(m, specs.defaultSpecs((JmlMethodDecl)M.MethodDef(m, null)));
    }

    /** For ESC, adds the implicit accessors to the record, with the bodies that Lower gives them later, so that they are
     *  checked against their specifications, including those inherited from an interface */
    protected void addAccessorBodies(JmlClassDecl decl) {
        if (!Utils.instance(context).esc) return;
        for (RecordComponent rc: decl.sym.getRecordComponents()) {
            if (!(rc.accessorMeth instanceof JmlMethodDecl m) || m.body != null || !isGenerated(m.sym)) continue;
            JmlTree.Maker M = JmlTree.Maker.fixedPosInstance(context).at(m.pos);
            m.body = M.Block(0, List.of(M.Return(M.Ident(rc.name))));
            // Omit the component's annotations, which javac copied without their JML kinds: setReturnNullity uses the component's nullness
            m.mods = M.Modifiers(m.mods.flags);
            m.restype = M.Type(m.sym.type.getReturnType());
            m.sourcefile = decl.sourcefile;
            m.specsDecl = m;
            decl.defs = decl.defs.append(m);
            MethodSpecs mspecs = specs.defaultSpecs(m);
            mspecs.specDecl = mspecs.javaDecl = m;
            // Built with symbols and types; attributing it again would turn the identity of floating-point values into ==
            specs.setStatus(m.sym, JmlSpecs.SpecsStatus.SPECS_ATTR);
            unfinishedAccessors.add(m.sym);
        }
    }

    /** Implicit accessors for which finishAccessors is still to be done */
    protected final java.util.List<MethodSymbol> unfinishedAccessors = new java.util.ArrayList<>();

    /** Completes the specifications of implicit accessors that implement an interface method. Such an accessor is not a
     *  helper, since it may need the record's invariants to satisfy the inherited specification. This is not known when the
     *  accessor is entered, because the members of the interface may be entered later. */
    public void finishAccessors() {
        if (unfinishedAccessors.isEmpty()) return;
        var accessors = java.util.List.copyOf(unfinishedAccessors); // finding the overridden methods may load more records
        unfinishedAccessors.clear();
        for (MethodSymbol m: accessors) {
            if (Utils.instance(context).parents(m, false).isEmpty()) continue;
            MethodSpecs mspecs = specs.getLoadedSpecs(m);
            ((JmlModifiers)mspecs.mods).jmlmods.removeIf(t -> t.jmlclausekind == Modifiers.HELPER);
            mspecs.cases.cases.head.also = alsoClause;
        }
    }

    /** Gives the parameters of the implicit constructor the nullness that the .jml file, if any, states for the components:
     *  javac copies their types from the .java file */
    public void setConstructorNullness(JmlClassDecl decl) {
        for (JCTree t: decl.defs) {
            if (!(t instanceof JmlMethodDecl m) || m.sym == null || (m.sym.flags() & Flags.GENERATEDCONSTR) == 0) continue;
            ListBuffer<Type> argtypes = new ListBuffer<>();
            for (JCVariableDecl p: m.params) {
                Type type = p.sym.type;
                JmlVariableDecl spec = componentSpec(decl, p.name);
                if (spec != null) p.type = p.sym.type = type = specs.withSpecNullness(spec.vartype, type);
                argtypes.add(type);
            }
            m.sym.type = new Type.MethodType(argtypes.toList(), m.sym.type.getReturnType(), m.sym.type.getThrownTypes(), syms.methodClass);
        }
    }

    /** As setConstructorNullness, for the results of the implicit accessors */
    protected void setAccessorNullness(JmlClassDecl decl) {
        for (VarSymbol field: componentFields(decl.sym)) {
            JmlVariableDecl spec = componentSpec(decl, field.name);
            if (spec == null) continue;
            for (Symbol s: decl.sym.members().getSymbolsByName(field.name)) {
                if (!(s instanceof MethodSymbol m) || !isGenerated(m) || !m.type.getParameterTypes().isEmpty()) continue;
                Type result = specs.withSpecNullness(spec.vartype, m.type.getReturnType());
                m.type = new Type.MethodType(List.nil(), result, m.type.getThrownTypes(), syms.methodClass);
            }
        }
    }

    /** The declaration of the component in the .jml file, or null if there is none */
    protected /*@ nullable */ JmlVariableDecl componentSpec(JmlClassDecl decl, Name name) {
        for (JCVariableDecl field: TreeInfo.recordFields(decl)) {
            if (field.name == name && field instanceof JmlVariableDecl f && f.specsDecl != f) return f.specsDecl;
        }
        return null;
    }

    /** Enters the model method isEqualTo into a record, once its other members are entered, if the record has an implicit
     *  equals, does not declare isEqualTo, and has only immutable components. With a mutable component, an isEqualTo
     *  that depends on the component would be contradictory after the component changes (#1386). */
    public void enterIsEqualTo(ClassSymbol record) {
        if (!Utils.instance(context).esc) return;
        MethodSymbol equals = findDeclared(record, names.equals);
        if (equals == null || !isGenerated(equals) || findDeclared(record, isEqualTo) != null) return;
        if (!hasImmutableComponents(record, new HashSet<>())) return;
        Type mtype = new Type.MethodType(List.of(syms.objectType), syms.booleanType, List.nil(), syms.methodClass);
        MethodSymbol m = new MethodSymbol(Flags.PUBLIC|Flags.RECORD|Flags.GENERATED_MEMBER|Utils.JMLBIT, isEqualTo, mtype, record);
        m.params = List.of(new VarSymbol(Flags.PARAMETER, names.fromString("obj"), syms.objectType, m));
        record.members_field.enter(m);
    }

    /** The generated specification of the given method, or null if it is not a record's implicit equals or generated isEqualTo */
    public /*@ nullable */ MethodSpecs equalitySpecs(MethodSymbol sym) {
        if (!Utils.instance(context).esc || !isGenerated(sym) || !(sym.owner instanceof ClassSymbol record) || !record.isRecord()) return null;
        boolean model = sym.name == isEqualTo;
        if (!model && !(sym.name == names.equals && isEquality(sym))) return null;
        specs.getLoadedSpecs((ClassSymbol)syms.objectType.tsym);
        Symbol privateState = syms.objectType.tsym.members().findFirst(names.fromString("privateState"));
        if (privateState == null) return null; // No library specs

        var decl = specs.getLoadedSpecs(record).javaDecl;
        int pos = decl == null ? Position.NOPOS : decl.pos;
        Log log = Log.instance(context);
        var prev = decl == null ? log.currentSourceFile() : log.useSource(decl.sourcefile);
        try {
            JmlTree.Maker M = JmlTree.Maker.fixedPosInstance(context).at(pos);
            ListBuffer<JmlMethodClause> clauses = new ListBuffer<>();
            JCExpression written = model ? new JmlStoreRefKeyword(pos, JmlPrimitiveTypes.nothingKind) : treeutils.makeIdent(pos, privateState);
            clauses.add(M.JmlMethodClauseStoreRef(assignableID, assignableClauseKind, List.of(written)));
            // Only final fields and immutable objects are read
            if (model) clauses.add(M.JmlMethodClauseStoreRef(readsID, accessibleClauseKind,
                    List.of(new JmlStoreRefKeyword(pos, JmlPrimitiveTypes.nothingKind))));
            for (JCExpression e: resultFormulas(sym, record, pos)) {
                clauses.add(M.JmlMethodClauseExpr(ensuresID, ensuresClauseKind, e));
            }
            var cs = M.JmlSpecificationCase(M.Modifiers(Flags.PUBLIC), false, normalBehaviorClause, null, clauses.toList(), null);
            JmlMethodSpecs cases = M.JmlMethodSpecs(List.of(cs));
            JmlMethodDecl mdecl = (JmlMethodDecl)M.MethodDef(sym, null);
            specs.addModifier(pos, Modifiers.NULLABLE, mdecl.params.head.mods);
            cases.decl = mdecl;
            cases.deSugared = null;
            var mods = mdecl.mods;
            if (model) {
                Utils.setJML(mods);
                specs.addModifier(pos, Modifiers.MODEL, mods);
                specs.addModifier(pos, Modifiers.PURE, mods);
            }
            MethodSpecs mspecs = new MethodSpecs(mods, cases);
            mspecs.specDecl = mdecl;
            return mspecs;
        } finally {
            log.useSource(prev);
        }
    }

    /** The postconditions that relate \result to the comparisons of the components. If the value of equals is not known
     *  for some component, it is known only that the same reference is equal, and that different values of the other
     *  components give false. */
    protected List<JCExpression> resultFormulas(MethodSymbol sym, ClassSymbol record, int pos) {
        VarSymbol other = sym.params().head;
        Type rtype = types.erasure(record.type);
        JCExpression known = treeutils.makeInstanceOf(pos, treeutils.makeIdent(pos, other), rtype);
        JCExpression same = treeutils.makeInstanceOf(pos, treeutils.makeIdent(pos, other), rtype);
        boolean complete = true;
        for (VarSymbol field: componentFields(record)) {
            JCExpression c = comparison(field, other, rtype, pos);
            if (c == null) {
                complete = false;
                c = treeutils.makeEqObject(pos, mine(field, pos), others(field, other, rtype, pos));
            } else {
                known = treeutils.makeAnd(pos, known, c);
                c = comparison(field, other, rtype, pos); // A separate copy of the tree
            }
            same = treeutils.makeAnd(pos, same, c);
        }
        if (complete) return List.of(treeutils.makeEquality(pos, result(pos), known));
        return List.of(treeutils.makeImplies(pos, result(pos), known), treeutils.makeImplies(pos, same, result(pos)));
    }

    /** The value of the comparison of a component by the implicit equals (cf. java.lang.Record.equals), or null if unknown */
    protected /*@ nullable */ JCExpression comparison(VarSymbol field, VarSymbol other, Type rtype, int pos) {
        JCExpression a = mine(field, pos);
        JCExpression b = others(field, other, rtype, pos);
        Type t = field.type;
        // For float and double, makeEquality is identity, not ==: NaN equals NaN, and 0.0 does not equal -0.0
        if (t.isPrimitive()) return treeutils.makeEquality(pos, a, b);
        if (isComparedByIdentity(t)) return treeutils.makeEqObject(pos, a, b);
        MethodSymbol m = findModelEquality(t);
        if (m == null) return null;
        return treeutils.makeConditional(pos, treeutils.makeEqNull(pos, a), treeutils.makeEqNull(pos, b),
                treeutils.makeMethodInvocation(a, mine(field, pos), m, others(field, other, rtype, pos)));
    }

    /** The isEqualTo that gives the value of equals for objects of type t: the closest one declared by t or a supertype
     *  other than Object, if the same type also declares equals. A class that declares both states that they agree (#8);
     *  a record's implicit equals is only known to agree with a generated isEqualTo. */
    protected /*@ nullable */ MethodSymbol findModelEquality(Type t) {
        for (Type s: types.closure(types.erasure(t))) {
            if (s.tsym == syms.objectType.tsym || !(s.tsym instanceof ClassSymbol c)) continue;
            specs.getLoadedSpecs(c); // Enters the model methods
            MethodSymbol m = findDeclared(c, isEqualTo);
            if (m == null) continue;
            MethodSymbol e = findDeclared(c, names.equals);
            return e != null && (!isGenerated(e) || isGenerated(m)) ? m : null;
        }
        return null;
    }

    protected boolean hasImmutableComponents(ClassSymbol record, Set<ClassSymbol> enclosing) {
        if (!enclosing.add(record)) return false; // A recursive record: its isEqualTo would be recursive
        try {
            for (VarSymbol field: componentFields(record)) {
                Type t = field.type;
                if (t.isPrimitive() || isComparedByIdentity(t) || t.tsym == syms.stringType.tsym
                        || types.unboxedType(t).isPrimitive()) continue;
                if (!(t.tsym instanceof ClassSymbol c) || !c.isRecord() || !hasOnlyImplicitEquality(c)
                        || !hasImmutableComponents(c, enclosing)) return false;
            }
            return true;
        } finally {
            enclosing.remove(record);
        }
    }

    /** Whether a record, whose members other than its fields may not be entered yet, declares neither equals nor isEqualTo.
     *  False for a binary record, because a class file does not tell whether equals is implicit. */
    protected boolean hasOnlyImplicitEquality(ClassSymbol record) {
        record.complete();
        var env = Enter.instance(context).getEnv(record);
        if (env == null || !(env.tree instanceof JmlClassDecl decl)) return false;
        return !declaresEquality(decl) && (decl.specsDecl == null || !declaresEquality(decl.specsDecl));
    }

    protected boolean declaresEquality(JmlClassDecl decl) {
        for (JCTree t: decl.defs) {
            if (t instanceof JCMethodDecl m && (m.name == names.equals || m.name == isEqualTo) && m.params.size() == 1) return true;
        }
        return false;
    }

    /** Whether equals of a value of this type is ==: arrays and enum constants */
    protected boolean isComparedByIdentity(Type t) {
        return t.hasTag(TypeTag.ARRAY) || (t.tsym.flags() & Flags.ENUM) != 0;
    }

    /** The fields of the components of the record, in order */
    protected List<VarSymbol> componentFields(ClassSymbol record) {
        List<VarSymbol> fields = List.nil();
        // Symbols are listed latest first
        for (Symbol s: record.members().getSymbols(s -> s instanceof VarSymbol && (s.flags() & Flags.RECORD) != 0 && !s.isStatic())) {
            fields = fields.prepend((VarSymbol)s);
        }
        return fields;
    }

    /** The method with this name and one formal parameter, of type Object, that the class itself declares */
    protected /*@ nullable */ MethodSymbol findDeclared(ClassSymbol c, Name name) {
        for (Symbol s: c.members().getSymbolsByName(name)) {
            if (s instanceof MethodSymbol m && isEquality(m)) return m;
        }
        return null;
    }

    protected boolean isEquality(MethodSymbol m) {
        var formals = m.type.getParameterTypes();
        return formals.size() == 1 && formals.head.tsym == syms.objectType.tsym;
    }

    protected boolean isGenerated(MethodSymbol m) {
        return (m.flags() & Flags.GENERATED_MEMBER) != 0;
    }

    protected JCExpression mine(VarSymbol field, int pos) {
        return treeutils.makeIdent(pos, field);
    }

    protected JCExpression others(VarSymbol field, VarSymbol other, Type rtype, int pos) {
        JCExpression cast = JmlTree.Maker.fixedPosInstance(context).at(pos).TypeCast(rtype, treeutils.makeIdent(pos, other));
        return treeutils.makeSelect(pos, cast, field);
    }

    protected JCExpression result(int pos) {
        JCExpression r = JmlTree.Maker.fixedPosInstance(context).at(pos).JmlSingleton(SingletonExpressions.resultKind);
        r.type = syms.booleanType;
        return r;
    }
}
