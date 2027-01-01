module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelStepData
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPrefixes
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelKeys

/-!
# Kernels reading the tags of their references

The tags of the references are included on all input wires, so equal keys force the same input transitions, and
precisely those raw positions are the key (Lemma 17.26). For any kernels of the labelled atoms that read
the tags only at the raw positions of their references (`ReadsRefs`), tuples with the same raw key at the atoms of an
expression give it the same labelled list kernel (`lkval_eq_of_rawKey_reads`), and tuples agreeing at the key of a
group step give the decorated group the same labelled list kernel (`lkval_group_eq_of_key_reads`). This is the key
locality of the group matrix of a step for the kernels of type Q, whose atoms read exactly the tags of their
references.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace Ribbon

section Reads

variable {n : ℕ} {S : CouponSignature n} {nC : ℕ} {K : Type} [CommRing K] {d D : ℕ} [NeZero d] [NeZero D]
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] (s : Fin n → ℕ) {kt : ℕ}

/-- **Kernels of labelled atoms read the tags at the raw positions of their references.** -/
def ReadsRefs (F : (Fin kt → Fin D) → RefAtomL S nC → List Λ → List Λ → List (Fin d) → List (Fin d) → K) : Prop :=
  ∀ z z' a, (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) → F z a = F z' a

/-- **Tuples with the same raw key at the atoms of an expression give it the same labelled list kernel**, for kernels
reading the tags of their references. -/
theorem lkval_eq_of_rawKey_reads {F : (Fin kt → Fin D) → RefAtomL S nC → List Λ → List Λ → List (Fin d) →
    List (Fin d) → K} (hF : ReadsRefs F) {z z' : Fin kt → Fin D} {u v : List (Fin n)} (e : RefExprL S nC u v)
    (h : rawKey (PExpr.atoms e) z = rawKey (PExpr.atoms e) z') :
    PExpr.lkval s (F z) e = PExpr.lkval s (F z') e :=
  lkval_congr_atoms s e fun a ha =>
    hF z z' a fun _ hp => getD_eq_of_rawKey (PExpr.atoms e) h (List.mem_flatMap.mpr ⟨a, ha, hp⟩) 0

end Reads

section Group

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W) {K : Type} [CommRing K] {d D : ℕ} [NeZero d] [NeZero D]
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] (s : Fin T.letters → ℕ) {kt : ℕ}

/-- **Tuples agreeing at the key of a group step give the decorated group the same labelled list kernel**, for
kernels reading the tags of their references. -/
theorem lkval_group_eq_of_key_reads
    {F : (Fin kt → Fin D) → RefAtomL (withReaders T.signature) (1 + 2 * N) → List Λ → List Λ → List (Fin d) →
      List (Fin d) → K} (hF : ReadsRefs F)
    (a b : Fin kt → Fin D) (groups : List (Group N W)) (j : ℕ) (g : Group N W)
    (hg : groups[j]? = some g) {w : List (CompiledLetter N)}
    (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (gl : Expr T.signature (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter))
    (hgl : (g.atZero.layers ρ.words).foldl (buildStep ρ g.role.input) (some ⟨g.role.input, Expr.id _⟩) =
      some ⟨g.role.output ρ.words, gl⟩)
    (hkey : ∀ p ∈ groupKeyPos ρ cfg g (prefixStateL ρ cfg groups j), (List.ofFn a).getD p 0 = (List.ofFn b).getD p 0) :
    PExpr.lkval s (F a)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) gl
          (0 + couponCount (rootExpr ρ) + couponCount e) (0 + tagCount (rootExpr ρ) + tagCount e)) =
      PExpr.lkval s (F b)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) gl
          (0 + couponCount (rootExpr ρ) + couponCount e) (0 + tagCount (rootExpr ρ) + tagCount e)) :=
  lkval_congr_atoms s _ fun x hx => hF a b x fun p hp => hkey p (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨x.2, refs_mem_groupRefsL ρ cfg groups j g hg e hb gl hgl x hx, hp⟩))

end Group

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
