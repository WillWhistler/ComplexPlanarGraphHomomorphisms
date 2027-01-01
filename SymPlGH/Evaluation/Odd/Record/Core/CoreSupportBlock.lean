module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportSegment

/-!
# The block of an island core in the fold of the supports of the nodes

Lemma 14.36 (the support of the enlarged root row `u_c` of Lemma 14.37,
and the support of the column of `J`), Lemma 14.37 (`J = d_Q^(-1/2) x_(i_0) Λ_N(w)` with `w` representing
`u_c` in the fixed list of coordinates; the column of `J` is supported on the union, taken over the values `l`
of the bounded closure data (the readings on `b_N` and on `N`), of the fibre `{closure data = l}` intersected
with the classes where `Λ_N^l(w) ≠ 0`), with the output classes of Lemma 14.36.

An island core is a leaf of the walk over the nodes of the text. Its block has a support at every column and an output
class at every column and class (`coreLeafBlock`, of the width `rowWidth` of the walk):

* the support at a column is the union, over the triples of a value of the closure reading, a selected input letter
  and a label `i` of the directions of the enlarged root whose representative has a nonzero read-off of the closure
  applied to it (the list `triples`), of the fibres of the two readings and the direction fibre `i` of the enlarged root
  at the column;
* the output class at a column and a class is that of the enlarged root.

`denotesAt_coreLeafBlock` gives the identities of the block from the identity of Lemma 14.37 and the output classes of
the root; `denotesAt_coreLeafBlock_of_segment` reads the relations of the root block off the segment of the nested fold
placed among the definitions before the nodes, in the form of the field `leaves` of the fold of the supports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs DenotesAt FibreRef FoldRel)

section Block

variable {N q r₀ : ℕ} (nb nP nC : ℕ)

/-- **The block of an island core** (Lemmas 14.36 and 14.37): at a column the union over the triples
of the fibres of the
closure reading and of the input letter and of the direction fibre of the enlarged root (its block at `βU`); at a
column
and a class the output class of the enlarged root. -/
def coreLeafBlock (triples : Fin nb → List (ℕ × ℕ × Fin nP)) (βU : ℕ) : FoldDefs r₀ :=
  unionsBlock nb 0 nC (fun col => (triples col).map fun x => [x.1, x.2.1, βU + nb + (col * nP + x.2.2)])
    (fun _ r => r.elim0) (fun col K => [[βU + nb + nb * nP + (col * nC + K)]])

/-- The leaf block of a core has the row width. -/
theorem length_coreLeafBlock (triples : Fin nb → List (ℕ × ℕ × Fin nP)) (βU : ℕ) :
    (coreLeafBlock (r₀ := r₀) nb nP nC triples βU).length = rowWidth nb nC := by
  rw [coreLeafBlock, length_unionsBlock]
  simp [coreWidth, rowWidth]

/-- The definitions of the leaf block of a core are unions. -/
theorem coreLeafBlock_unions (triples : Fin nb → List (ℕ × ℕ × Fin nP)) (βU : ℕ) :
    ∀ df ∈ coreLeafBlock (r₀ := r₀) nb nP nC triples βU, df.2 = none := by
  intro df hdf
  simp only [coreLeafBlock, unionsBlock, block3, List.mem_append, List.mem_ofFn] at hdf
  rcases hdf with (⟨_, rfl⟩ | ⟨p, rfl⟩) | ⟨_, rfl⟩
  · rfl
  · exact (outCls nb 0 p).elim0
  · rfl

variable {nb nP nC} {dom : (Fin N → Fin q) → Prop} {lab : ℕ → (Fin N → Fin q) → Fin r₀}
  {rel : ℕ → (Fin N → Fin q) → Prop}

/-- The block relation gives the three-block relation with no direction part. -/
theorem block3Rel_of_blockRel {B : ℕ} {sv : Fin nb → (Fin N → Fin q) → Prop}
    {ov : Fin nb → Fin nC → (Fin N → Fin q) → Prop} (h : BlockRel nb nC (rel := rel) B sv ov) :
    Block3Rel nb 0 nC rel B sv (fun _ r => r.elim0) ov :=
  ⟨h.1, fun _ r => r.elim0, fun col K => by rw [Nat.mul_zero, Nat.add_zero]; exact h.out col K⟩

/-- **The identities of the block of an island core**: from the identity of Lemma 14.37 at every column (the support is
the union over the triples of the fibres of the two readings and the direction fibre of the root) and the output classes
of the root, when the readings and the block of the root lie before the block. -/
theorem denotesAt_coreLeafBlock {B βU : ℕ} {triples : Fin nb → List (ℕ × ℕ × Fin nP)}
    {sv : Fin nb → (Fin N → Fin q) → Prop} {ov : Fin nb → Fin nC → (Fin N → Fin q) → Prop}
    (hB : BlockRel nb nC (rel := rel) B sv ov) (hβ : βU + coreWidth nb nP nC ≤ B)
    (hlt : ∀ col, ∀ x ∈ triples col, x.1 < B ∧ x.2.1 < B)
    (hS : ∀ col z, sv col z ↔ dom z ∧ ∃ x ∈ triples col, rel x.1 z ∧ rel x.2.1 z ∧
      rel (βU + nb + (col * nP + x.2.2)) z)
    (hO : ∀ col K z, ov col K z ↔ dom z ∧ rel (βU + nb + nb * nP + (col * nC + K)) z) :
    DenotesAt dom lab B (coreLeafBlock (r₀ := r₀) nb nP nC triples βU) rel := by
  refine denotesAt_unionsBlock (block3Rel_of_blockRel hB) ⟨fun col js hjs j hj => ?_, fun _ r => r.elim0,
    fun col K js hjs j hj => ?_⟩ (fun col z => ?_) (fun _ r => r.elim0) (fun col K z => ?_)
  · simp only [List.mem_map] at hjs
    obtain ⟨x, hx, rfl⟩ := hjs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    have h1 := hlt col x hx
    have h2 := mk_lt nb nP col x.2.2
    unfold coreWidth at hβ
    rcases hj with rfl | rfl | rfl <;> omega
  · simp only [List.mem_singleton] at hjs
    subst hjs
    simp only [List.mem_singleton] at hj
    have h2 := mk_lt nb nC col K
    unfold coreWidth at hβ
    rw [hj]
    omega
  · rw [hS col z]
    simp only [coreExists_mem_map_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · rw [hO col K z]
    simp

end Block

section Segment

variable {n : ℕ} {S : CouponSignature n} {N q r₀ : ℕ} (nb nP nC : ℕ) (carries : Fin S.coupons → Bool)
  (island : CExpr S → Bool) {V : Type} (armCL armCR armTL armTR : V → CExpr S → CExpr S → V)
  (nz : V → Fin nb → (Fin N → Fin q) → Prop) (dr : V → Fin nb → Fin nP → (Fin N → Fin q) → Prop)
  (oc : V → Fin nb → Fin nC → (Fin N → Fin q) → Prop) {dom : (Fin N → Fin q) → Prop}
  {lab : ℕ → (Fin N → Fin q) → Fin r₀}

/-- **The block of an island core in the form of the leaves of the fold of the supports** (Lemmas 14.36 and 14.37): when
the definitions before the nodes `pre` hold, from the index `β`, the segment of the nested fold over
the enlarged root `U` read at its visit `u₀` (their relations being the relations of the visits), the block of the core
reading the root block of the segment denotes, at every index after `pre` and for every family agreeing with the
relations of `pre`, the support of the core given by the identity of Lemma 14.37 and the output classes of the root. -/
theorem denotesAt_coreLeafBlock_of_segment (U : CExpr S) (u₀ : V) (pre : FoldDefs r₀) (β : ℕ)
    (hseg : RelsAt (FoldRel dom (fun _ _ => False) lab pre) β
      (walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc U u₀))
    (hβ : β + (walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc U u₀).length ≤ pre.length)
    (triples : Fin nb → List (ℕ × ℕ × Fin nP))
    (hlt : ∀ col, ∀ x ∈ triples col, x.1 < pre.length ∧ x.2.1 < pre.length)
    (sv : Fin nb → (Fin N → Fin q) → Prop) (ov : Fin nb → Fin nC → (Fin N → Fin q) → Prop)
    (hS : ∀ col z, sv col z ↔ dom z ∧ ∃ x ∈ triples col, FoldRel dom (fun _ _ => False) lab pre x.1 z ∧
      FoldRel dom (fun _ _ => False) lab pre x.2.1 z ∧ dr u₀ col x.2.2 z)
    (hO : ∀ col K z, ov col K z ↔ dom z ∧ oc u₀ col K z) :
    ∀ (B : ℕ) (rel : ℕ → (Fin N → Fin q) → Prop),
      (∀ j < pre.length, rel j = FoldRel dom (fun _ _ => False) lab pre j) → pre.length ≤ B →
        BlockRel nb nC (rel := rel) B sv ov →
          DenotesAt dom lab B (coreLeafBlock (r₀ := r₀) nb nP nC triples
            (β + (walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc U u₀).length -
              coreWidth nb nP nC)) rel := by
  intro B rel hrel hB hb
  have hW := length_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc U u₀
  have hW1 : coreWidth nb nP nC ≤ (walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc U u₀).length := by
    rw [hW]
    exact Nat.le_mul_of_pos_right _ (one_le_evalVisits carries island U)
  have hroot := block3Rel_of_relsAt_walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc U u₀ hseg
  set βU := β + (walkRels carries island armCL armCR armTL armTR nb nP nC nz dr oc U u₀).length -
    coreWidth nb nP nC with hβU
  have hlen : βU + coreWidth nb nP nC ≤ pre.length := by omega
  refine denotesAt_coreLeafBlock hb (by omega) (fun col x hx => ⟨by have := (hlt col x hx).1; omega,
    by have := (hlt col x hx).2; omega⟩) (fun col z => ?_) (fun col K z => ?_)
  · rw [hS col z]
    have hk := mk_lt nb nP col
    constructor
    · rintro ⟨hz, x, hx, h1, h2, h3⟩
      have hk' := hk x.2.2
      refine ⟨hz, x, hx, ?_, ?_, ?_⟩
      · rw [hrel x.1 (hlt col x hx).1]
        exact h1
      · rw [hrel x.2.1 (hlt col x hx).2]
        exact h2
      · rw [hrel _ (by unfold coreWidth at hlen; omega), hroot.2.1 col x.2.2]
        exact h3
    · rintro ⟨hz, x, hx, h1, h2, h3⟩
      have hk' := hk x.2.2
      refine ⟨hz, x, hx, ?_, ?_, ?_⟩
      · rw [← hrel x.1 (hlt col x hx).1]
        exact h1
      · rw [← hrel x.2.1 (hlt col x hx).2]
        exact h2
      · rw [hrel _ (by unfold coreWidth at hlen; omega), hroot.2.1 col x.2.2] at h3
        exact h3
  · rw [hO col K z]
    have hk := mk_lt nb nC col K
    rw [hrel _ (by unfold coreWidth at hlen; omega), hroot.2.2 col K]

end Segment

end SymPlGH.Evaluation.Odd.Record
