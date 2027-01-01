module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayersStep
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ListWeight

/-!
# The growth of the pass over the layer codes

See Section 17. One step of the pass (`stepS`) adds to the measure of the
state (the weights of the strand counts and references) at most a constant times the size
of the annotated code (`measure_stepS`), and adds to the size of the state at most a constant times
the measure plus the size of the code (`size_stepS`): the constants are maxima over the finitely
many letters, tables and roles.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

/-- The maximum of a function on a finite type. -/
def fsup {X : Type} [Fintype X] (f : X → ℕ) : ℕ := Finset.univ.sup f

/-- Each value is at most the finite supremum. -/
theorem le_fsup {X : Type} [Fintype X] (f : X → ℕ) (x : X) : f x ≤ fsup f :=
  Finset.le_sup (f := f) (Finset.mem_univ x)

/-! ## Entries placed at references -/

/-- The size of a tag reference. -/
theorem size_tagRef (b : Bool) (n : ℕ) : tagRefBits.size (b, n) = 3 + natBitEncoding.size n := by
  simp only [tagRefBits, prodBitEncoding_size, boolBitEncoding_size]

/-- The size of the default tag reference. -/
theorem size_tagRef_default : tagRefBits.size ((false, 0) : TagRef) = 3 := by
  rw [size_tagRef, natBitEncoding_size_eq_natSize, Nat.size_zero]

/-- The size of a triple of references. -/
theorem size_refs (r1 r2 r3 : TagRef) :
    refsBits.size (r1, r2, r3) = 2 * tagRefBits.size r1 + 1 + (2 * tagRefBits.size r2 + 1 + tagRefBits.size r3) := by
  simp only [refsBits, prodBitEncoding_size]

/-! ## Selection by an output specification -/

/-- The weight of the output specification is bounded. -/
theorem wt_outspec_le {α : Type} (enc : BitEncoding α) (l : List α) (d : α) (spec : List (Option ℕ))
    (hnd : (spec.filterMap id).Nodup) :
    wt enc (spec.map fun o => o.elim d fun i => l.getD i d) ≤ wt enc l + 2 * (spec.length * (enc.size d + 1)) := by
  have h1 : ∀ spec : List (Option ℕ), wt enc (spec.map fun o => o.elim d fun i => l.getD i d) ≤
      wt enc ((spec.filterMap id).map fun i => l.getD i d) + spec.length * (enc.size d + 1) := by
    intro spec
    induction spec with
    | nil => simp [wt]
    | cons o rest ih =>
      cases o with
      | none =>
        simp only [wt, List.map_cons, List.sum_cons, List.filterMap_cons, Option.elim, id, List.length_cons] at ih ⊢
        nlinarith
      | some i =>
        simp only [wt, List.map_cons, List.sum_cons, List.filterMap_cons, Option.elim, id, List.length_cons] at ih ⊢
        nlinarith
  have h2 := wt_select_le enc l d (spec.filterMap id) hnd
  have h3 : (spec.filterMap id).length ≤ spec.length := List.length_filterMap_le _ _
  have h4 := h1 spec
  have h5 : (spec.filterMap id).length * (enc.size d + 1) ≤ spec.length * (enc.size d + 1) :=
    Nat.mul_le_mul_right _ h3
  omega

/-- The output specification has distinct positions. -/
theorem outSpec_nodup {N : ℕ} {W : Type} (words : W → List (LineLetter N)) (k : CompiledRole N W) :
    ((outSpec words k).filterMap id).Nodup := by
  cases k <;> simp [outSpec]


/-! ## The measure and the growth of one step -/

section Step

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  {m R : ℕ} [NeZero R] [NeZero m] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-- The number of forward references of a role. -/
def nFwd (k : CompiledRole N W) : ℕ :=
  if isPlain k then 0 else (sortPorts (k.output ρ.words)).length

/-- **The constant of the pass**: maxima over the letters, tables and roles. -/
def passConst : ℕ :=
  fsup (fun r : Fin M => wt natBitEncoding (strandsOf ρ s ((roleCode.symm r).output ρ.words)) +
      (outSpec ρ.words (roleCode.symm r)).length + wt (localEntryBits m R) (couponL (ρ.coupon (roleCode.symm r))) +
      (couponL (ρ.coupon (roleCode.symm r))).length + letterStrands ρ s (roleCode.symm r).input +
      (sortIdx (roleCode.symm r)).length + nFwd ρ (roleCode.symm r)) +
    fsup (fun a : Fin T.letters => wt (localEntryBits m R) (readerL a) + (readerL a).length + s a) +
    fsup (fun κ : Fin R => (finBitEncoding R).size κ) + 1

/-- The size of an annotated code is at least the size of its annotation. -/
theorem size_annot_ge (c : LayerCode T.letters M) (t : ℕ) : natBitEncoding.size t ≤ (annotBits T M).size (c, t) := by
  simp only [annotBits, prodBitEncoding_size]; omega

/-- The size of the taken references is bounded by their weight. -/
theorem size_takeRefs_le (l : List TagRef) :
    refsBits.size (takeRefs l) ≤ 10 * (wt tagRefBits l + 3) + 2 := by
  have h0 := size_getD_le tagRefBits l 0 (false, 0)
  rw [size_tagRef_default] at h0
  have h1 := size_getD_le tagRefBits l 1 (l.getD 0 (false, 0))
  have h2 := size_getD_le tagRefBits l 2 (l.getD 0 (false, 0))
  simp only [takeRefs, size_refs]
  omega

/-- The weight of the offset references is bounded. -/
theorem wt_offRefs_le (base t n : ℕ) (hbase : base ≤ t) (idx : List ℕ) (hidx : ∀ j ∈ idx, j < n) :
    wt tagRefBits (idx.map fun j => ((false, base + j) : TagRef)) ≤ idx.length * (natBitEncoding.size t + n + 5) := by
  have h := wt_le_of_forall tagRefBits (idx.map fun j => ((false, base + j) : TagRef)) (natBitEncoding.size t + n + 4) (by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [size_tagRef]
    have h1 := natBitEncoding_size_add_le t j
    have h2 := natSize_le j
    have h3 := natBitEncoding_size_mono (show base + j ≤ t + j by omega)
    have := hidx j hj
    omega)
  simpa using h

end Step

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
