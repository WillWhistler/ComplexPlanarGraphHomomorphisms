module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeCorrect
public import SymPlGH.Evaluation.Odd.Record.PhaseAssemblyGated
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStatesFlat

/-!
# The tree format of a record

See Section 15.

The tree input of a shaped input: the physical tree of the distributed tree of its tree state
(`treeOf`), read through `ι`, and the physical tree of the cup tree of its cap system
(`cupTreeOf`), read through `conj′ ∘ ι ∘ conj`; the zero trees when rule 1 makes either term
vanish.

* `treeRing`, `rawTrees`, `recordTreeEncoding`.
* `recordTreeEncoding_correctAt`, `recordTreeEncoding_validAt`: at a shaped input of the domain of the phase data,
  the coefficient of the two trees is the entry and the tree input is well formed.
* `recordTreeEncoding_correct`: `TreeEncoding.Correct`, `recordTreeEncoding_valid`: `PhaseTreesValid`, when every
  input is in the domain.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Phase (PTree physTreeCoefficient PhysTreeValid)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The ring maps of the two sides: `ι` for `u`, `conj′ ∘ ι ∘ conj` for `v`. -/
def treeRing (P : PhaseRecipe R laws) : Bool → L.K →+* P.L'.K
  | false => P.ι
  | true => P.conj'.comp (P.ι.comp R.conj)

/-- **The two trees of a shaped input.** -/
def rawTrees (x : ShapedInput R) : PTree (PNode R) × PTree (PNode R) :=
  match R.treeOf laws x.tree x.treeLabels, R.cupTreeOf laws x.caps x.capLabels with
  | some A, some B => (R.physRootOf false A.1 A.2, R.physRootOf true B.1 B.2)
  | _, _ => (R.zeroRoot false x.word, R.zeroRoot true x.word)

include laws in
/-- The register dimension is positive. -/
theorem rdim_pos : 0 < R.rdim := by
  rcases Nat.eq_zero_or_pos R.rdim with h | h
  · have e := laws.reading_unit
    have : (∑ i : R.Reg, R.reading i * R.unit i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact absurd i.isLt (by omega)
    rw [this] at e
    exact absurd e zero_ne_one
  · exact h

/-- The recipe conjugation is an involution. -/
theorem conj'_conj' (P : PhaseRecipe R laws) (z : P.L'.K) : P.conj' (P.conj' z) = z := by
  apply P.L'.complexEmbedding.injective
  rw [P.collection.conj_embedding, P.collection.conj_embedding]
  simp

/-- The physical tree of a representing distributed tree is valid on the word. -/
theorem physRootOf_valid (C : R.PhysCodes) (M : ExactFieldPresentation) (f : Bool → L.K →+* M.K)
    (s : Bool) {w : List (Fin R.letters)}
    (U : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (T : DTree (DNode R))
    (ts : List (Option (Fin R.letters))) (hU : R.TreeRep laws U (some (T, ts))) :
    ∃ u, SymPlGH.Evaluation.Odd.Phase.evalTree (R.physAlphabet laws C M f)
        (PTree.preorder (PTree.map C.enc (R.physRootOf s T ts))) = some u ∧
      u.1 = C.encE .root ∧ u.2.1 = R.physRoot :: w.map R.physLetter := by
  obtain ⟨s₀, rfl, hT, _, _, hty, htys, _⟩ := hU
  obtain ⟨p1, p2, p3, -⟩ := R.physRootOf_spec laws C M f (R.rdim_pos laws) s T _ hT hty htys
  exact ⟨_, SymPlGH.Evaluation.Odd.Phase.evalTree_preorder _ _ p1, p2, by
    rw [p3, R.filterMap_slotTypes]⟩

/-- The zero root is a valid physical tree over the root and the letters. -/
theorem zeroRoot_valid (C : R.PhysCodes) (M : ExactFieldPresentation) (f : Bool → L.K →+* M.K)
    (s : Bool) (w : List (Fin R.letters)) :
    ∃ u, SymPlGH.Evaluation.Odd.Phase.evalTree (R.physAlphabet laws C M f)
        (PTree.preorder (PTree.map C.enc (R.zeroRoot s w))) = some u ∧
      u.1 = C.encE .root ∧ u.2.1 = R.physRoot :: w.map R.physLetter := by
  obtain ⟨p1, p2, p3, -⟩ := R.zeroRoot_spec laws C M f s w
  exact ⟨_, SymPlGH.Evaluation.Odd.Phase.evalTree_preorder _ _ p1, p2, p3⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
