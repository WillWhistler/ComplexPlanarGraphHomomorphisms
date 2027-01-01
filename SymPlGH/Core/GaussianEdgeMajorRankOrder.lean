module

public import SymPlGH.Algorithm.Pfaffian.BlockExpansion
public import SymPlGH.Core.KoszulModeExpansion

/-!
# Cross-wire comparison in an edge-major physical mode order

Give each wire a consecutive block of mode indices. A physical
endpoint index interleaves left and right endpoints inside each mode
pair. For letters on distinct wires, its order agrees with the public
paired-dart rank regardless of mode or shore. The remaining rank
comparison is entirely within one wire.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Algorithm.Pfaffian

/-- Numeric physical rank of one mode endpoint: left then right inside
each wire-mode pair. -/
def edgeMajorPhysicalRank
    {e : ℕ} (offset : Fin e → ℕ)
    (edge : Fin e) (mode : ℕ) (right : Bool) : ℕ :=
  2 * (offset edge + mode) + if right then 1 else 0

/-- Numeric public rank of a whole state letter: right before left
inside each wire. -/
def publicPairedEdgeRank
    {e : ℕ} (edge : Fin e) (right : Bool) : ℕ :=
  2 * edge.val + if right then 0 else 1

/-- A canonical prefix offset calculated from all earlier wire widths. -/
def edgeBlockPrefixOffset
    {e : ℕ} (width : Fin e → ℕ) (edge : Fin e) : ℕ :=
  ∑ i : Fin e, if i < edge then width i else 0

/-- The filter-based prefix offset is the same prefix sum used by
Mathlib's finite dependent-sum mode order. -/
theorem edgeBlockPrefixOffset_eq_finPrefix
    {e : ℕ} (width : Fin e → ℕ) (edge : Fin e) :
    edgeBlockPrefixOffset width edge =
      ∑ i : Fin edge.val,
        width (Fin.castLE edge.isLt.le i) := by
  let E : Fin edge.val ≃
      {i : Fin e // i.val < edge.val} := {
    toFun := fun i => ⟨Fin.castLE edge.isLt.le i, i.isLt⟩
    invFun := fun i => ⟨i.val.val, i.property⟩
    left_inv := by intro i; apply Fin.ext; rfl
    right_inv := by intro i; apply Subtype.ext; apply Fin.ext; rfl }
  calc
    edgeBlockPrefixOffset width edge =
        ∑ i : Fin e with i.val < edge.val, width i := by
      change (∑ i : Fin e,
          if i.val < edge.val then width i else 0) = _
      rw [Finset.sum_filter]
    _ = ∑ i : {i : Fin e // i.val < edge.val},
          width i.val := by
      exact Finset.sum_subtype _ (by simp) _
    _ = ∑ i : Fin edge.val,
          width (Fin.castLE edge.isLt.le i) := by
      symm
      apply Fintype.sum_equiv E
      intro i
      rfl

/-- Mathlib's canonical finite-sigma rank is exactly the numeric
prefix offset plus the mode number. -/
theorem finSigmaFinEquiv_val_eq_edgeBlockPrefixOffset
    {e : ℕ} (width : Fin e → ℕ)
    (edge : Fin e) (mode : Fin (width edge)) :
    (finSigmaFinEquiv (⟨edge, mode⟩ :
      Σ i : Fin e, Fin (width i))).val =
        edgeBlockPrefixOffset width edge + mode.val := by
  rw [finSigmaFinEquiv_apply,
    edgeBlockPrefixOffset_eq_finPrefix]

/-- The block of an earlier edge ends before the block of a later edge starts. -/
theorem edgeBlockPrefixOffset_separated
    {e : ℕ} (width : Fin e → ℕ)
    (a b : Fin e) (hab : a < b) :
    edgeBlockPrefixOffset width a + width a ≤
      edgeBlockPrefixOffset width b := by
  have hsingle :
      (∑ i : Fin e, if i = a then width i else 0) = width a := by
    simp
  calc
    edgeBlockPrefixOffset width a + width a =
        ∑ i : Fin e,
          ((if i < a then width i else 0) +
            (if i = a then width i else 0)) := by
      rw [Finset.sum_add_distrib]
      simp only [edgeBlockPrefixOffset, hsingle]
    _ ≤ ∑ i : Fin e, if i < b then width i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hia : i < a
      · have hib : i < b := lt_trans hia hab
        simp [hia, hib, ne_of_lt hia]
      · by_cases hieq : i = a
        · subst i
          simp [hab]
        · by_cases hib : i < b <;> simp [hia, hieq, hib]
    _ = edgeBlockPrefixOffset width b := rfl

/-- Every endpoint of an earlier wire precedes every endpoint of a
later wire when the supplied mode blocks are separated. -/
theorem edgeMajorPhysicalRank_lt_of_edge_lt
    {e : ℕ} (width offset : Fin e → ℕ)
    (hsep : ∀ a b : Fin e, a < b →
      offset a + width a ≤ offset b)
    (a b : Fin e) (ha : a < b)
    (modeA modeB : ℕ)
    (hmodeA : modeA < width a)
    (rightA rightB : Bool) :
    edgeMajorPhysicalRank offset a modeA rightA <
      edgeMajorPhysicalRank offset b modeB rightB := by
  have hblock := hsep a b ha
  cases rightA <;> cases rightB <;>
    simp only [edgeMajorPhysicalRank, Bool.false_eq_true,
      ↓reduceIte] <;> omega

/-- On distinct wires, physical mode ranks and public state ranks
have the same comparison, under the explicit edge-block separation
hypothesis. -/
theorem edgeMajorPhysicalRank_gt_iff_publicPairedEdgeRank_gt
    {e : ℕ} (width offset : Fin e → ℕ)
    (hsep : ∀ a b : Fin e, a < b →
      offset a + width a ≤ offset b)
    (a b : Fin e) (hne : a ≠ b)
    (modeA modeB : ℕ)
    (hmodeA : modeA < width a)
    (hmodeB : modeB < width b)
    (rightA rightB : Bool) :
    (edgeMajorPhysicalRank offset a modeA rightA >
      edgeMajorPhysicalRank offset b modeB rightB) ↔
    (publicPairedEdgeRank a rightA >
      publicPairedEdgeRank b rightB) := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hphysical := edgeMajorPhysicalRank_lt_of_edge_lt
      width offset hsep a b hab modeA modeB hmodeA rightA rightB
    cases rightA <;> cases rightB <;>
      simp [publicPairedEdgeRank, Nat.not_lt.mpr (Nat.le_of_lt hphysical)] <;>
      omega
  · have hphysical := edgeMajorPhysicalRank_lt_of_edge_lt
      width offset hsep b a hba modeB modeA hmodeB rightB rightA
    cases rightA <;> cases rightB <;>
      simp [publicPairedEdgeRank, hphysical] <;>
      omega

/-- The canonical prefix offsets satisfy the cross-wire comparison
without an additional separation certificate. -/
theorem edgeMajorPrefixRank_gt_iff_publicPairedEdgeRank_gt
    {e : ℕ} (width : Fin e → ℕ)
    (a b : Fin e) (hne : a ≠ b)
    (modeA modeB : ℕ)
    (hmodeA : modeA < width a)
    (hmodeB : modeB < width b)
    (rightA rightB : Bool) :
    (edgeMajorPhysicalRank (edgeBlockPrefixOffset width)
        a modeA rightA >
      edgeMajorPhysicalRank (edgeBlockPrefixOffset width)
        b modeB rightB) ↔
    (publicPairedEdgeRank a rightA >
      publicPairedEdgeRank b rightB) :=
  edgeMajorPhysicalRank_gt_iff_publicPairedEdgeRank_gt
    width (edgeBlockPrefixOffset width)
    (fun x y hxy => edgeBlockPrefixOffset_separated width x y hxy)
    a b hne modeA modeB hmodeA hmodeB rightA rightB

end SymPlGH.Core.Gaussian
