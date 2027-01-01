module

public import SymPlGH.Evaluation.Odd.Structure.ChargedNormal
public import SymPlGH.Evaluation.Odd.Structure.SupportPairCharts
/-!
# Theorem 15.11 at a support pair, on both shores

Theorem 15.11, with the exchange of the two shores (Section 15): the statement for `O_L` and the mirror steps,
read with the chart of the left shore.

`ComplexEntrance C N` collects, for a class numbering `C` of a core `H` on a mask, the three
conclusions of Theorem 15.11 that concern the charged passage of the relative code of the mask:

* (c) every block of the charged passage is normal and the Gram projections form a magic array;
* (d) the source square `M^L[n] H^(∘n) = H^(∘n) M^R[n]` at every power `n`, and the period seam
  at `N` on both shores;
* (a) the copied point of the code is transparent through its neutral passage.

`RaisedMaskData.complexEntrance` proves it from the raised mask data. At a support pair of a
cyclic datum, `OddSupportPair.complexEntrance_of_cyclic` gives it on the right shore for the
S-form chart and on the left shore for the T-form chart (the chart of `Hᵀ`, by the shore
exchange of Section 15), both at the entry period.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {q : ℕ}

/-- The conclusions of Theorem 15.11 for the code of a mask `S` with class numbering `C`
of the core `H`, at the period `N`. -/
structure ComplexEntrance {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
    (C : MaskedHadamardClassNumbering H S) (N : ℕ) : Prop where
  /-- Theorem 15.11: the blocks `M_yx` are normal. -/
  normal : ∀ a b, (carrierCodePassageBlock C.chargedPassage a b)ᴴ *
      carrierCodePassageBlock C.chargedPassage a b =
    carrierCodePassageBlock C.chargedPassage a b * (carrierCodePassageBlock C.chargedPassage a b)ᴴ
  /-- Theorem 15.11: the Gram projections `M_yx^* M_yx` form a magic array. -/
  magic : CheckerboardBlockProjections
    (carrierSupportPassage (carrierCodePassageBlock C.chargedPassage))
  /-- Theorem 15.11: the source square at every power. -/
  source : ∀ n : ℕ,
    carrierPowerPassage (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H)
        C.chargedPassage) n *
        ((1 : Matrix (Fin (Fintype.card (Fin q) / S.card)) (Fin (Fintype.card (Fin q) / S.card)) ℂ) ⊗ₖ
          Matrix.map H (· ^ n)) =
      (Matrix.map H (· ^ n) ⊗ₖ
        (1 : Matrix (Fin (Fintype.card (Fin q) / S.card)) (Fin (Fintype.card (Fin q) / S.card)) ℂ)) *
        carrierPowerPassage C.chargedPassage n
  /-- Theorem 15.11: the period seam on the shore of the mask. -/
  seam : carrierPowerPassage C.chargedPassage N = carrierPowerPassage C.chargedPassage 0
  /-- Theorem 15.11: the period seam on the opposite shore, after the source. -/
  seamSource : carrierPowerPassage (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H)
      C.chargedPassage) N =
    carrierPowerPassage (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H)
      C.chargedPassage) 0
  /-- Theorem 15.11: the copied point is transparent through the neutral passage. -/
  transparent : ∀ j, passageBlock C.neutralPassage j C.referenceClass =
    if j = C.referenceClass then 1 else 0

namespace RaisedMaskData

variable {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)} (X : RaisedMaskData R S)

/-- **(Section 15)** from the raised mask data. -/
theorem complexEntrance
    (C : MaskedHadamardClassNumbering (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b)) S)
    (F : MaskedDoubleHadamardForm C) : ComplexEntrance C X.N := by
  obtain ⟨normal, magic⟩ := X.chargedBlocks_normal_magic C F
  obtain ⟨source, seam, seamSource⟩ := X.chargedBlocks_source_period C F
  exact ⟨normal, magic, source, seam, seamSource, X.neutralPassage_transparent C F⟩

end RaisedMaskData

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- Both raised mask data of a support pair at a period `N` of the core, with that period. -/
theorem OddSupportPair.exists_raisedMaskData (pair : OddSupportPair R)
    (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (torsion : ∀ x y, P.block x y ^ N = 1) (hadamard : (core P).IsHadamard)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite) :
    (∃ X : RaisedMaskData R pair.rightSupport, X.N = N) ∧
      ∃ X : RaisedMaskData R.transpose pair.leftSupport, X.N = N := by
  let embed := P.field.complexEmbedding
  have rightResources := pair.right.flatSupportResources_of_finiteRawType (finite 1 _)
  obtain ⟨rightMask⟩ := pair.right.nonempty_rightMask rightResources
  have finiteSwap {n : ℕ} (word : Fin n → Bool) :
      (ResidueBoundaryGadget.rays R.transpose word).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose R (fun i => !word i) word
      (fun i => (Bool.not_not (word i)).symm) (finite n _)
  let left := pair.left.swapShores
  have leftResources := left.flatSupportResources_of_finiteRawType (finiteSwap _)
  obtain ⟨leftMask⟩ := left.nonempty_rightMask leftResources
  exact ⟨⟨⟨pair.right.rightMaskTable, rightMask, pair.right.rightMaskTable_read embed,
    pair.right.rightSupport_nonempty, N, positive, leftDivides, rightDivides, torsion, hadamard,
    fun word => finite _ word⟩, rfl⟩, ⟨⟨left.rightMaskTable, leftMask, left.rightMaskTable_read embed,
    left.rightSupport_nonempty, N, positive, rightDivides, leftDivides, fun x y => torsion y x,
    hadamard.transpose, fun word => finiteSwap word⟩, rfl⟩⟩

variable {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}

/-- **(Section 15) at a support pair of a cyclic datum, on both shores.** For the S-form
chart (right shore, mask `S`) and the T-form chart (left shore, mask `T`, the chart of `Hᵀ`) of
Corollary 15.10, the conclusions of Theorem 15.11 hold at the entry period. -/
theorem OddSupportPair.complexEntrance_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    ComplexEntrance charts.right period ∧ ComplexEntrance charts.left period := by
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ := pair.exists_raisedMaskData period C.entryPositive
    (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) C.entryPeriodic (C.local_isHadamard positive)
    (fun n word => C.finite_markedRays_of_rawType finite word)
  refine ⟨?_, ?_⟩
  · have h := X.complexEntrance charts.right charts.rightForm
    rwa [hX] at h
  · have h := Y.complexEntrance charts.left charts.leftForm
    rwa [hY] at h

end SymPlGH.Evaluation.Odd
