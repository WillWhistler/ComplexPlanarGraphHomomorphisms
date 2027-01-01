module

public import SymPlGH.Paper.Section15CoarsePassageDegrees
public import SymPlGH.Evaluation.Odd.Structure.OuterFine

/-!
# Lemma 15.12: the distinguished class passes its own side by the exchange

Let `W` have finite type, with a realisable neutral right mask `1_S` (`RaisedMaskData`), and let
`C` be a class numbering of the mask. The passage `σ^[0]` of the label wire of the coarse classes
of columns through the right leg of degree zero is the power zero of the charged passage
`T = C.chargedPassage` (entries `P_{yx} = M_{yx}^* M_{yx}`). The distinguished class is the
reference class of the numbering, the class of the support `S`.

`distinguished_passes_exchange`: **Lemma 15.12**: `σ^[0] (e_S ⊗ v) = v ⊗ e_S` for every vector `v`
of the leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Paper.CoarsePassage
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

/-- **Lemma 15.12** (the distinguished class passes its own side by the exchange): at finite type,
the passage `σ^[0]` of the coarse classes of columns through the leg of degree zero carries
`e_S ⊗ v` to `v ⊗ e_S` for every vector `v` of the leg, `e_S` being the basis vector of the
distinguished class. -/
theorem distinguished_passes_exchange (X : RaisedMaskData R S)
    (C : MaskedHadamardClassNumbering (entryMatrix P) S) (v : Fin q → ℂ) :
    (carrierPowerPassage C.chargedPassage 0) *ᵥ
        (fun p : CoarseClasses q S × Fin q => (if p.1 = C.referenceClass then 1 else 0) * v p.2) =
      fun p : Fin q × CoarseClasses q S => v p.1 * (if p.2 = C.referenceClass then 1 else 0) := by
  obtain ⟨F⟩ := nonempty_maskedDoubleHadamardForm C X.hadamard
  funext ⟨y, j⟩
  have hb : passageBlock (carrierPowerPassage C.chargedPassage 0) j C.referenceClass =
      if j = C.referenceClass then 1 else 0 := by
    rw [MaskedHadamardClassNumbering.carrierPowerPassage_zero_eq_neutral']
    exact X.neutralPassage_transparent C F j
  have hentry : ∀ x, carrierPowerPassage C.chargedPassage 0 (y, j) (C.referenceClass, x) =
      (if j = C.referenceClass then (1 : Matrix (Fin q) (Fin q) ℂ) else 0) y x :=
    fun x => congrFun (congrFun hb y) x
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single C.referenceClass (fun a _ ha => by simp [ha]) (by simp)]
  simp only [if_true, one_mul, hentry]
  split_ifs with h
  · simp [Matrix.one_apply]
  · simp
