module

public import SymPlGH.Evaluation.Odd.Record.HeightMat
public import SymPlGH.Evaluation.Odd.Record.JoinSemantic
public import SymPlGH.Evaluation.Odd.Record.Wire.WireKeys

/-!
# Coordinate bounds of the keys of an interval, level by level

See Section 15.

The keys of the tree of intervals split at every join through a bounded window
(`chainComp_split_of_entries`: the entries of a key of `u₁ u₂` are `∑_n A_n((r, a), (r₁, a')) β_n(b, b')`). So all
keys of an interval of `ℓ` letters carry one coordinate bound, a function of `ℓ` alone (`KeyBounded`): the denominator
`keyDen D₀ ℓ = D₀^ℓ · c^(ℓ-1)` and the numerator bound `keyNum B₀ T ℓ = B₀^ℓ (T · dim² · b)^(ℓ-1)`, `(D₀, B₀)` the bound
of the keys of one letter, `T` the size of the windows, `(c, b)` the bound of the structure constants of the record
field. The denominators are exact, so sums of products of keys of one interval keep one denominator.

* `keyBounded_of_entries`: a split through a window of size at most `T` into keys of the two parts gives a key of
  the join;
* `keyBounded_leaf`, `keyBounded_of_lineKron`;
* `matBound_chainComp`, `matBound_chainOn`: chain composites;
* `card_wordIdx_le`: the coordinates of a word of `ℓ` letters number at most `dmax^ℓ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Height

open SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

variable (L : ExactFieldPresentation)

/-- **The denominator of the keys of an interval of `ℓ` letters.** -/
def keyDen (D₀ ℓ : ℕ) : ℕ := D₀ ^ ℓ * sDen (recPres L) ^ (ℓ - 1)

/-- **The numerator bound of the keys of an interval of `ℓ` letters.** -/
def keyNum (B₀ T ℓ : ℕ) : ℕ :=
  B₀ ^ ℓ * (T * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L)) ^ (ℓ - 1)

variable {L}

/-- **A key of level `ℓ`**: the coordinate bound `(keyDen D₀ ℓ, keyNum B₀ T ℓ)` of all its entries. -/
def KeyBounded (D₀ B₀ T ℓ : ℕ) {m n : Type} (X : Matrix m n L.K) : Prop :=
  MatBound (recPres L) (keyDen L D₀ ℓ) (keyNum L B₀ T ℓ) X

/-- The key denominator is positive. -/
theorem keyDen_pos {D₀ : ℕ} (hD₀ : 0 < D₀) (ℓ : ℕ) : 0 < keyDen L D₀ ℓ :=
  Nat.mul_pos (Nat.pow_pos hD₀) (Nat.pow_pos (sDen_pos _))

/-- The key denominators of two levels times the structure denominator are the key denominator of the summed level. -/
theorem keyDen_add {D₀ ℓ₁ ℓ₂ : ℕ} (h₁ : 1 ≤ ℓ₁) (h₂ : 1 ≤ ℓ₂) :
    keyDen L D₀ ℓ₁ * keyDen L D₀ ℓ₂ * sDen (recPres L) = keyDen L D₀ (ℓ₁ + ℓ₂) := by
  obtain ⟨k₁, rfl⟩ : ∃ k, ℓ₁ = k + 1 := ⟨ℓ₁ - 1, by omega⟩
  obtain ⟨k₂, rfl⟩ : ∃ k, ℓ₂ = k + 1 := ⟨ℓ₂ - 1, by omega⟩
  simp only [keyDen, show k₁ + 1 + (k₂ + 1) - 1 = k₁ + k₂ + 1 by omega, Nat.add_sub_cancel]
  ring

/-- The key numerator bounds of two levels, multiplied with the dimensions, the structure numerator and a count at
most `T`, are at most the key numerator bound of the summed level. -/
theorem keyNum_add {B₀ T ℓ₁ ℓ₂ c : ℕ} (h₁ : 1 ≤ ℓ₁) (h₂ : 1 ≤ ℓ₂) (hc : c ≤ T) :
    c * ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T ℓ₁ * keyNum L B₀ T ℓ₂ *
      sNum (recPres L)) ≤ keyNum L B₀ T (ℓ₁ + ℓ₂) := by
  obtain ⟨k₁, rfl⟩ : ∃ k, ℓ₁ = k + 1 := ⟨ℓ₁ - 1, by omega⟩
  obtain ⟨k₂, rfl⟩ : ∃ k, ℓ₂ = k + 1 := ⟨ℓ₂ - 1, by omega⟩
  simp only [keyNum, show k₁ + 1 + (k₂ + 1) - 1 = k₁ + k₂ + 1 by omega, Nat.add_sub_cancel]
  set X := T * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L)
  have hX : c * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) ≤ X :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  calc c * ((recPres L).dimension * (recPres L).dimension * (B₀ ^ (k₁ + 1) * X ^ k₁) * (B₀ ^ (k₂ + 1) * X ^ k₂) *
        sNum (recPres L))
      = (c * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L)) *
          (B₀ ^ (k₁ + 1 + (k₂ + 1)) * X ^ (k₁ + k₂)) := by ring
    _ ≤ X * (B₀ ^ (k₁ + 1 + (k₂ + 1)) * X ^ (k₁ + k₂)) := Nat.mul_le_mul_right _ hX
    _ = B₀ ^ (k₁ + 1 + (k₂ + 1)) * X ^ (k₁ + k₂ + 1) := by ring

/-- **The keys of one letter** have level `1`. -/
theorem keyBounded_leaf {D₀ B₀ T : ℕ} {m n : Type} {X : Matrix m n L.K} (h : MatBound (recPres L) D₀ B₀ X) :
    KeyBounded D₀ B₀ T 1 X := by
  simpa [KeyBounded, keyDen, keyNum] using h

variable {R : RecordDatum L}

/-- **A chain composite of two bounded maps.** -/
theorem matBound_chainComp {w₁ w₂ : List (Fin R.letters)} {D₁ B₁ D₂ B₂ : ℕ}
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K}
    {X₂ : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K}
    (h₁ : MatBound (recPres L) D₁ B₁ X₁) (h₂ : MatBound (recPres L) D₂ B₂ X₂) :
    MatBound (recPres L) (D₁ * D₂ * sDen (recPres L))
      (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ * sNum (recPres L)))
      (R.chainComp X₁ X₂) := by
  have hpos : 0 < D₁ * D₂ * sDen (recPres L) := Nat.mul_pos (Nat.mul_pos h₁.1 h₂.1) (sDen_pos _)
  refine ⟨hpos, fun p q => ?_⟩
  simp only [RecordDatum.chainComp, Matrix.of_apply]
  have hs := Presentation.CoordinateBound.finset_sum (recPres L) (Finset.univ : Finset R.Reg)
    (fun t => X₁ (p.1, (appendEquiv R.letterDim w₁ w₂ p.2).1) (t, ()) * X₂ (t, (appendEquiv R.letterDim w₁ w₂ p.2).2) q)
    _ _ hpos (fun t _ => (h₁.2 _ _).mul (recPres L) (h₂.2 _ _))
  simpa only [Finset.card_univ] using hs

/-- **The coordinates of a word of `ℓ` letters number at most `dmax^ℓ`.** -/
theorem card_wordIdx_le {n : ℕ} (dim : Fin n → ℕ) {dmax : ℕ} (hd : ∀ a, dim a ≤ dmax) :
    ∀ w : List (Fin n), Fintype.card (WordIdx dim w) ≤ dmax ^ w.length
  | [] => by simp [WordIdx]
  | a :: w => by
    have ih := card_wordIdx_le dim hd w
    change Fintype.card (Fin (dim a) × WordIdx dim w) ≤ dmax ^ (w.length + 1)
    rw [Fintype.card_prod, Fintype.card_fin, pow_succ, mul_comm]
    exact Nat.mul_le_mul ih (hd a)

end SymPlGH.Evaluation.Odd.Record.Height

namespace SymPlGH.Evaluation.Odd.Record.VerificationData
open VerShared (chainOn)

open SymPlGH.Evaluation.Odd.Record.Height
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

end SymPlGH.Evaluation.Odd.Record.VerificationData

namespace SymPlGH.Evaluation.Odd.Record.VerShared

open SymPlGH.Evaluation.Odd.Record.Height
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- **A chain composite read on the word of `A ++ B` is bounded as the chain composite.** -/
theorem matBound_chainOn (A B : List (Fin V.pieces)) {D₁ B₁ D₂ B₂ : ℕ}
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K}
    {X₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K}
    (h₁ : MatBound (recPres L) D₁ B₁ X₁) (h₂ : MatBound (recPres L) D₂ B₂ X₂) :
    MatBound (recPres L) (D₁ * D₂ * sDen (recPres L))
      (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ * sNum (recPres L)))
      (chainOn A B X₁ X₂) :=
  (matBound_chainComp h₁ h₂).submatrix _ _

end SymPlGH.Evaluation.Odd.Record.VerShared

namespace SymPlGH.Evaluation.Odd.Record.VerificationData

open VerShared (chainOn)
open SymPlGH.Evaluation.Odd.Record.Height
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

end SymPlGH.Evaluation.Odd.Record.VerificationData
