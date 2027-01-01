module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSubCodeOf
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellLetterCodes
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# A sub-code of a code of the cell (Lemma 15.17)

Lemma 15.17 (the opening of a code is the sum over the position pairs of its transported
lifts: one copy), Lemma 15.17.

A code of the cell (`CellSortCode`) is realized on the range of its projection in the coordinates of its word at the
pin tuples. Given an isometry `D` from `Fin k` into that range (`CellSortCode.DiagData`), with the product and the
unit of the code read through `D` and rescaled by `κ`, `κ⁻¹` special dagger Frobenius with identity `1`, the passages
of the word through the letters and the passages of the outer codes keeping `D Dᴴ`, and the opened range
`emb D Dᴴ embᴴ` a member natural for the outer codes, the sub-code on `D` is a new code given at its left letters
(`CellSortCode.diagLeft`): `D` is read in the coordinates of the range (`rangeIsoᴴ D`) and the sub-code is the one of
`SubCodeData.ofCompressed`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  Word
open scoped Kronecker

/-! ### A projection kept by a passage is kept by its reading in coordinates of a range -/

section Keep

variable {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H] {n k : ℕ}

/-- **A passage keeping `D Dᴴ` keeps it in coordinates `w` of a range containing `D`**: for `w wᴴ = P`, `P D = D`
and `T (D Dᴴ ⊗ 1) = (1 ⊗ D Dᴴ) T`, the reading `(1 ⊗ wᴴ) T (w ⊗ 1)` keeps `(wᴴ D) (wᴴ D)ᴴ`. -/
theorem compress_keep (w : Matrix H (Fin n) ℂ) (D : Matrix H (Fin k) ℂ) (P : Matrix H H ℂ) (hw : w * wᴴ = P)
    (hPD : P * D = D) (T : Matrix (Y × H) (H × Y) ℂ)
    (hT : T * ((D * Dᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (D * Dᴴ)) * T) :
    MatrixPassNatural (((1 : Matrix Y Y ℂ) ⊗ₖ wᴴ) * T * (w ⊗ₖ (1 : Matrix Y Y ℂ)))
      (((1 : Matrix Y Y ℂ) ⊗ₖ wᴴ) * T * (w ⊗ₖ (1 : Matrix Y Y ℂ))) ((wᴴ * D) * (wᴴ * D)ᴴ) := by
  have hwD : w * (wᴴ * D) = D := by rw [← Matrix.mul_assoc, hw, hPD]
  have a : (wᴴ * D)ᴴ = Dᴴ * w := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hDw : Dᴴ * w * wᴴ = Dᴴ := by
    have e := congrArg conjTranspose hwD
    rwa [conjTranspose_mul, a] at e
  have l : ((1 : Matrix Y Y ℂ) ⊗ₖ wᴴ) * T * (w ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (((wᴴ * D) * (wᴴ * D)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (wᴴ * (D * Dᴴ))) * T * (w ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    have s1 : (w * ((wᴴ * D) * (wᴴ * D)ᴴ)) ⊗ₖ (1 : Matrix Y Y ℂ) =
        ((D * Dᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (w ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc w, hwD, a, Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (w ⊗ₖ (1 : Matrix Y Y ℂ)), ← Matrix.mul_kronecker_mul, Matrix.mul_one, s1,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ T, hT, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have r : ((1 : Matrix Y Y ℂ) ⊗ₖ ((wᴴ * D) * (wᴴ * D)ᴴ)) *
        (((1 : Matrix Y Y ℂ) ⊗ₖ wᴴ) * T * (w ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (wᴴ * (D * Dᴴ))) * T * (w ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    have s2 : (wᴴ * D) * (wᴴ * D)ᴴ * wᴴ = wᴴ * (D * Dᴴ) := by
      rw [a, Matrix.mul_assoc, Matrix.mul_assoc, hDw, ← Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, s2]
  unfold MatrixPassNatural
  rw [l, r]

end Keep

/-! ### The data of a sub-code on an isometry into a range -/

/-- **The data of a sub-code on an isometry into the range of a code** (Lemma 15.17), in matrix coordinates: an
isometry `Dm` from `Fin k` into the range of the projection `P`, with algebraic entries; the product `m` and the unit
`η` read through `Dm` and rescaled by `κ` (with `InField κ`) and `κ⁻¹` special dagger Frobenius with identity `1`; the
passages `T b` through the letters and the adjoint passages `M o` of the outer codes keep `Dm Dmᴴ`; and the opened
range `emb Dm Dmᴴ embᴴ` satisfies `Mem` (a member) and `Nat` (natural for the outer codes). -/
structure DiagDataOn {H O : Type} [Fintype H] [DecidableEq H] [Fintype O] {q k : ℕ} {Xo : Bool → Type}
    [∀ o, Fintype (Xo o)] [∀ o, DecidableEq (Xo o)] (P : Matrix H H ℂ) (m : Matrix H (H × H) ℂ)
    (η : Matrix H Unit ℂ) (T : Bool → Matrix (Fin q × H) (H × Fin q) ℂ)
    (M : (o : Bool) → Matrix (Xo o × H) (H × Xo o) ℂ) (emb : Matrix O H ℂ) (InField : ℂ → Prop)
    (Mem Nat : Matrix O O ℂ → Prop) where
  Dm : Matrix H (Fin k) ℂ
  Dm_iso : Dmᴴ * Dm = 1
  Dm_algebraic : ∀ i a, IsAlgebraic ℚ (Dm i a)
  hPD : P * Dm = Dm
  κ : ℂ
  κ_field : InField κ
  frob : SpecialDaggerFrobeniusMatrix (κ • (Dmᴴ * m * (Dm ⊗ₖ Dm))) (κ⁻¹ • (Dmᴴ * η)) 1
  passKeep : ∀ b, T b * ((Dm * Dmᴴ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Dm * Dmᴴ)) * T b
  mixKeep : ∀ o, M o * ((Dm * Dmᴴ) ⊗ₖ (1 : Matrix (Xo o) (Xo o) ℂ)) = ((1 : Matrix (Xo o) (Xo o) ℂ) ⊗ₖ (Dm * Dmᴴ)) * M o
  full : Mem (emb * (Dm * Dmᴴ) * embᴴ)
  oldQ : Nat (emb * (Dm * Dmᴴ) * embᴴ)

/-! ### The sub-code of a code of the cell on an isometry into its range -/

namespace RNatCell

open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (k : ℕ)

/-- **The data of a sub-code of a code of the cell** (Lemma 15.17): `DiagDataOn` at the projection, product and
unit of the code at the pin tuples, the half-passages of its word through the letters, the adjoint passages of the
outer codes through its opened word, membership in the bank of the opened word and naturality for the outer codes. -/
abbrev CellDiagData : Type :=
  DiagDataOn (q := q) (k := k) (Xo := S.outer.X) K.code.P K.code.m K.code.η (letterTc Y K Pw)
    (fun o => (oldMix S K.code (keptWord Y U) K.emb o)ᴴ) K.emb
    (fun z => ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = z)
    (fun N => N ∈ (Lp).currentCodeMapBank
      (shores (openedKeptWord D period (keptWord Y U))) (shores (openedKeptWord D period (keptWord Y U)))
      (currents (openedKeptWord D period (keptWord Y U))) (currents (openedKeptWord D period (keptWord Y U)))
      (openedKeptChart S (keptWord Y U)) (openedKeptChart S (keptWord Y U)))
    (fun N => Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U)) N)

variable {Y K Pw k}

namespace CellDiagData

variable (Dd : CellDiagData Y K Pw k)

/-- The isometry in the coordinates of the range of the code. -/
def v : Matrix (Fin K.code.P.rank) (Fin k) ℂ := K.rangeIsoᴴ * Dd.Dm

/-- The range isometry followed by the sub-code inclusion is `Dm`. -/
theorem w_v : K.rangeIso * Dd.v = Dd.Dm := by
  rw [v, ← Matrix.mul_assoc, K.rangeIso_range, Dd.hPD]

/-- `vᴴ` times the adjoint range isometry is `Dmᴴ`. -/
theorem v_adj_w : Dd.vᴴ * K.rangeIsoᴴ = Dd.Dmᴴ := by
  have e := congrArg conjTranspose Dd.w_v
  rwa [conjTranspose_mul] at e

/-- The sub-code inclusion is an isometry. -/
theorem v_iso : Dd.vᴴ * Dd.v = 1 := by
  have e : Dd.vᴴ * Dd.v = Dd.vᴴ * K.rangeIsoᴴ * Dd.Dm := by rw [Matrix.mul_assoc, v]
  rw [e, Dd.v_adj_w, Dd.Dm_iso]

/-- The entries of the sub-code inclusion are algebraic. -/
theorem v_algebraic : ∀ i a, IsAlgebraic ℚ (Dd.v i a) :=
  AlgEntries.mul (AlgEntries.conjTranspose K.rangeIso_algebraic) Dd.Dm_algebraic

/-- The opened range of the sub-code is `emb Dm Dmᴴ embᴴ`. -/
theorem embR_range : K.emb * K.rangeIso * (Dd.v * Dd.vᴴ) * (K.emb * K.rangeIso)ᴴ =
    K.emb * (Dd.Dm * Dd.Dmᴴ) * K.embᴴ := by
  have e : K.emb * K.rangeIso * Dd.v = K.emb * Dd.Dm := by
    rw [Matrix.mul_assoc, Dd.w_v]
  have e' : Dd.vᴴ * (K.emb * K.rangeIso)ᴴ = Dd.Dmᴴ * K.embᴴ := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Dd.v_adj_w]
  rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, e', ← Matrix.mul_assoc, Matrix.mul_assoc K.emb Dd.Dm]

/-- The product of the code read through `v` in the coordinates of the range is the one read through `Dm`. -/
theorem v_mul : Dd.vᴴ * (K.rangeIsoᴴ * K.code.m * (K.rangeIso ⊗ₖ K.rangeIso)) * (Dd.v ⊗ₖ Dd.v) =
    Dd.Dmᴴ * K.code.m * (Dd.Dm ⊗ₖ Dd.Dm) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Dd.v_adj_w, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Dd.w_v]

/-- The unit of the code read through `v` in the coordinates of the range is the one read through `Dm`. -/
theorem v_unit : Dd.vᴴ * (K.rangeIsoᴴ * K.code.η) = Dd.Dmᴴ * K.code.η := by
  rw [← Matrix.mul_assoc, Dd.v_adj_w]

/-- The adjoint passage of an outer code through the code on its range is the one through the code read in the
coordinates of the range. -/
theorem oldMix_range_adj (o : Bool) :
    (oldMix S K.codeR (keptWord Y U) K.embR o)ᴴ =
      ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ K.rangeIsoᴴ) * (oldMix S K.code (keptWord Y U) K.emb o)ᴴ *
        (K.rangeIso ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)) := by
  show (((K.emb * K.rangeIso) ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ))ᴴ * oldCable S o (keptWord Y U) *
    ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ (K.emb * K.rangeIso)))ᴴ = _
  unfold oldMix
  have r : (K.emb * K.rangeIso) ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) =
      (K.emb ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)) *
        (K.rangeIso ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have l : (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ (K.emb * K.rangeIso) =
      ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ K.emb) *
        ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ K.rangeIso) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [r, l]
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

end CellDiagData

variable (Y K Pw) in
/-- **The sub-code of a code of the cell on an isometry into its range is a new code given at its left letters**
(Lemma 15.17), at a period above `2`. -/
def cellDiagLeftCode (hper : 2 < period) (Hd : CellLetterData Y K Pw) (Dd : CellDiagData Y K Pw k) :
    LeftOpenedCode S :=
  (cellLeftOpenedCode Y K Pw hper Hd).subCode
    (SubCodeData.ofCompressed (cellLeftOpenedCode Y K Pw hper Hd)
      (Dd.κ • (Dd.Dmᴴ * K.code.m * (Dd.Dm ⊗ₖ Dd.Dm))) (Dd.κ⁻¹ • (Dd.Dmᴴ * K.code.η)) Dd.frob Dd.κ Dd.κ_field
      Dd.v Dd.v_iso Dd.v_algebraic (by rw [← Dd.v_mul]; rfl) (by rw [← Dd.v_unit]; rfl)
      (Matrix.one_mul _)
      (fun g => compress_keep K.rangeIso Dd.Dm K.code.P K.rangeIso_range Dd.hPD _ (Dd.passKeep _))
      (fun o => by
        have e := compress_keep K.rangeIso Dd.Dm K.code.P K.rangeIso_range Dd.hPD _ (Dd.mixKeep o)
        rw [← CellDiagData.oldMix_range_adj (K := K) o] at e
        exact e)
      (by
        have h := Dd.full
        rw [← Dd.embR_range] at h
        exact h)
      (by
        have h := Dd.oldQ
        rw [← Dd.embR_range] at h
        exact h))

/-- **The sub-code of a code of the cell given at its left letters** (Lemma 15.17): `cellDiagLeftCode` at the code,
its passages and its letter data. -/
def CellSortCode.diagLeft (c : CellSortCode Y) (hper : 2 < period) {k : ℕ} (Dd : CellDiagData Y c.K c.Pw k) :
    LeftOpenedCode S :=
  cellDiagLeftCode Y c.K c.Pw hper c.Hd Dd

end RNatCell

end SymPlGH.Evaluation.Odd.Record
