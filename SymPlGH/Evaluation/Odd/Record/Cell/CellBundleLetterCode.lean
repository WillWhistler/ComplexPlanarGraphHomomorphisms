module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSource
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The left-letter fields of a code of the cell (Lemma 15.17)

Lemma 15.17 (the half-passages through `V` and `Vᵛ`), Lemma 15.17 (the passages through `Vᵛ`
are the mates of those through `V`), Section 13 (the passages of a code compressed to its range).

For a code `K` given on a word `U` of the cell (`CellWordCode`) with passages `P` of its word through the letters `W`
and `Wᵛ` (`LetterPasses`), on the range of the code:

* `passWc m`: the half-passage through the left carrier of the kept grade `m` (`W` at grade `1`, `Wᵛ` at `N − 1`),
  the compression of `letterTq` to the coordinates of the range; `passWc_laws`: its passage laws;
* `passAc a`: the half-passage at the opened word through a left letter of charge `±1`; `pass_eqc`: it reads as
  `passWc` through the isometry of the code on its range; `pass_rangec`: it keeps the range of the code;
* `mateWc`: the half-passages at dual grades are mates, when the period exceeds `2`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Generic

variable {Y H O : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]

/-- **A passage read through a unitary keeps the transported range** when the read passage keeps the range. -/
theorem passRange_of_conj {E : Matrix O H ℂ} (hE : E * Eᴴ = 1) (hE' : Eᴴ * E = 1) {A : Matrix (Y × O) (O × Y) ℂ}
    {T : Matrix (Y × H) (H × Y) ℂ} {P : Matrix H H ℂ}
    (hA : ((1 : Matrix Y Y ℂ) ⊗ₖ E)ᴴ * A * (E ⊗ₖ (1 : Matrix Y Y ℂ)) = T)
    (hT : T * (P ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ P) * T) :
    A * ((E * P * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (E * P * Eᴴ)) * A := by
  have u1 : ((1 : Matrix Y Y ℂ) ⊗ₖ E) * ((1 : Matrix Y Y ℂ) ⊗ₖ E)ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hE, one_kronecker_one]
  have u2 : (E ⊗ₖ (1 : Matrix Y Y ℂ)) * (E ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hE, one_kronecker_one]
  have hA' : A = ((1 : Matrix Y Y ℂ) ⊗ₖ E) * T * (E ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    rw [← hA]
    simp only [← Matrix.mul_assoc]
    rw [u1, Matrix.one_mul, Matrix.mul_assoc, u2, Matrix.mul_one]
  have l : (E ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * ((E * P * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (P ⊗ₖ (1 : Matrix Y Y ℂ)) * (E ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, hE']
  have r : ((1 : Matrix Y Y ℂ) ⊗ₖ (E * P * Eᴴ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ E) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ E) * ((1 : Matrix Y Y ℂ) ⊗ₖ P) := by
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hE']
  rw [hA', Matrix.mul_assoc, l, ← Matrix.mul_assoc, Matrix.mul_assoc _ T, hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← r]
  simp only [Matrix.mul_assoc]

/-- **The mate relation in both directions** from one direction. -/
theorem mate_symm {T Td : Matrix (Y × H) (H × Y) ℂ}
    (hm : ∀ y h' h y₁, Td (y, h') (h, y₁) = starRingEnd ℂ (T (y, h) (h', y₁))) (y : Y) (h' h : H) (y₁ : Y) :
    T (y, h') (h, y₁) = starRingEnd ℂ (Td (y, h) (h', y₁)) := by
  rw [hm y h h' y₁, Complex.conj_conj]

end Generic

namespace ResolvedChargedData

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The passage of a code through a letter of the cell is its passage through the left carrier of the charge of the
letter** (Section 15): `W_1` for `W` and `W_(N−1)` for `Wᵛ`, on the coordinates of the carrier. -/
theorem cellWireCarrier_pass_eq (b : Bool) (t : σ) :
    (X.cellWireCarrier R E b).pass t = (W (cond b (-1 : ZMod period) 1).val).pass t := by
  rw [cellWireCarrier_pass, show (FrobCodeFamily.Carrier.unitC F).pass t =
    coordinateCodeExchange (D := (F.code t).H) (X := Unit) from rfl, successiveCarrierPassage_literal_right]
  ext ⟨y, a⟩ ⟨a', y'⟩
  rfl

end ResolvedChargedData

/-- **The left carrier of a kept grade**: `W` (`false`) at the grade `1`, `Wᵛ` (`true`) at the grade `N − 1`. -/
def letterOf {period : ℕ} (m : Charged.KeptGrade period) : Bool := decide (m.1 ≠ 1 % period)

/-- The letter of the dual kept grade is the dual letter, for period above `2`. -/
theorem letterOf_dual {period : ℕ} [NeZero period] (hper : 2 < period) (m : Charged.KeptGrade period) :
    letterOf (Charged.KeptGrade.dual period m) = !letterOf m := by
  have h1 : 1 % period = 1 := Nat.mod_eq_of_lt (by omega)
  unfold letterOf
  rw [Charged.KeptGrade.dual_val]
  rcases m.2 with hm | hm
  · rw [hm, h1, Nat.mod_eq_of_lt (by omega : period - 1 < period)]
    have h2 : period - 1 ≠ 1 := by omega
    simp [h2]
  · rw [hm, show period - (period - 1) = 1 by omega, h1]
    have h2 : period - 1 ≠ 1 := by omega
    simp [h2]

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

/-- The half-passage of the code through the letter `W` or `Wᵛ` on the coordinates of the code. -/
abbrev letterTc (b : Bool) : Matrix (Fin q × K.code.H) (K.code.H × Fin q) ℂ := letterTq Y Pw b

/-- **The half-passage of the code on its range through the left carrier of a kept grade** (for Lemma 15.17). -/
def passWc (m : Charged.KeptGrade period) : Matrix (Fin q × K.codeR.H) (K.codeR.H × Fin q) ℂ :=
  K.code.compressPass K.rangeIso (letterTc Y K Pw (letterOf m))

/-- **The passage laws of the half-passage of the code on its range** (Lemma 15.17): it keeps the projection of the
code, is isometric and coisometric on it, and passes the product and the unit. -/
theorem passWc_laws (m : Charged.KeptGrade period) : FrobPassLaws K.codeR (passWc Y K Pw m) :=
  K.code.compressPass_laws K.rangeIso K.rangeIso_iso K.rangeIso_range
    (letterTq_support Y Pw K.he (letterOf m)) (letterTq_isoOn Y Pw K.he (letterOf m))
    (letterTq_coisoOn Y Pw K.he (letterOf m)) ((letterTq_mul Y Pw K.hmu (letterOf m)).smul K.a)
    ((letterTq_unit Y Pw K.hu (letterOf m)).smul K.b)

/-- **The half-passages of the code on its range at dual grades are mates** (for Lemma 15.17), for a
period above `2`. -/
theorem mateWc (hper : 2 < period) (m : Charged.KeptGrade period) (y₂ : Fin q) (h' h : K.codeR.H) (y : Fin q) :
    passWc Y K Pw (Charged.KeptGrade.dual period m) (y₂, h') (h, y) =
      starRingEnd ℂ (passWc Y K Pw m (y₂, h) (h', y)) := by
  have key := mate_of_cup ((K.code.compressPass_laws K.rangeIso K.rangeIso_iso K.rangeIso_range
      (letterTq_support Y Pw K.he false) (letterTq_isoOn Y Pw K.he false) (letterTq_coisoOn Y Pw K.he false)
      ((letterTq_mul Y Pw K.hmu false).smul K.a) ((letterTq_unit Y Pw K.hu false).smul K.b)).iso)
    (letterTq_compress_cup Y Pw K.he K.rangeIso_iso K.rangeIso_range)
  unfold passWc
  rw [letterOf_dual hper]
  cases hb : letterOf m
  · exact key y₂ h' h y
  · exact mate_symm key y₂ h' h y

/-- **The half-passage at the kept grade of a wire letter is the compression of its half-passage**, for a period
above `2`: `W` at the grade `1`, `Wᵛ` at the grade `N − 1`. -/
theorem passWc_wire (hper : 2 < period) (b : Bool) :
    passWc Y K Pw (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period)) =
      K.code.compressPass K.rangeIso (letterTq Y Pw b) := by
  have h1 : 1 % period = 1 := Nat.mod_eq_of_lt (by omega)
  have hl : letterOf (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period)) = b := by
    cases b
    · simp [letterOf, Charged.KeptGrade.one]
    · have h2 : period - 1 ≠ 1 := by omega
      simp [letterOf, Charged.KeptGrade.last, h1, h2]
  unfold passWc
  rw [hl]

/-- The kept grade of a wire letter is the value of its charge. -/
theorem keptGrade_wire_val (b : Bool) :
    (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period)).1 = (cond b (-1 : ZMod period) 1).val := by
  cases b
  · exact (ZMod.val_one_eq_one_mod period).symm
  · exact (Charged.negOne_val period).symm

/-- **The carrier of a left letter of charge `±1` is the left carrier of its kept grade.** -/
theorem chargedDCarrier_left (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false) :
    chargedDCarrier period S.V S.W a = S.W (Charged.keptGradeOf period (Charged.chargeOf period a) ha).1 := by
  unfold chargedDCarrier chargedCarrier Charged.keptGradeOf
  simp [h]

include Y in
/-- The left carrier of a kept grade is `W_1` at the grade `1` and `W_(N−1)` at the grade `N − 1`. -/
theorem W_keptGrade (m : Charged.KeptGrade period) :
    S.W m.1 = if letterOf m then S.W (period - 1) else S.W 1 := by
  by_cases hm : m.1 = 1 % period
  · have hb : letterOf m = false := by simp [letterOf, hm]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [hm]
    exact (S.W_mod C finite 1).symm
  · have hb : letterOf m = true := by simp [letterOf, hm]
    simp only [hb, ↓reduceIte]
    rw [(keptGrade_ne_one hm).1]

/-- **The half-passage of the code at its opened word through a left letter of charge `±1`**. -/
def passAc (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) :
    Matrix (Fin q × openedIdx S (keptWord Y U)) (openedIdx S (keptWord Y U) × Fin q) ℂ :=
  letterPassA Y Pw (letterOf (Charged.keptGradeOf period (Charged.chargeOf period a) ha)) a

/-- **The half-passage at the opened word through the permutation of the coordinates is the half-passage of the
code.** -/
theorem passAc_conj (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false) :
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ K.emb)ᴴ * passAc Y Pw a ha * (K.emb ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      letterTc Y K Pw (letterOf (Charged.keptGradeOf period (Charged.chargeOf period a) ha)) :=
  conj_ofEquiv_eq (keptIdxEquiv Y U) fun y p p' y' =>
    letterPassA_apply Y Pw _ a ((chargedDCarrier_left a ha h).trans (W_keptGrade Y _)) y p.1 p.2 p'.1 p'.2 y'

/-- **The passage equation** (`passEq`): the half-passage at the opened word read through the isometry of the code on
its range is the half-passage of the code on its range at the kept grade of the letter. -/
theorem pass_eqc (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false) :
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ K.embR)ᴴ * passAc Y Pw a ha * (K.embR ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      passWc Y K Pw (Charged.keptGradeOf period (Charged.chargeOf period a) ha) :=
  (K.code.compressPass_emb K.rangeIso K.emb (passAc Y Pw a ha)).trans
    (congrArg (K.code.compressPass K.rangeIso) (passAc_conj Y K Pw a ha h))

/-- **The half-passage at the opened word keeps the range of the code** (`passRange`). -/
theorem pass_rangec (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false) :
    passAc Y Pw a ha * ((K.embR * K.embRᴴ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (K.embR * K.embRᴴ)) * passAc Y Pw a ha := by
  rw [show K.embR * K.embRᴴ = K.emb * K.code.P * K.embᴴ from
    Codes.FrobCode.compress_emb_range K.code K.rangeIso K.rangeIso_range K.emb]
  exact passRange_of_conj K.emb_coiso K.emb_iso (passAc_conj Y K Pw a ha h)
    (letterTq_support Y Pw K.he _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
