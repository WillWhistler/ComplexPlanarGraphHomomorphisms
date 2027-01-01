module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagTransports
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The transports of a code over the pins from a multiplicative unital inclusion (Lemma 15.17)

Lemma 15.17 (the reference inclusion, which fills the new slots with units, is multiplicative
and unital with Gram `c · 1`; the opening is the sum over the positions of the transported lifts).

On pins `Tp` times fibres `W`, an inclusion `d : Fin k → Tp × W` of a code `(m₀, η₀)` into a code `(m, η)` gives its
rows at the pins `pinRows d t`, whose sum is `d` (`pinTransportSum_pinRows`) and whose copy at `t` is `d` cut by the
pin (`pinTransportAt_pinRows`).

* When the product is left linear over the pins in its first input and `d` is multiplicative, the product carries the
  copy at a pin times the summed copies to the copy of `m₀` (`pinRows_mul`): the copy at `t` is the left
  multiplication by the unit at `t` of `d`, and the product law of the transports is the product law of `d`.
* The rows at the pins are isometries exactly when the Gram of `d` cut by every pin is `1` (`pinRows_gram`): the
  uniformity of the inclusion over the pins.
* At a code of the cell the product is left linear over the pins (`BundleCodeReads.m_left`), so the data of the
  sub-code on the pin-summed copy follow from a multiplicative unital inclusion with uniform Gram
  (`CellDiagData.ofInclusion`); the pin-summed copy is `r^(-1/2) d`.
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

section Inclusion

variable {Tp W : Type} [Fintype Tp] [DecidableEq Tp] [Fintype W] [DecidableEq W] {k : ℕ}

/-- **The rows of an inclusion at a pin.** -/
def pinRows (d : Matrix (Tp × W) (Fin k) ℂ) (t : Tp) : Matrix W (Fin k) ℂ :=
  Matrix.of fun w a => d (t, w) a

/-- **The cut of a pin** on pins times fibres. -/
def pinCut (W : Type) [Fintype W] [DecidableEq W] (t : Tp) : Matrix (Tp × W) (Tp × W) ℂ :=
  diagonal (Pi.single t 1) ⊗ₖ (1 : Matrix W W ℂ)

/-- The pin cut at `t` is `1` on the diagonal entries whose first coordinate is `t`, and `0`
    elsewhere. -/
theorem pinCut_apply (t : Tp) (p p' : Tp × W) :
    pinCut W t p p' = if p = p' ∧ p.1 = t then 1 else 0 := by
  obtain ⟨s, w⟩ := p
  obtain ⟨s', w'⟩ := p'
  simp only [pinCut, kroneckerMap_apply, diagonal_apply, Matrix.one_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : s = s' <;> by_cases h2 : w = w' <;> by_cases h3 : s = t <;> simp [h1, h2, h3]

/-- The pin cut at `t` followed by `d` keeps the rows of `d` whose first coordinate is `t` and sets
    the others to zero. -/
theorem pinCut_mul_apply {Z : Type} (t : Tp) (d : Matrix (Tp × W) Z ℂ) (p : Tp × W) (z : Z) :
    (pinCut W t * d) p z = if p.1 = t then d p z else 0 := by
  rw [Matrix.mul_apply]
  simp only [pinCut_apply, ite_mul, one_mul, zero_mul]
  by_cases h : p.1 = t
  · simp [h]
  · simp [h]

/-- The pin cuts are self-adjoint. -/
theorem pinCut_conjTranspose (t : Tp) : (pinCut W t)ᴴ = pinCut W t := by
  ext p p'
  rw [conjTranspose_apply, pinCut_apply, pinCut_apply]
  by_cases h : p' = p
  · subst h
    by_cases h' : p'.1 = t <;> simp [h']
  · have h'' : ¬ p = p' := fun e => h e.symm
    simp [h, h'']

/-- The pin cuts are idempotent. -/
theorem pinCut_idem (t : Tp) : pinCut W t * pinCut W t = pinCut W t := by
  ext p p'
  simp only [pinCut_mul_apply, pinCut_apply]
  by_cases h : p.1 = t
  · simp [h]
  · simp [h]

/-- The sum of the pin transports of the pin rows of `d` is `d`. -/
theorem pinTransportSum_pinRows (d : Matrix (Tp × W) (Fin k) ℂ) : pinTransportSum (pinRows d) = d := by
  ext ⟨t, w⟩ a
  rfl

/-- The pin transport at `t` of the pin rows of `d` is the pin cut of `d`. -/
theorem pinTransportAt_pinRows (d : Matrix (Tp × W) (Fin k) ℂ) (t : Tp) :
    pinTransportAt (pinRows d) t = pinCut W t * d := by
  ext ⟨s, w⟩ a
  rw [pinCut_mul_apply]
  simp only [pinTransportAt, pinRows, Matrix.of_apply]
  by_cases h : s = t
  · subst h
    simp
  · simp [h]

/-- **The rows at a pin are isometries exactly when the Gram of the inclusion cut by the pin is `1`.** -/
theorem pinRows_gram (d : Matrix (Tp × W) (Fin k) ℂ) (t : Tp) :
    (pinRows d t)ᴴ * pinRows d t = dᴴ * pinCut W t * d := by
  have e : (pinTransportAt (pinRows d) t)ᴴ * pinTransportAt (pinRows d) t = (pinRows d t)ᴴ * pinRows d t := by
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, pinTransportAt, Matrix.of_apply]
    rw [Finset.sum_eq_single t]
    · simp [pinRows]
    · intro s _ hs
      simp [hs]
    · simp
  rw [← e, pinTransportAt_pinRows, conjTranspose_mul, pinCut_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc
    (pinCut W t), pinCut_idem, Matrix.mul_assoc]

/-- **The product carries the copy at a pin times the summed copies to the copy of the product of the code on
`Fin k`** when it is left linear over the pins in its first input and the inclusion is multiplicative. -/
theorem pinRows_mul (m : Matrix (Tp × W) ((Tp × W) × (Tp × W)) ℂ) (m₀ : Matrix (Fin k) (Fin k × Fin k) ℂ)
    (d : Matrix (Tp × W) (Fin k) ℂ)
    (hL : ∀ t, m * (pinCut W t ⊗ₖ (1 : Matrix (Tp × W) (Tp × W) ℂ)) = pinCut W t * m)
    (hd : m * (d ⊗ₖ d) = d * m₀) (t : Tp) :
    m * (pinTransportAt (pinRows d) t ⊗ₖ pinTransportSum (pinRows d)) = pinTransportAt (pinRows d) t * m₀ := by
  rw [pinTransportAt_pinRows, pinTransportSum_pinRows]
  have e := Matrix.mul_kronecker_mul (pinCut W t) d (1 : Matrix (Tp × W) (Tp × W) ℂ) d
  rw [Matrix.one_mul] at e
  rw [e]
  have h1 : m * ((pinCut W t ⊗ₖ (1 : Matrix (Tp × W) (Tp × W) ℂ)) * (d ⊗ₖ d)) =
      (m * (pinCut W t ⊗ₖ (1 : Matrix (Tp × W) (Tp × W) ℂ))) * (d ⊗ₖ d) := (Matrix.mul_assoc _ _ _).symm
  have h2 : (m * (pinCut W t ⊗ₖ (1 : Matrix (Tp × W) (Tp × W) ℂ))) * (d ⊗ₖ d) = (pinCut W t * m) * (d ⊗ₖ d) :=
    congrArg (fun N => N * (d ⊗ₖ d)) (hL t)
  have h3 : (pinCut W t * m) * (d ⊗ₖ d) = pinCut W t * (d * m₀) := (Matrix.mul_assoc _ _ _).trans (by rw [hd])
  exact h1.trans (h2.trans (h3.trans (Matrix.mul_assoc _ _ _).symm))

end Inclusion

/-! ### The left linearity of the product of a code of the reads -/

section Reads

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (R : BundleCodeReads X Y)

/-- Left multiplication by a basis vector of the copy algebra, beside an identity, is the pin cut. -/
theorem leftMulR_single_kron (t : X) :
    leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ) = pinCut Y t := by
  rw [leftMulR_copyReg]
  rfl

/-- **The product of the code of the reads is left linear over the pins in its first input.** -/
theorem bundle_smul_m_pinCut (a : ℂ) (t : X) :
    (a • R.m) * (pinCut Y t ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) = pinCut Y t * (a • R.m) := by
  have h := R.m_left t
  rw [leftMulR_single_kron] at h
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

end Reads


/-! ### The data of the sub-code on the pin-summed copy of an inclusion -/

namespace RNatCell

open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.LObjY Notation.AlphY Notation.CBaseY Notation.YB Notation.ExtCY_2 Notation.RngY
  Notation.BWY Notation.PBY Notation.FRY Notation.CPmagic

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (k : ℕ)

variable {Y K Pw k}

variable (K) in
/-- **The cut of a pin** in the coordinates of a code of the cell. -/
def cellPinCut (t : S.outer.Tup (Fine.lastTwo Y.O.sort)) : Matrix K.code.H K.code.H ℂ :=
  pinCut (Fine.wordTy (YB) ((CBaseY) U)) t

variable (K) in
/-- **The rows at the pins of an inclusion into a code of the cell.** -/
def cellPinRows (d : Matrix K.code.H (Fin k) ℂ) :
    S.outer.Tup (Fine.lastTwo Y.O.sort) → Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fin k) ℂ :=
  pinRows (Tp := S.outer.Tup (Fine.lastTwo Y.O.sort)) (W := Fine.wordTy (YB) ((CBaseY) U)) d

/-- **The product of a code of the cell is left linear over the pins in its first input.** -/
theorem code_m_cellPinCut (t : S.outer.Tup (Fine.lastTwo Y.O.sort)) :
    K.code.m * (cellPinCut K t ⊗ₖ (1 : Matrix K.code.H K.code.H ℂ)) = cellPinCut K t * K.code.m :=
  bundle_smul_m_pinCut K.reads K.a t

/-- **The data of the sub-code on the pin-summed copy of a multiplicative unital inclusion with uniform Gram**
(Lemma 15.17, the reference inclusion): an inclusion `d` of a code `(m₀, η₀)` on `Fin k` (special dagger Frobenius
with identity `1`) into the code of the cell, multiplicative (`m (d ⊗ d) = d m₀`) and unital (`η = d η₀`), with
algebraic entries and with Gram `1` cut by every pin; the scale `r^(1/2)` in the field; the half-passages through the
letters passing the pin-summed copy `r^(-1/2) d` literally; the adjoint passages of the outer codes keeping its range,
its opened range a member natural for the outer codes. The transports are the rows of `d` at the pins. -/
def CellDiagData.ofInclusion [Nonempty (S.outer.Tup (Fine.lastTwo Y.O.sort))] (d : Matrix K.code.H (Fin k) ℂ)
    (hda : ∀ p a, IsAlgebraic ℚ (d p a))
    (m₀ : Matrix (Fin k) (Fin k × Fin k) ℂ) (η₀ : Matrix (Fin k) Unit ℂ) (h₀ : SpecialDaggerFrobeniusMatrix m₀ η₀ 1)
    (hd : K.code.m * (d ⊗ₖ d) = d * m₀) (hη : K.code.η = d * η₀)
    (hgram : ∀ t, dᴴ * cellPinCut K t * d = 1)
    (hκ : ∃ t : D.presentation.field.K, t ≠ 0 ∧
      D.presentation.field.complexEmbedding t = (pinSumScale (S.outer.Tup (Fine.lastTwo Y.O.sort)))⁻¹)
    (hlit : ∀ b, letterTc Y K Pw b * (diagCopy K (cellPinRows K d) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ diagCopy K (cellPinRows K d)) * swapPass (Fin q) k)
    (mixKeep : ∀ o, (oldMix S K.code (keptWord Y U) K.emb o)ᴴ *
        ((diagCopy K (cellPinRows K d) * (diagCopy K (cellPinRows K d))ᴴ) ⊗ₖ
          (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)) =
      ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ
          (diagCopy K (cellPinRows K d) * (diagCopy K (cellPinRows K d))ᴴ)) *
        (oldMix S K.code (keptWord Y U) K.emb o)ᴴ)
    (full : K.emb * (diagCopy K (cellPinRows K d) * (diagCopy K (cellPinRows K d))ᴴ) * K.embᴴ ∈
      (Lp).currentCodeMapBank
      (shores (openedKeptWord D period (keptWord Y U))) (shores (openedKeptWord D period (keptWord Y U)))
      (currents (openedKeptWord D period (keptWord Y U))) (currents (openedKeptWord D period (keptWord Y U)))
      (openedKeptChart S (keptWord Y U)) (openedKeptChart S (keptWord Y U)))
    (oldQ : Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U))
      (K.emb * (diagCopy K (cellPinRows K d) * (diagCopy K (cellPinRows K d))ᴴ) * K.embᴴ)) :
    CellDiagData Y K Pw k :=
  CellDiagData.ofTransports (cellPinRows K d)
    (fun t => (pinRows_gram (Tp := S.outer.Tup (Fine.lastTwo Y.O.sort))
      (W := Fine.wordTy (YB) ((CBaseY) U)) d t).trans (hgram t))
    (fun t w a => hda (t, w) a) m₀ η₀ h₀
    (fun t => pinRows_mul (Tp := S.outer.Tup (Fine.lastTwo Y.O.sort)) (W := Fine.wordTy (YB) ((CBaseY) U))
      K.code.m m₀ d (fun t => code_m_cellPinCut (K := K) t) hd t)
    (hη.trans (congrArg (fun N => N * η₀) (pinTransportSum_pinRows (Tp := S.outer.Tup (Fine.lastTwo Y.O.sort))
      (W := Fine.wordTy (YB) ((CBaseY) U)) d).symm)) hκ hlit mixKeep full oldQ

end RNatCell

end SymPlGH.Evaluation.Odd.Record
