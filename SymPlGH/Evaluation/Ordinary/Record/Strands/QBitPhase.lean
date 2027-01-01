module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitRanges

/-!
# The bit parts of type Q in phase form

See Lemma 17.27.

A **phase bit part** (`phaseBt`) is, at the twist `τ`, the fourth root of unity `i ^ (lin · b + ν)` of a linear form
`lin` modulo four of the bits plus a constant, times the sign `(-1)^{τ (a · b + κ)}` of a linear form `a` plus a
constant, on the bit pairs of total `off`, and `0` elsewhere. A move toggling two ports changes it by `i` to the
coefficients of `lin` there times the changes `1 - 2b` of the bits (`tog4`), times the sign of `τ` times the sum of the
coefficients of `a` there (`phaseBt_move`), and it is `1` at the base point when the constants are minus the
coefficient of `lin` at the hub times the total and the coefficient of `a` at the hub times the total
(`phaseBt_base`). Bit relations with two moves of one map and different signs, or with a move fixing every point with
a sign other than `1`, have only the zero solution (`BitRel.Sat.zero_of_two`, `BitRel.Sat.zero_of_fix`).

When at every atom, pair of outer labels and twist a bit matrix solves the bit relations with the value `1` at the
base point, or the relations have only the zero solution, the bit blocks are multiples of these bit matrices
(`bitBlocks_of_phase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped BigOperators

/-! ## Zero solutions -/

namespace BitRel

variable {β : Type} {R : BitRel β}

/-- **Two moves of one map with different signs force every solution to vanish.** -/
theorem Sat.zero_of_two {B : β → ℂ} (h : R.Sat B) (m₁ m₂ : R.ι) (hmv : R.mv m₁ = R.mv m₂)
    (hs : ∀ x, R.s m₁ x ≠ R.s m₂ x) : B = 0 := by
  funext x
  have e1 := h.1 m₁ x
  have e2 := h.1 m₂ x
  rw [hmv] at e1
  have : (R.s m₁ x - R.s m₂ x) * B x = 0 := by rw [sub_mul, ← e1, ← e2, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (hs x))

/-- **A move fixing every point with a sign other than `1` forces every solution to vanish.** -/
theorem Sat.zero_of_fix {B : β → ℂ} (h : R.Sat B) (m : R.ι) (hmv : ∀ x, R.mv m x = x)
    (hs : ∀ x, R.s m x ≠ 1) : B = 0 := by
  funext x
  have e := h.1 m x
  rw [hmv] at e
  have : (R.s m x - 1) * B x = 0 := by rw [sub_mul, ← e, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (hs x))

end BitRel

/-! ## Phase bit parts -/

section Phase

variable {n : ℕ} {μ : Fin n → ℕ} (wo wi : List (Fin n))

/-- The linear form of coefficients `att` at the bits of a bit pair. -/
def attDot (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (y : WordIdx μ wo × WordIdx μ wi) : Fin 2 :=
  ∑ p, att p * pairBits wo wi y p

/-- The linear form modulo four of coefficients `lin` at the bits of a bit pair. -/
def linDot (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (y : WordIdx μ wo × WordIdx μ wi) : Fin 4 :=
  ∑ p, lin p * f4 (pairBits wo wi y p)

/-- **A phase bit part**: at the twist `τ`, the fourth root of unity of the linear form `lin` plus the constant `ν`
times the sign of `τ` times the linear form `att` plus the constant `κ`, on the bit pairs of total `off`, `0`
elsewhere. -/
def phaseBt (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (ν : Fin 4) (att : Fin wo.length ⊕ Fin wi.length → Fin 2)
    (κ off τ : Fin 2) (y : WordIdx μ wo × WordIdx μ wi) : ℂ :=
  if bitSum wo wi y = off then iPow (linDot wo wi lin y + ν) * sgnOf (τ * (attDot wo wi att y + κ)) else 0

/-- **The change of a bit modulo four** when it is toggled: `1 - 2b`. -/
def tog4 (b : Fin 2) : Fin 4 := 1 - 2 * f4 b

/-- Doubling after adding one in `Fin 2`. -/
theorem f4_add_one (b : Fin 2) : f4 (b + 1) = f4 b + tog4 b := by
  revert b
  decide

variable {wo wi}

/-- Toggling two bits changes the attachment dot product by their attachments. -/
theorem attDot_toggle (att : Fin wo.length ⊕ Fin wi.length → Fin 2) {y z : WordIdx μ wo × WordIdx μ wi}
    (p₁ p₂ : Fin wo.length ⊕ Fin wi.length)
    (h : ∀ q, pairBits wo wi z q = pairBits wo wi y q + (if q = p₁ then 1 else 0) + (if q = p₂ then 1 else 0)) :
    attDot wo wi att z = attDot wo wi att y + att p₁ + att p₂ := by
  classical
  simp only [attDot, h, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Toggling two bits changes the linear form by their coefficients. -/
theorem linDot_toggle (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) {y z : WordIdx μ wo × WordIdx μ wi}
    {p₁ p₂ : Fin wo.length ⊕ Fin wi.length} (hne : p₁ ≠ p₂)
    (h : ∀ q, pairBits wo wi z q = pairBits wo wi y q + (if q = p₁ then 1 else 0) + (if q = p₂ then 1 else 0)) :
    linDot wo wi lin z =
      linDot wo wi lin y + lin p₁ * tog4 (pairBits wo wi y p₁) + lin p₂ * tog4 (pairBits wo wi y p₂) := by
  classical
  have key : ∀ q, lin q * f4 (pairBits wo wi z q) = lin q * f4 (pairBits wo wi y q) +
      (if q = p₁ then lin q * tog4 (pairBits wo wi y q) else 0) +
      (if q = p₂ then lin q * tog4 (pairBits wo wi y q) else 0) := by
    intro q
    rw [h q]
    by_cases h1 : q = p₁
    · subst h1
      simp only [↓reduceIte, hne, add_zero, f4_add_one, mul_add]
    · by_cases h2 : q = p₂
      · subst h2
        simp only [h1, ↓reduceIte, add_zero, f4_add_one, mul_add]
      · simp only [h1, h2, ↓reduceIte, add_zero]
  unfold linDot
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Toggling two bits leaves the bit sum in `Fin 2` unchanged. -/
theorem bitSum_toggle {y z : WordIdx μ wo × WordIdx μ wi} (p₁ p₂ : Fin wo.length ⊕ Fin wi.length)
    (h : ∀ q, pairBits wo wi z q = pairBits wo wi y q + (if q = p₁ then 1 else 0) + (if q = p₂ then 1 else 0)) :
    bitSum wo wi z = bitSum wo wi y := by
  classical
  simp only [bitSum, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [add_assoc, fin2_add_self, add_zero]

/-- **A move toggling two ports changes a phase bit part** by `i` to the coefficients of `lin` times the changes of
the bits there, times the sign of the twist times the coefficients of `att` there. -/
theorem phaseBt_move (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (ν : Fin 4)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (κ off τ : Fin 2)
    {y z : WordIdx μ wo × WordIdx μ wi} {p₁ p₂ : Fin wo.length ⊕ Fin wi.length} (hne : p₁ ≠ p₂)
    (h : ∀ q, pairBits wo wi z q = pairBits wo wi y q + (if q = p₁ then 1 else 0) + (if q = p₂ then 1 else 0)) :
    phaseBt wo wi lin ν att κ off τ z =
      iPow (lin p₁ * tog4 (pairBits wo wi y p₁) + lin p₂ * tog4 (pairBits wo wi y p₂)) *
        sgnOf (τ * (att p₁ + att p₂)) * phaseBt wo wi lin ν att κ off τ y := by
  unfold phaseBt
  rw [bitSum_toggle p₁ p₂ h, attDot_toggle att p₁ p₂ h, linDot_toggle lin hne h]
  split_ifs
  · have e1 : linDot wo wi lin y + lin p₁ * tog4 (pairBits wo wi y p₁) + lin p₂ * tog4 (pairBits wo wi y p₂) + ν =
        (lin p₁ * tog4 (pairBits wo wi y p₁) + lin p₂ * tog4 (pairBits wo wi y p₂)) + (linDot wo wi lin y + ν) := by
      abel
    have e2 : attDot wo wi att y + att p₁ + att p₂ + κ = (att p₁ + att p₂) + (attDot wo wi att y + κ) := by abel
    rw [e1, e2, iPow_add, mul_add, sgnOf_add]
    ring
  · rw [mul_zero]

/-- **A phase bit part is `1` at the base point** when its constants are minus the coefficient of `lin` at the hub
times the total and the coefficient of `att` at the hub times the total. -/
theorem phaseBt_base (hμ : ∀ x, μ x = 1 ∨ μ x = 2) (lin : Fin wo.length ⊕ Fin wi.length → Fin 4)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2)
    (hub : Fin wo.length ⊕ Fin wi.length) (hhub : μ (posLetter wo wi hub) = 2) (off τ : Fin 2) :
    phaseBt wo wi lin (-(lin hub * f4 off)) att (att hub * off) off τ (baseBits hμ wo wi hub off) = 1 := by
  classical
  have hs := bitSum_baseBits hμ wo wi hub hhub off
  have ha : attDot wo wi att (baseBits hμ wo wi hub off) = att hub * off := by
    simp only [attDot, pairBits_baseBits hμ wo wi hub hhub off, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hl : linDot wo wi lin (baseBits hμ wo wi hub off) = lin hub * f4 off := by
    simp only [linDot, pairBits_baseBits hμ wo wi hub hhub off]
    rw [Finset.sum_eq_single hub (fun q _ hq => by simp [hq, f4]) (by simp)]
    simp
  unfold phaseBt
  simp only [hs, ↓reduceIte, ha, hl, add_neg_cancel, iPow_zero, fin2_add_self, mul_zero, one_mul]
  rfl

/-- The phase of a bit part is a sign value, a power of `i`. -/
theorem phaseBt_sign (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (ν : Fin 4)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (κ off τ : Fin 2)
    (y : WordIdx μ wo × WordIdx μ wi) : SignVal (phaseBt wo wi lin ν att κ off τ y) := by
  unfold phaseBt
  split_ifs
  · exact Or.inr ⟨_, by rw [sgnOf_eq_iPow, ← iPow_add]⟩
  · exact Or.inl rfl

/-- **The parity of the bits of a word**: the sign of their total. -/
def qWordPar (w : List (Fin n)) : Matrix (WordIdx μ w) (WordIdx μ w) ℂ :=
  Matrix.diagonal fun b => sgnOf (∑ p : Fin w.length, fin2 (bitAt w p b))

end Phase

/-! ## The bit blocks from phase bit parts -/

section Family

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {K : KronCoords n J₀} {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ}
  {C : QCoordsK K}

/-- **The bit blocks are multiples of bit matrices `Bt`** (Lemma 17.27, type Q) when every nonzero bit block satisfies
the bit relations of the twist selected by its matrix parts, and at every atom, pair of outer labels and twist the bit
matrix solves the relations with the value `1` at the base point, or the relations have only the zero solution. -/
theorem bitBlocks_of_phase (R : ∀ k (_ _ : J₀), Fin 2 → BitRel (WordIdx C.μx (out k) × WordIdx C.μx (inp k)))
    (τOf : ∀ k (_ _ : J₀), WordIdx C.dim₀ (out k) → WordIdx C.dim₀ (inp k) → Fin 2)
    (Bt : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.μx (out k)) (WordIdx C.μx (inp k)) ℂ)
    (hBt : ∀ k a c τ, ((R k a c τ).Sat (fun y => Bt k a c τ y.1 y.2) ∧
        Bt k a c τ (R k a c τ).x₀.1 (R k a c τ).x₀.2 = 1) ∨ ∀ B, (R k a c τ).Sat B → B = 0)
    (hR : ∀ k a c j i, bitBlk C.sp (Ψk k a c) j i = 0 ∨
      (R k a c (τOf k a c j i)).Sat fun p => bitBlk C.sp (Ψk k a c) j i p.1 p.2) :
    BitBlocks K Ψk C Bt τOf := by
  intro k a c j i
  rcases hR k a c j i with h0 | hs
  · exact ⟨0, by rw [h0, zero_smul]⟩
  · rcases hBt k a c (τOf k a c j i) with ⟨hsat, h1⟩ | hz
    · refine ⟨bitBlk C.sp (Ψk k a c) j i (R k a c (τOf k a c j i)).x₀.1
        (R k a c (τOf k a c j i)).x₀.2, ?_⟩
      have e := eq_smul_of_reach _ _ (R k a c (τOf k a c j i)).mv (R k a c (τOf k a c j i)).s hs.1 hsat.1
        (R k a c (τOf k a c j i)).S (fun x hx => ⟨hs.2 x hx, hsat.2 x hx⟩) (R k a c (τOf k a c j i)).x₀ h1
        (R k a c (τOf k a c j i)).reach
      ext b' b
      have e' := congrFun e (b', b)
      simp only [Pi.smul_apply, smul_eq_mul] at e'
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact e'
    · refine ⟨0, ?_⟩
      have e := hz _ hs
      ext b' b
      have e' := congrFun e (b', b)
      simp only [Pi.zero_apply] at e'
      simp only [Matrix.smul_apply, zero_smul]
      exact e'

end Family

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
