module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPhase
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitGood

/-!
# The phase bit parts of the port patterns of type Q

See Lemma 17.27.

At the template of the twist `τ` with offsets `δ`, the sign of a generator at a port is `(-1)^{(τ + δ) c}` with
`c = 1` exactly when the port is of type `X` and the generator carries its sign (`qCoef`, `qdAt_tmpl`). The bit
relations of each port pattern have the phase bit part with the coefficients of its port laws as solution, or only the
zero solution:
* a pair (`pairPhase`): the attachment of its first port law at the output, and at the output the linear coefficient
  modulo four `e₁ + 2D + 2z(off + 1)` (`pairLin`), which carries the scalar `i ^ e₁`, the constant sign `D` of the
  offsets and the parity of the input when the flag `z` is set; solved when the signs of the two port laws agree at
  the template, which needs `e₁ ≡ z` modulo two at live ports;
* a product (`prodPhase`): solved when an even number of its three ports is of type `X`;
* a cap (`cap_phase`): solved when both or neither of its inputs are of type `X`;
* a single port law fixing every bit pair (`fix_phase`): solved when its sign is `1`;
* no port law and no live port (`nil_phase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped BigOperators

section Coef

variable {n : ℕ} (rS : Fin n → Bool) (isX : Fin n → Prop) [DecidablePred isX]

/-- **The coefficient of a generator at a port**: `1` when the port is of type `X` and the generator carries its
sign. -/
def qCoef (P : Bool) (w : List (Fin n)) (m : ℕ) : Fin 2 :=
  if h : m < w.length then (if P = rS (w[m]'h) ∧ isX (w[m]'h) then 1 else 0) else 0

/-- Whether a port is of type `X`. -/
def qXf (w : List (Fin n)) (m : ℕ) : Fin 2 := if h : m < w.length then (if isX (w[m]'h) then 1 else 0) else 0

/-- The split side at a position within the word. -/
theorem posRS_lt : ∀ (w : List (Fin n)) (m : ℕ) (hm : m < w.length), posRS rS w m = rS (w[m]'hm)
  | [], _, hm => absurd hm (by simp)
  | _ :: _, 0, _ => rfl
  | _ :: w, m + 1, hm => posRS_lt w m (by simpa using hm)

/-- The split side past the word is `false`. -/
theorem posRS_ge : ∀ (w : List (Fin n)) (m : ℕ), w.length ≤ m → posRS rS w m = false
  | [], _, _ => rfl
  | _ :: _, 0, hm => absurd hm (by simp)
  | _ :: w, m + 1, hm => posRS_ge w m (by simpa using hm)

/-- **The sign of a generator at the template of a twist with offsets** is the sign of the twist plus the offset times
its coefficient. -/
theorem qdAt_tmpl (P : Bool) (w : List (Fin n)) (δ : ℕ → Fin 2) (m : ℕ) (τ : Fin 2) :
    qdAt P (posRS rS w m) (qSecTmpl isX w δ τ m) = sgnOf (τ * qCoef rS isX P w m + δ m * qCoef rS isX P w m) := by
  unfold qSecTmpl qCoef qdAt
  by_cases hm : m < w.length
  · rw [posRS_lt rS w m hm]
    by_cases hP : P = rS (w[m]'hm) <;> by_cases hx : isX (w[m]'hm) <;>
      simp [hm, hP, hx, sgnOf]
  · simp [hm, posRS_ge rS w m (not_lt.mp hm), sgnOf]

/-- The coefficients of the two sides sum to the odd flag. -/
theorem qCoef_add (w : List (Fin n)) (m : ℕ) : qCoef rS isX false w m + qCoef rS isX true w m = qXf isX w m := by
  unfold qCoef qXf
  by_cases hm : m < w.length
  · by_cases hx : isX (w[m]'hm) <;> cases h : rS (w[m]'hm) <;> simp [hm, hx, h]
  · simp [hm]

/-- The output positions of the zero sector vanish. -/
theorem posOut_zero {wo wi : List (Fin n)} : (posOut (wo := wo) (wi := wi) fun _ => (0 : Fin 2)) = fun _ => 0 := by
  funext k
  unfold posOut
  split_ifs <;> rfl

/-- The input positions of the zero sector vanish. -/
theorem posIn_zero {wo wi : List (Fin n)} : (posIn (wo := wo) (wi := wi) fun _ => (0 : Fin 2)) = fun _ => 0 := by
  funext k
  unfold posIn
  split_ifs <;> rfl

/-- An identity of exponents in `Fin 2`. -/
theorem fin2_exp4 (τ a b c d : Fin 2) : τ * (a + b) + (c * a + d * b) = (τ * b + d * b) + (τ * a + c * a) := by
  revert τ a b c d
  decide

/-- `τ (a + b) = τ b + τ a` in `Fin 2`. -/
theorem fin2_exp2 (τ a b : Fin 2) : τ * (a + b) = τ * b + τ * a := by
  revert τ a b
  decide

/-- A conditional sign as a power of `i`. -/
theorem ite_sgnOf (z : Bool) (w : Fin 2) : (if z then sgnOf w else 1) = iPow (if z then 2 * f4 w else 0) := by
  cases z
  · exact iPow_zero.symm
  · exact sgnOf_eq_iPow w

/-- **The exponent identity of a pair**: with `e₁ ≡ z` modulo two, the move of the phase with the linear coefficient
`e₁ + 2D + 2z(off + 1)` at the output has the exponent of the sign of the port law and the parity of the input. -/
theorem pair_exp (e₁ : Fin 4) (z : Bool) (hz : e₁.val % 2 = if z then 1 else 0) (D A τ off bo : Fin 2) :
    (e₁ + 2 * f4 D + (if z then 2 * f4 (off + 1) else 0)) * tog4 bo + 2 * f4 (τ * A) =
      e₁ + 2 * f4 (τ * A + D) + (if z then 2 * f4 (off + bo + 1) else 0) := by
  revert hz
  revert e₁ z D A τ off bo
  decide

end Coef

/-! ## The patterns -/

section Patterns

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)
  (rS : Fin n → Bool) (isX : Fin n → Prop) [DecidablePred isX] (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2)

/-- Coefficients at the positions of the output and of the input. -/
def posAtt {wo wi : List (Fin n)} (fo fi : ℕ → Fin 2) : Fin wo.length ⊕ Fin wi.length → Fin 2 :=
  Sum.elim (fun p => fo p) (fun p => fi p)

/-- Coefficients modulo four at the positions of the output and of the input. -/
def posLin {wo wi : List (Fin n)} (fo fi : ℕ → Fin 4) : Fin wo.length ⊕ Fin wi.length → Fin 4 :=
  Sum.elim (fun p => fo p) (fun p => fi p)

/-- The coefficients of a pair: those of its first port law at its output port. -/
def pairAtt (wo wi : List (Fin n)) (P₁ Q₁ : Bool) (m m' : ℕ) : Fin wo.length ⊕ Fin wi.length → Fin 2 :=
  posAtt (fun k => if k = m then qCoef rS isX P₁ wo m + qCoef rS isX Q₁ wi m' else 0) (fun _ => 0)

/-- **The constant sign of the first port law of a pair at the offsets.** -/
def pairD (wo wi : List (Fin n)) (P₁ Q₁ : Bool) (m m' : ℕ) (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) : Fin 2 :=
  posOut δ m * qCoef rS isX P₁ wo m + posIn δ m' * qCoef rS isX Q₁ wi m'

/-- **The linear coefficients modulo four of a pair**: at its output, the exponent `e₁` of its first port law plus
twice the constant sign of the offsets plus, with the parity flag, twice the total plus one. -/
def pairLin (wo wi : List (Fin n)) (P₁ Q₁ : Bool) (e₁ : Fin 4) (z : Bool) (m m' : ℕ)
    (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (off : Fin 2) : Fin wo.length ⊕ Fin wi.length → Fin 4 :=
  posLin (fun k => if k = m then e₁ + 2 * f4 (pairD rS isX wo wi P₁ Q₁ m m' δ) +
    (if z then 2 * f4 (off + 1) else 0) else 0) (fun _ => 0)

variable {rS isX}

/-- The template signs commute past the sector shifts. -/
theorem qSign_tmpl_comm (wo wi : List (Fin n)) (P Q : Bool) (e : Fin 4) (z : Bool) (m m' : ℕ)
    (δo δi : ℕ → Fin 2) (τ : Fin 2) :
    qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo δo τ) (qSecTmpl isX wi δi τ) (.comm P Q e z m m') =
      iPow e * sgnOf (τ * (qCoef rS isX P wo m + qCoef rS isX Q wi m') +
        (δo m * qCoef rS isX P wo m + δi m' * qCoef rS isX Q wi m')) := by
  rw [fin2_exp4, sgnOf_add]
  simp only [qSign, qdAt_tmpl]

/-- The template signs at the outputs. -/
theorem qSign_tmpl_out (wo wi : List (Fin n)) (P Q : Bool) (e : Fin 4) (m m' : ℕ) (τ : Fin 2) :
    qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
      (.out P Q e m m') = iPow e * sgnOf (τ * (qCoef rS isX P wo m + qCoef rS isX Q wo m')) := by
  rw [fin2_exp2, sgnOf_add]
  simp only [qSign, qdAt_tmpl, zero_mul, add_zero]

/-- The template signs at the inputs. -/
theorem qSign_tmpl_inn (wo wi : List (Fin n)) (P Q : Bool) (e : Fin 4) (m m' : ℕ) (τ : Fin 2) :
    qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
      (.inn P Q e m m') = iPow e * sgnOf (τ * (qCoef rS isX P wi m + qCoef rS isX Q wi m')) := by
  rw [fin2_exp2, sgnOf_add]
  simp only [qSign, qdAt_tmpl, zero_mul, add_zero]

/-- The coefficient vanishes at dead positions. -/
theorem qCoef_eq_zero_of_dead (hXμ : ∀ x, isX x → C.μx x = 2) (P : Bool) (w : List (Fin n)) (m : ℕ)
    (hm : m < w.length) (hd : ¬ C.μx (w[m]'hm) = 2) : qCoef rS isX P w m = 0 := by
  have hn : ¬ (P = rS (w[m]'hm) ∧ isX (w[m]'hm)) := fun h => hd (hXμ _ h.2)
  simp only [qCoef, hm, ↓reduceDIte, hn, ↓reduceIte]

include hμ in
/-- The parity sign of a commuting port law at a live input port, as a fourth root of unity of the bit there. -/
theorem zSign_comm_live (wo wi : List (Fin n)) (P Q : Bool) (e : Fin 4) (z : Bool) (m m' : ℕ) (hm' : m' < wi.length)
    (h2' : C.μx (wi[m']'hm') = 2) (y : WordIdx C.μx wo × WordIdx C.μx wi) :
    zSign wo wi (.comm P Q e z m m') y = iPow (if z then 2 * f4 (pairBits wo wi y (.inr ⟨m', hm'⟩) + 1) else 0) := by
  simp only [zSign]
  rw [bitAt_togAt_fin (hμ_le hμ) wi m' hm' h2' m' y.2]
  simp only [↓reduceIte]
  exact ite_sgnOf z _

/-- **The phase bit part of a family of bit pairs with no port of two bits**: at the total `0` it is `1` at the base
point, and there is no bit pair of total `1`. -/
theorem phase_of_dead {wo wi : List (Fin n)} (lin : Fin wo.length ⊕ Fin wi.length → Fin 4)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2)
    (hub : Fin wo.length ⊕ Fin wi.length) (hd : ∀ p, ¬ C.μx (posLetter wo wi p) = 2) (off τ : Fin 2)
    (R : BitRel (WordIdx C.μx wo × WordIdx C.μx wi)) (hS : R.S = {y | bitSum wo wi y = off})
    (hx₀ : R.x₀ = baseBits hμ wo wi hub off)
    (hsat : R.Sat (phaseBt wo wi lin (-(lin hub * f4 off)) att (att hub * off) off τ)) :
    (R.Sat (phaseBt wo wi lin (-(lin hub * f4 off)) att (att hub * off) off τ) ∧
      phaseBt wo wi lin (-(lin hub * f4 off)) att (att hub * off) off τ R.x₀ = 1) ∨ ∀ B, R.Sat B → B = 0 := by
  classical
  have h0 : ∀ y : WordIdx C.μx wo × WordIdx C.μx wi, ∀ p, pairBits wo wi y p = 0 :=
    fun y p => pairBits_dead hμ wo wi y p (hd p)
  have hs0 : ∀ y : WordIdx C.μx wo × WordIdx C.μx wi, bitSum wo wi y = 0 :=
    fun y => Finset.sum_eq_zero fun p _ => h0 y p
  by_cases hoff : off = 0
  · subst hoff
    refine Or.inl ⟨hsat, ?_⟩
    unfold phaseBt attDot linDot
    simp [hs0, h0, f4, iPow_zero, sgnOf]
  · refine Or.inr fun B hB => funext fun y => hB.2 y ?_
    rw [hS]
    show ¬ bitSum wo wi y = off
    rw [hs0]
    exact fun h => hoff h.symm

/-- **The phase bit part of a pair** (Lemma 17.27): the bit relations of a pair, both generators alike or
exchanged, with the scalars `i ^ e₁`, `i ^ e₂`, the parity flag `z` and the template of the twist with offsets `δ`,
have the phase bit part with the attachment and the linear coefficients of the first port law as solution, `1` at the
base point, when the signs of the two port laws agree at the template; otherwise they have only the zero solution. At
live ports `e₁ ≡ z` modulo two (`i ^ 2 = -1` against the parity of the input), at dead ports `e₁ = e₂ = 0`. -/
theorem pairPhase {wo wi : List (Fin n)} (hXμ : ∀ x, isX x → C.μx x = 2) (P₁ Q₁ P₂ Q₂ : Bool)
    (e₁ e₂ : Fin 4) (z : Bool) (m m' : ℕ) (hm : m < wo.length) (hm' : m' < wi.length)
    (hlv : (C.μx (wo[m]'hm) = 2 ∧ C.μx (wi[m']'hm') = 2 ∧ e₁.val % 2 = if z then 1 else 0) ∨
      (¬ C.μx (wo[m]'hm) = 2 ∧ ¬ C.μx (wi[m']'hm') = 2 ∧ e₁ = 0 ∧ e₂ = 0))
    (hdead : z = true → ∀ p, p ≠ Sum.inl ⟨m, hm⟩ → p ≠ Sum.inr ⟨m', hm'⟩ → ¬ C.μx (posLetter wo wi p) = 2)
    (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (hub : Fin wo.length ⊕ Fin wi.length)
    (hhub : C.μx (posLetter wo wi hub) = 2 ∨ ∀ p, ¬ C.μx (posLetter wo wi p) = 2) (off τ : Fin 2)
    (hreach : ∀ y, bitSum wo wi y = off →
      Relation.ReflTransGen (fun y z' => ∃ r : Fin (pairRels P₁ Q₁ P₂ Q₂ e₁ e₂ z m m').length,
      z' = qMove wo wi (pairRels P₁ Q₁ P₂ Q₂ e₁ e₂ z m m')[r] y) (baseBits hμ wo wi hub off) y) :
    ((qBitRel wo wi (pairRels P₁ Q₁ P₂ Q₂ e₁ e₂ z m m') (posRS rS wo) (posRS rS wi)
        (qSecTmpl isX wo (posOut δ) τ) (qSecTmpl isX wi (posIn δ) τ) off (baseBits hμ wo wi hub off) hreach).Sat
        (phaseBt wo wi (pairLin rS isX wo wi P₁ Q₁ e₁ z m m' δ off)
          (-(pairLin rS isX wo wi P₁ Q₁ e₁ z m m' δ off hub * f4 off)) (pairAtt rS isX wo wi P₁ Q₁ m m')
          (pairAtt rS isX wo wi P₁ Q₁ m m' hub * off) off τ) ∧
      phaseBt wo wi (pairLin rS isX wo wi P₁ Q₁ e₁ z m m' δ off)
          (-(pairLin rS isX wo wi P₁ Q₁ e₁ z m m' δ off hub * f4 off)) (pairAtt rS isX wo wi P₁ Q₁ m m')
          (pairAtt rS isX wo wi P₁ Q₁ m m' hub * off) off τ (baseBits hμ wo wi hub off) = 1) ∨
    ∀ B, (qBitRel wo wi (pairRels P₁ Q₁ P₂ Q₂ e₁ e₂ z m m') (posRS rS wo) (posRS rS wi)
      (qSecTmpl isX wo (posOut δ) τ) (qSecTmpl isX wi (posIn δ) τ) off (baseBits hμ wo wi hub off) hreach).Sat B →
        B = 0 := by
  classical
  set att := pairAtt rS isX wo wi P₁ Q₁ m m'
  set lin := pairLin rS isX wo wi P₁ Q₁ e₁ z m m' δ off
  set sO := qSecTmpl isX wo (posOut δ) τ
  set sI := qSecTmpl isX wi (posIn δ) τ
  set A₁ := qCoef rS isX P₁ wo m + qCoef rS isX Q₁ wi m'
  set D₁ := pairD rS isX wo wi P₁ Q₁ m m' δ
  have hatt : att (Sum.inl ⟨m, hm⟩) + att (Sum.inr ⟨m', hm'⟩) = A₁ := by simp [att, pairAtt, posAtt, A₁]
  have hlo : lin (Sum.inl ⟨m, hm⟩) = e₁ + 2 * f4 D₁ + (if z then 2 * f4 (off + 1) else 0) := by
    simp [lin, pairLin, posLin, D₁]
  have hli : lin (Sum.inr ⟨m', hm'⟩) = 0 := by simp [lin, pairLin, posLin]
  have hne : (Sum.inl ⟨m, hm⟩ : Fin wo.length ⊕ Fin wi.length) ≠ Sum.inr ⟨m', hm'⟩ := by simp
  have hs1 : qSign (posRS rS wo) (posRS rS wi) sO sI (.comm P₁ Q₁ e₁ z m m') = iPow e₁ * sgnOf (τ * A₁ + D₁) := by
    rw [qSign_tmpl_comm]
    rfl
  -- the move of the first port law on the phase bit part
  have hmove : ∀ y : WordIdx C.μx wo × WordIdx C.μx wi,
      phaseBt wo wi lin (-(lin hub * f4 off)) att (att hub * off) off τ (qMove wo wi (.comm P₁ Q₁ e₁ z m m') y) =
        qSign (posRS rS wo) (posRS rS wi) sO sI (.comm P₁ Q₁ e₁ z m m') * zSign wo wi (.comm P₁ Q₁ e₁ z m m') y *
          phaseBt wo wi lin (-(lin hub * f4 off)) att (att hub * off) off τ y := by
    intro y
    rcases hlv with ⟨h1, h2, hez⟩ | ⟨h1, h2, he1, _⟩
    · rw [phaseBt_move lin _ att _ off τ hne (pairBits_qMove_comm hμ wo wi P₁ Q₁ e₁ z m m' hm hm' h1 h2 y), hatt,
        hlo, hli, hs1, zSign_comm_live C hμ wo wi P₁ Q₁ e₁ z m m' hm' h2 y]
      by_cases hy : bitSum wo wi y = off
      · congr 1
        have hco : pairBits wo wi y (Sum.inr ⟨m', hm'⟩) = off + pairBits wo wi y (Sum.inl ⟨m, hm⟩) ∨ z = false := by
          cases z
          · exact Or.inr rfl
          · left
            have hsum : bitSum wo wi y = pairBits wo wi y (Sum.inl ⟨m, hm⟩) + pairBits wo wi y (Sum.inr ⟨m', hm'⟩) :=
              Finset.sum_eq_add _ _ hne (fun c _ hc => pairBits_dead hμ wo wi y c (hdead rfl c hc.1 hc.2))
                (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)
            rw [← hy, hsum, add_comm (pairBits wo wi y _), add_assoc, fin2_add_self, add_zero]
        rw [sgnOf_eq_iPow, sgnOf_eq_iPow, zero_mul, add_zero, ← iPow_add, ← iPow_add, ← iPow_add]
        congr 1
        have key := pair_exp e₁ z hez D₁ A₁ τ off (pairBits wo wi y (Sum.inl ⟨m, hm⟩))
        rcases hco with hco | hz
        · rw [hco, key, add_comm off, add_assoc]
        · subst hz
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at key ⊢
          rw [key]
      · simp only [phaseBt, hy, ↓reduceIte, mul_zero]
    · have h1' : C.μx (wo[m]'hm) = 1 := by rcases hμ (wo[m]'hm) with h | h <;> simp_all
      have h2' : C.μx (wi[m']'hm') = 1 := by rcases hμ (wi[m']'hm') with h | h <;> simp_all
      have hy : qMove wo wi (.comm P₁ Q₁ e₁ z m m') y = y := by
        simp only [qMove, togAt_of_one wo m hm h1', togAt_of_one wi m' hm' h2']
      have hz : zSign wo wi (.comm P₁ Q₁ e₁ z m m') y = 1 := by
        simp only [zSign, togAt_of_one wi m' hm' h2', bitAt_of_one wi m' hm' h2', fin2_zero]
        split_ifs <;> rfl
      have hA : A₁ = 0 := by
        simp only [A₁, qCoef_eq_zero_of_dead C hXμ P₁ wo m hm h1, qCoef_eq_zero_of_dead C hXμ Q₁ wi m' hm' h2,
          add_zero]
      have hD : D₁ = 0 := by
        simp only [D₁, pairD, qCoef_eq_zero_of_dead C hXμ P₁ wo m hm h1, qCoef_eq_zero_of_dead C hXμ Q₁ wi m' hm' h2,
          mul_zero, add_zero]
      rw [hy, hz, hs1, hA, hD, he1, iPow_zero]
      simp [sgnOf]
  by_cases hc : qSign (posRS rS wo) (posRS rS wi) sO sI (.comm P₂ Q₂ e₂ z m m') =
      qSign (posRS rS wo) (posRS rS wi) sO sI (.comm P₁ Q₁ e₁ z m m')
  · -- the phase bit part solves the relations
    have hsat : (qBitRel wo wi (pairRels P₁ Q₁ P₂ Q₂ e₁ e₂ z m m') (posRS rS wo) (posRS rS wi) sO sI off
        (baseBits hμ wo wi hub off) hreach).Sat
          (phaseBt wo wi lin (-(lin hub * f4 off)) att (att hub * off) off τ) := by
      refine ⟨fun (r : Fin (pairRels P₁ Q₁ P₂ Q₂ e₁ e₂ z m m').length) y => ?_, fun y hy => ?_⟩
      · obtain ⟨r, hr⟩ := r
        have hr' : r = 0 ∨ r = 1 := by simp [pairRels] at hr; omega
        rcases hr' with rfl | rfl
        · exact hmove y
        · show phaseBt wo wi lin _ att _ off τ (qMove wo wi (.comm P₂ Q₂ e₂ z m m') y) =
            qSign (posRS rS wo) (posRS rS wi) sO sI (.comm P₂ Q₂ e₂ z m m') *
              zSign wo wi (.comm P₂ Q₂ e₂ z m m') y * _
          rw [hc]
          exact hmove y
      · have hy' : ¬ bitSum wo wi y = off := hy
        simp only [phaseBt, hy', ↓reduceIte]
    rcases hhub with hh | hd
    · exact Or.inl ⟨hsat, phaseBt_base hμ lin att hub hh off τ⟩
    · exact phase_of_dead C hμ lin att hub hd off τ _ rfl rfl hsat
  · -- two port laws of one move with different signs
    refine Or.inr fun B hB => hB.zero_of_two ⟨0, by show 0 < 2; omega⟩ ⟨1, by show 1 < 2; omega⟩ rfl fun y he => ?_
    exact hc (mul_right_cancel₀ (zSign_ne_zero wo wi (.comm P₁ Q₁ e₁ z m m') y) he).symm

variable (rS isX) in
/-- The coefficients of a product: those of its left port law at the first output and of its right port law at the
second output. -/
def prodAtt (wo wi : List (Fin n)) : Fin wo.length ⊕ Fin wi.length → Fin 2 :=
  posAtt (fun k => if k = 0 then qCoef rS isX false wo 0 + qCoef rS isX false wi 0
    else if k = 1 then qCoef rS isX true wo 1 + qCoef rS isX true wi 0 else 0) (fun _ => 0)

/-- **The phase bit part of a product** (Lemma 17.27, the sign `(-1)^{σ c₂}`): the bit relations of a product
with three ports of two bits, an even number of them of type `X`, have the phase bit part with the coefficients of its
left and right port laws as solution, `1` at the base point at the first output. -/
theorem prodPhase {wo wi : List (Fin n)} (h0 : 0 < wo.length) (h1 : 1 < wo.length) (hi : 0 < wi.length)
    (h20 : C.μx (wo[0]'h0) = 2) (h21 : C.μx (wo[1]'h1) = 2) (h2i : C.μx (wi[0]'hi) = 2)
    (hX3 : qXf isX wo 0 + qXf isX wo 1 + qXf isX wi 0 = 0) (hub : Fin wo.length ⊕ Fin wi.length)
    (hh : hub = Sum.inl ⟨0, h0⟩) (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (hlin : ∀ p, lin p = 0) (off τ : Fin 2)
    (hreach : ∀ y, bitSum wo wi y = off → Relation.ReflTransGen (fun y z => ∃ r : Fin prodRels.length,
      z = qMove wo wi prodRels[r] y) (baseBits hμ wo wi hub off) y) :
    (qBitRel wo wi prodRels (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ)
        (qSecTmpl isX wi (fun _ => 0) τ) off (baseBits hμ wo wi hub off) hreach).Sat
        (phaseBt wo wi lin (-(lin hub * f4 off)) (prodAtt rS isX wo wi) (prodAtt rS isX wo wi hub * off) off τ) ∧
      phaseBt wo wi lin (-(lin hub * f4 off)) (prodAtt rS isX wo wi) (prodAtt rS isX wo wi hub * off) off τ
        (baseBits hμ wo wi hub off) = 1 := by
  classical
  subst hh
  set att := prodAtt rS isX wo wi
  have hne : (Sum.inl ⟨1, h1⟩ : Fin wo.length ⊕ Fin wi.length) ≠ Sum.inl ⟨0, h0⟩ := by simp
  have hne0 : (Sum.inl ⟨0, h0⟩ : Fin wo.length ⊕ Fin wi.length) ≠ Sum.inr ⟨0, hi⟩ := by simp
  have hne1 : (Sum.inl ⟨1, h1⟩ : Fin wo.length ⊕ Fin wi.length) ≠ Sum.inr ⟨0, hi⟩ := by simp
  have a0 : att (Sum.inl ⟨0, h0⟩) = qCoef rS isX false wo 0 + qCoef rS isX false wi 0 := by
    simp [att, prodAtt, posAtt]
  have a1 : att (Sum.inl ⟨1, h1⟩) = qCoef rS isX true wo 1 + qCoef rS isX true wi 0 := by
    simp [att, prodAtt, posAtt]
  have ai : att (Sum.inr ⟨0, hi⟩) = 0 := by simp [att, prodAtt, posAtt]
  have hb : C.μx (posLetter wo wi (Sum.inl ⟨0, h0⟩)) = 2 := h20
  refine ⟨⟨fun (r : Fin prodRels.length) y => ?_, fun y hy => ?_⟩, phaseBt_base hμ lin att _ hb off τ⟩
  · obtain ⟨r, hr⟩ := r
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by simp [prodRels] at hr; omega
    rcases hr' with rfl | rfl | rfl
    · show phaseBt wo wi lin _ att _ off τ (qMove wo wi (.comm false false 0 false 0 0) y) =
        qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
          (.comm false false 0 false 0 0) * zSign wo wi (.comm false false 0 false 0 0) y * _
      rw [phaseBt_move lin _ att _ off τ hne0 (pairBits_qMove_comm hμ wo wi false false 0 false 0 0 h0 hi h20 h2i y),
        qSign_tmpl_comm, a0, ai, hlin, hlin]
      simp [zSign, iPow_zero]
    · show phaseBt wo wi lin _ att _ off τ (qMove wo wi (.comm true true 0 false 1 0) y) =
        qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
          (.comm true true 0 false 1 0) * zSign wo wi (.comm true true 0 false 1 0) y * _
      rw [phaseBt_move lin _ att _ off τ hne1 (pairBits_qMove_comm hμ wo wi true true 0 false 1 0 h1 hi h21 h2i y),
        qSign_tmpl_comm, a1, ai, hlin, hlin]
      simp [zSign, iPow_zero]
    · show phaseBt wo wi lin _ att _ off τ (qMove wo wi (.out true false 0 0 1) y) =
        qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
          (.out true false 0 0 1) * zSign wo wi (.out true false 0 0 1) y * _
      rw [phaseBt_move lin _ att _ off τ hne.symm (pairBits_qMove_out hμ wo wi true false 0 0 1 h0 h1 h20 h21 y),
        qSign_tmpl_out, a0, a1, hlin, hlin]
      simp only [zero_mul, add_zero, iPow_zero, one_mul, zSign, mul_one]
      congr 2
      have e1 := qCoef_add rS isX wo 0
      have e2 := qCoef_add rS isX wo 1
      have e3 := qCoef_add rS isX wi 0
      rw [← e1, ← e2, ← e3] at hX3
      generalize qCoef rS isX false wo 0 = a at hX3 ⊢
      generalize qCoef rS isX true wo 0 = b at hX3 ⊢
      generalize qCoef rS isX false wo 1 = c at hX3 ⊢
      generalize qCoef rS isX true wo 1 = d at hX3 ⊢
      generalize qCoef rS isX false wi 0 = e at hX3 ⊢
      generalize qCoef rS isX true wi 0 = f at hX3 ⊢
      generalize τ = t
      revert t a b c d e f
      decide
  · have hy' : ¬ bitSum wo wi y = off := hy
    simp only [phaseBt, hy', ↓reduceIte]

variable (rS isX) in
/-- The coefficients of a cap: those of its first port law at the second input. -/
def capAtt (wo wi : List (Fin n)) : Fin wo.length ⊕ Fin wi.length → Fin 2 :=
  posAtt (fun _ => 0) (fun k => if k = 1 then qCoef rS isX true wi 0 + qCoef rS isX false wi 1 else 0)

/-- **The phase bit part of a cap**: the bit relations of a cap with two inputs of two bits, both or neither of type
`X`, have the phase bit part with the coefficients of its first port law as solution, `1` at the base point at the
first input. -/
theorem cap_phase {wo wi : List (Fin n)} (h0 : 0 < wi.length) (h1 : 1 < wi.length)
    (h20 : C.μx (wi[0]'h0) = 2) (h21 : C.μx (wi[1]'h1) = 2) (hXX : qXf isX wi 0 = qXf isX wi 1)
    (hub : Fin wo.length ⊕ Fin wi.length) (hh : hub = Sum.inr ⟨0, h0⟩)
    (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (hlin : ∀ p, lin p = 0) (off τ : Fin 2)
    (hreach : ∀ y, bitSum wo wi y = off → Relation.ReflTransGen (fun y z => ∃ r : Fin capRels.length,
      z = qMove wo wi capRels[r] y) (baseBits hμ wo wi hub off) y) :
    (qBitRel wo wi capRels (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ)
        (qSecTmpl isX wi (fun _ => 0) τ) off (baseBits hμ wo wi hub off) hreach).Sat
        (phaseBt wo wi lin (-(lin hub * f4 off)) (capAtt rS isX wo wi) (capAtt rS isX wo wi hub * off) off τ) ∧
      phaseBt wo wi lin (-(lin hub * f4 off)) (capAtt rS isX wo wi) (capAtt rS isX wo wi hub * off) off τ
        (baseBits hμ wo wi hub off) = 1 := by
  classical
  subst hh
  set att := capAtt rS isX wo wi
  have hne : (Sum.inr ⟨1, h1⟩ : Fin wo.length ⊕ Fin wi.length) ≠ Sum.inr ⟨0, h0⟩ := by simp
  have a0 : att (Sum.inr ⟨0, h0⟩) = 0 := by simp [att, capAtt, posAtt]
  have a1 : att (Sum.inr ⟨1, h1⟩) = qCoef rS isX true wi 0 + qCoef rS isX false wi 1 := by
    simp [att, capAtt, posAtt]
  have hb : C.μx (posLetter wo wi (Sum.inr ⟨0, h0⟩)) = 2 := h20
  refine ⟨⟨fun (r : Fin capRels.length) y => ?_, fun y hy => ?_⟩, phaseBt_base hμ lin att _ hb off τ⟩
  · obtain ⟨r, hr⟩ := r
    have hr' : r = 0 ∨ r = 1 := by simp [capRels] at hr; omega
    rcases hr' with rfl | rfl
    · show phaseBt wo wi lin _ att _ off τ (qMove wo wi (.inn true false 0 0 1) y) =
        qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
          (.inn true false 0 0 1) * zSign wo wi (.inn true false 0 0 1) y * _
      rw [phaseBt_move lin _ att _ off τ hne.symm (pairBits_qMove_inn hμ wo wi true false 0 0 1 h0 h1 h20 h21 y),
        qSign_tmpl_inn, a0, a1, hlin, hlin]
      simp only [zero_mul, add_zero, zero_add, iPow_zero, one_mul, zSign, mul_one]
    · show phaseBt wo wi lin _ att _ off τ (qMove wo wi (.inn false true 0 0 1) y) =
        qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
          (.inn false true 0 0 1) * zSign wo wi (.inn false true 0 0 1) y * _
      rw [phaseBt_move lin _ att _ off τ hne.symm (pairBits_qMove_inn hμ wo wi false true 0 0 1 h0 h1 h20 h21 y),
        qSign_tmpl_inn, a0, a1, hlin, hlin]
      simp only [zero_mul, add_zero, zero_add, iPow_zero, one_mul, zSign, mul_one]
      congr 2
      have e1 := qCoef_add rS isX wi 0
      have e2 := qCoef_add rS isX wi 1
      rw [← e1, ← e2] at hXX
      generalize qCoef rS isX false wi 0 = a at hXX ⊢
      generalize qCoef rS isX true wi 0 = b at hXX ⊢
      generalize qCoef rS isX false wi 1 = c at hXX ⊢
      generalize qCoef rS isX true wi 1 = d at hXX ⊢
      generalize τ = t
      revert t a b c d
      decide
  · have hy' : ¬ bitSum wo wi y = off := hy
    simp only [phaseBt, hy', ↓reduceIte]

/-- **The phase bit part of a single port law fixing every bit pair** (a single live port, or none): the constant
phase bit part on the bit pairs of the total solves the relations when the sign of the port law is `1`; otherwise they
have only the zero solution. -/
theorem fix_phase {wo wi : List (Fin n)} (r : QRel) (hid : ∀ y : WordIdx C.μx wo × WordIdx C.μx wi, qMove wo wi r y = y)
    (hz : ∀ y : WordIdx C.μx wo × WordIdx C.μx wi, zSign wo wi r y = 1)
    (hub : Fin wo.length ⊕ Fin wi.length)
    (hhub : C.μx (posLetter wo wi hub) = 2 ∨ ∀ p, ¬ C.μx (posLetter wo wi p) = 2)
    (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (off τ : Fin 2)
    (hreach : ∀ y, bitSum wo wi y = off → Relation.ReflTransGen (fun y z => ∃ m : Fin [r].length,
      z = qMove wo wi [r][m] y) (baseBits hμ wo wi hub off) y) :
    ((qBitRel wo wi [r] (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
        off (baseBits hμ wo wi hub off) hreach).Sat (phaseBt wo wi lin (-(lin hub * f4 off)) (fun _ => 0) (0 * off)
          off τ) ∧
      phaseBt wo wi lin (-(lin hub * f4 off)) (fun _ => 0) (0 * off) off τ (baseBits hμ wo wi hub off) = 1) ∨
    ∀ B, (qBitRel wo wi [r] (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ)
      (qSecTmpl isX wi (fun _ => 0) τ) off (baseBits hμ wo wi hub off) hreach).Sat B → B = 0 := by
  by_cases hs : qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ)
      (qSecTmpl isX wi (fun _ => 0) τ) r = 1
  · have hsat : (qBitRel wo wi [r] (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ)
        (qSecTmpl isX wi (fun _ => 0) τ) off (baseBits hμ wo wi hub off) hreach).Sat
          (phaseBt wo wi lin (-(lin hub * f4 off)) (fun _ => 0) (0 * off) off τ) := by
      refine ⟨fun (m : Fin [r].length) y => ?_, fun y hy => ?_⟩
      · obtain ⟨m, hm⟩ := m
        have : m = 0 := by simpa using hm
        subst this
        show phaseBt wo wi lin _ _ (0 * off) off τ (qMove wo wi r y) = qSign (posRS rS wo) (posRS rS wi)
          (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ) r * zSign wo wi r y * _
        rw [hid, hs, hz, one_mul, one_mul]
      · have hy' : ¬ bitSum wo wi y = off := hy
        simp only [phaseBt, hy', ↓reduceIte]
    rcases hhub with hh | hd
    · left
      exact ⟨hsat, phaseBt_base hμ lin (fun _ => (0 : Fin 2)) hub hh off τ⟩
    · exact phase_of_dead C hμ lin (fun _ => (0 : Fin 2)) hub hd off τ _ rfl rfl hsat
  · refine Or.inr fun B hB => hB.zero_of_fix ⟨0, by simp⟩ (fun y => hid y) fun y => ?_
    show qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ) r *
      zSign wo wi r y ≠ 1
    rw [hz, mul_one]
    exact hs

/-- **The phase bit part with no port law** (no port of two bits). -/
theorem nil_phase {wo wi : List (Fin n)} (hub : Fin wo.length ⊕ Fin wi.length)
    (hd : ∀ p, ¬ C.μx (posLetter wo wi p) = 2) (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (off τ : Fin 2)
    (hreach : ∀ y, bitSum wo wi y = off → Relation.ReflTransGen (fun y z => ∃ m : Fin ([] : List QRel).length,
      z = qMove wo wi ([] : List QRel)[m] y) (baseBits hμ wo wi hub off) y) :
    ((qBitRel wo wi [] (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
        off (baseBits hμ wo wi hub off) hreach).Sat
          (phaseBt wo wi lin (-(lin hub * f4 off)) (fun _ => 0) (0 * off) off τ) ∧
      phaseBt wo wi lin (-(lin hub * f4 off)) (fun _ => 0) (0 * off) off τ (baseBits hμ wo wi hub off) = 1) ∨
    ∀ B, (qBitRel wo wi [] (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ)
      (qSecTmpl isX wi (fun _ => 0) τ) off (baseBits hμ wo wi hub off) hreach).Sat B → B = 0 := by
  have hsat : (qBitRel wo wi [] (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ)
      (qSecTmpl isX wi (fun _ => 0) τ) off (baseBits hμ wo wi hub off) hreach).Sat
        (phaseBt wo wi lin (-(lin hub * f4 off)) (fun _ => 0) (0 * off) off τ) := by
    refine ⟨fun m => absurd m.isLt (by simp), fun y hy => ?_⟩
    have hy' : ¬ bitSum wo wi y = off := hy
    simp only [phaseBt, hy', ↓reduceIte]
  exact phase_of_dead C hμ lin (fun _ => (0 : Fin 2)) hub hd off τ _ rfl rfl hsat

end Patterns

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
