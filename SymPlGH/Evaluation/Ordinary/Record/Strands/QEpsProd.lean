module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPhasePatterns
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsShift

/-!
# The products with even scalars

See Lemma 17.27.

At fixed sectors of the legs of `A` the port laws of a product carry even scalars `i^{2h₁}`, `i^{2h₂}`, `i^{2h₃}`
(`prodRelsE`, the shifted `prodRels`). They move the bit pairs as the product does (`prod_hmoveE`); a nonzero bit
block has the sector of its first output equal to the sum of the others plus `h₁ + h₂ + h₃` (`prod_secE`), so with
the hub at the first output the other port of type `X` has the offset `h₁ + h₂ + h₃` (`prod_good_e`). The bit
relations at the template of a twist with offsets `δ` have as solution the phase bit part of the attachment of the
product with even linear coefficients at the second output and at the input (`prodLinE`) when the scalars and the
offset signs add up (`ProdCons`), and only the zero solution otherwise (`prodPhaseE`).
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
open scoped Matrix Kronecker BigOperators

/-- **The port laws of a product with even scalars.** -/
def prodRelsE (h₁ h₂ h₃ : Fin 2) : List QRel :=
  [.comm false false (2 * f4 h₁) false 0 0, .comm true true (2 * f4 h₂) false 1 0, .out true false (2 * f4 h₃) 0 1]

/-- Doubling in `Fin 4` is additive on `Fin 2`. -/
theorem two_f4_add (a b : Fin 2) : 2 * f4 a + 2 * f4 b = 2 * f4 (a + b) := by
  revert a b
  decide

/-- An identity in `Fin 4` used for even scalars. -/
theorem two_f4_mul_tog4 (g b : Fin 2) : 2 * f4 g * tog4 b = 2 * f4 g := by
  revert g b
  decide

/-- The signs of a product with even scalars agree only when the sector of the first output is the sum of the others
plus the halves of the scalars. -/
theorem prod_signsE (r₀ r₁ r : Bool) (s₀ s₁ s h₁ h₂ h₃ : Fin 2)
    (h : iPow (2 * f4 h₂) * (qdAt true r s * qdAt true r₁ s₁) =
      iPow (2 * f4 h₃) * (qdAt false r₁ s₁ * qdAt true r₀ s₀) *
        (iPow (2 * f4 h₁) * (qdAt false r s * qdAt false r₀ s₀))) :
    s₀ = s₁ + s + (h₁ + h₂ + h₃) := by
  simp only [qdAt_eq_iPow, ← iPow_add] at h
  have h' := iPow_inj h
  clear h
  revert h'
  cases r₀ <;> cases r₁ <;> cases r <;> revert s₀ s₁ s h₁ h₂ h₃ <;> decide

section Patterns

variable {n : ℕ} {μ : Fin n → ℕ} (hμ : ∀ x, μ x = 1 ∨ μ x = 2)

/-- The moves of the product relations with sectors. -/
theorem qMove_prodRelsE (wo wi : List (Fin n)) (h₁ h₂ h₃ : Fin 2) (r : Fin 3) :
    qMove (μ := μ) wo wi ((prodRelsE h₁ h₂ h₃)[r]'(by simp [prodRelsE])) =
      qMove wo wi (prodRels[r]'(by simp [prodRels])) := by
  fin_cases r <;> rfl

include hμ in
/-- **The hub of a product with even scalars reaches the bit pairs.** -/
theorem prod_hmoveE {wo wi : List (Fin n)} (h0 : 0 < wo.length) (h1 : 1 < wo.length) (hi : 0 < wi.length)
    (h20 : μ (wo[0]'h0) = 2) (h21 : μ (wo[1]'h1) = 2) (h2i : μ (wi[0]'hi) = 2)
    (hdead : ∀ p, p ≠ Sum.inl ⟨0, h0⟩ → p ≠ Sum.inl ⟨1, h1⟩ → p ≠ Sum.inr ⟨0, hi⟩ → ¬ μ (posLetter wo wi p) = 2)
    (h₁ h₂ h₃ : Fin 2) :
    ∀ p, μ (posLetter wo wi p) = 2 → p ≠ Sum.inl ⟨0, h0⟩ → ∃ r : Fin (prodRelsE h₁ h₂ h₃).length,
      ∀ (x : WordIdx μ wo × WordIdx μ wi) q, pairBits wo wi (qMove wo wi (prodRelsE h₁ h₂ h₃)[r] x) q =
        pairBits wo wi x q + (if q = Sum.inl ⟨0, h0⟩ then 1 else 0) + (if q = p then 1 else 0) := by
  intro p hp hph
  obtain ⟨r, hr⟩ := prod_hmove hμ h0 h1 hi h20 h21 h2i hdead p hp hph
  refine ⟨⟨r.val, by simpa [prodRelsE, prodRels] using r.isLt⟩, fun x q => ?_⟩
  have e := qMove_prodRelsE (μ := μ) wo wi h₁ h₂ h₃ ⟨r.val, by simpa [prodRels] using r.isLt⟩
  simp only [Fin.getElem_fin] at e ⊢
  rw [e]
  exact hr x q

end Patterns

section Sec

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool) (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2)

include hμ in
/-- The output commutation of a product with sectors. -/
theorem qMove_out_comm_prod {wo wi : List (Fin n)} (h0 : 0 < wo.length) (h1 : 1 < wo.length) (hi : 0 < wi.length)
    (h20 : C.μx (wo[0]'h0) = 2) (h21 : C.μx (wo[1]'h1) = 2) (h2i : C.μx (wi[0]'hi) = 2) (e₁ e₂ e₃ : Fin 4)
    (y : WordIdx C.μx wo × WordIdx C.μx wi) :
    qMove wo wi (.out true false e₃ 0 1) (qMove wo wi (.comm false false e₁ false 0 0) y) =
      qMove wo wi (.comm true true e₂ false 1 0) y := by
  refine pairBits_injective (hμ_le hμ) wo wi (funext fun q => ?_)
  rw [pairBits_qMove_out hμ wo wi true false e₃ 0 1 h0 h1 h20 h21,
    pairBits_qMove_comm hμ wo wi false false e₁ false 0 0 h0 hi h20 h2i,
    pairBits_qMove_comm hμ wo wi true true e₂ false 1 0 h1 hi h21 h2i]
  generalize pairBits wo wi y q = z
  split_ifs <;> simp_all [add_assoc, fin2_add_self]

include hμ in
/-- **The sector law of a product with even scalars** (Lemma 17.27): a nonzero bit block has
the sector of its first output equal to the sum of the sectors of its second output and its input plus the halves of
the scalars. -/
theorem prod_secE {wo wi : List (Fin n)} (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ)
    (h0 : 0 < wo.length) (h1 : 1 < wo.length) (hi : 0 < wi.length)
    (h20 : C.μx (wo[0]'h0) = 2) (h21 : C.μx (wo[1]'h1) = 2) (h2i : C.μx (wi[0]'hi) = 2) (h₁ h₂ h₃ : Fin 2)
    (hX : ∀ r ∈ prodRelsE h₁ h₂ h₃, KHolds C sec rS X r) (j : WordIdx C.dim₀ wo) (i : WordIdx C.dim₀ wi)
    (hne : bitBlk C.sp X j i ≠ 0) :
    posSec sec wo 0 j = posSec sec wo 1 j + posSec sec wi 0 i + (h₁ + h₂ + h₃) := by
  classical
  set sO := fun m => posSec sec wo m j
  set sI := fun m => posSec sec wi m i
  by_contra hs
  apply hne
  refine bitBlk_eq_zero_of_two C X j i (qMove wo wi (.comm true true (2 * f4 h₂) false 1 0))
    (fun _ => qSign (posRS rS wo) (posRS rS wi) sO sI (.comm true true (2 * f4 h₂) false 1 0))
    (fun _ => qSign (posRS rS wo) (posRS rS wi) sO sI (.out true false (2 * f4 h₃) 0 1) *
      qSign (posRS rS wo) (posRS rS wi) sO sI (.comm false false (2 * f4 h₁) false 0 0))
    ?_ (fun y => bitBlk_qMove_one C sec rS X _ (hX _ (by simp [prodRelsE])) (fun _ => rfl) j i y) (fun y => ?_)
  · intro _ h
    simp only [qSign] at h
    exact hs (prod_signsE _ _ _ _ _ _ _ _ _ h)
  · rw [← qMove_out_comm_prod C hμ h0 h1 hi h20 h21 h2i (2 * f4 h₁) (2 * f4 h₂) (2 * f4 h₃),
      bitBlk_qMove_one C sec rS X _ (hX (.out true false (2 * f4 h₃) 0 1) (by simp [prodRelsE])) (fun _ => rfl) j i,
      bitBlk_qMove_one C sec rS X _ (hX (.comm false false (2 * f4 h₁) false 0 0) (by simp [prodRelsE]))
        (fun _ => rfl) j i, mul_assoc]

variable (isX : Fin n → Prop) [DecidablePred isX] (hXμ : ∀ x, isX x → C.μx x = 2)
  (hsec0 : ∀ x t, ¬ isX x → sec x t = 0)

/-- An identity in `Fin 2` for the sectors. -/
theorem fin2_sec_aux (a b H : Fin 2) (h : a = b + 0 + H) : b = a + H := by
  subst h
  revert b H
  decide

/-- A variant of the sector identity in `Fin 2`. -/
theorem fin2_sec_aux' (a b H : Fin 2) (h : a = 0 + b + H) : b = a + H := by
  subst h
  revert b H
  decide

include hμ hXμ hsec0 in
/-- **A product with even scalars gives good port data** with the hub at its first output and the offset `h₁ + h₂ +
h₃` at the other port of type `X`, when its second output and its input are not both of type `X`. -/
theorem prod_good_e {wo wi : List (Fin n)} (h0 : 0 < wo.length) (h1 : 1 < wo.length) (hi : 0 < wi.length)
    (h20 : C.μx (wo[0]'h0) = 2) (h21 : C.μx (wo[1]'h1) = 2) (h2i : C.μx (wi[0]'hi) = 2)
    (hdead : ∀ p, p ≠ Sum.inl ⟨0, h0⟩ → p ≠ Sum.inl ⟨1, h1⟩ → p ≠ Sum.inr ⟨0, hi⟩ → ¬ C.μx (posLetter wo wi p) = 2)
    (hXX : ¬ isX (wo[1]'h1) ∨ ¬ isX (wi[0]'hi)) (h₁ h₂ h₃ : Fin 2) :
    PortGood C sec rS isX wo wi (prodRelsE h₁ h₂ h₃) (Sum.inl ⟨0, h0⟩) (pairδ (Sum.inl ⟨0, h0⟩) (h₁ + h₂ + h₃)) := by
  refine ⟨Or.inl h20, prod_hmoveE hμ h0 h1 hi h20 h21 h2i hdead h₁ h₂ h₃, ?_⟩
  intro X j i hX hne p hp
  have hs := prod_secE C sec rS hμ X h0 h1 hi h20 h21 h2i h₁ h₂ h₃ hX j i hne
  have hpm : p = Sum.inl ⟨0, h0⟩ ∨ p = Sum.inl ⟨1, h1⟩ ∨ p = Sum.inr ⟨0, hi⟩ := by
    by_contra hc
    push Not at hc
    exact hdead p hc.1 hc.2.1 hc.2.2 (hXμ _ hp)
  rcases hpm with rfl | rfl | rfl
  · simp [pairδ]
  · have hi0 : ¬ isX (wi[0]'hi) := hXX.resolve_left (by simpa [posLetter] using hp)
    simp only [Sum.elim_inl, pairδ, Sum.inl.injEq, Fin.mk.injEq, one_ne_zero, ↓reduceIte]
    rw [posSec_zero_of_not C sec isX hsec0 wi 0 hi hi0 i] at hs
    exact fin2_sec_aux _ _ _ hs
  · have ho1 : ¬ isX (wo[1]'h1) := hXX.resolve_right (by simpa [posLetter] using hp)
    simp only [Sum.elim_inl, Sum.elim_inr, pairδ, reduceCtorEq, ↓reduceIte]
    rw [posSec_zero_of_not C sec isX hsec0 wo 1 h1 ho1 j] at hs
    exact fin2_sec_aux' _ _ _ hs

end Sec

section Phase

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)
  (rS : Fin n → Bool) (isX : Fin n → Prop) [DecidablePred isX] (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2)

variable {rS isX}

/-- The template signs at the outputs with sectors. -/
theorem qSign_tmpl_outδ (wo wi : List (Fin n)) (P Q : Bool) (e : Fin 4) (m m' : ℕ) (δo δi : ℕ → Fin 2) (τ : Fin 2) :
    qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo δo τ) (qSecTmpl isX wi δi τ) (.out P Q e m m') =
      iPow e * sgnOf (τ * (qCoef rS isX P wo m + qCoef rS isX Q wo m') +
        (δo m * qCoef rS isX P wo m + δo m' * qCoef rS isX Q wo m')) := by
  rw [fin2_exp4, sgnOf_add]
  simp only [qSign, qdAt_tmpl]

variable (rS isX)

/-- The offset sign of the left port law of a product at its input. -/
def prodD₁ {wo wi : List (Fin n)} (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) : Fin 2 :=
  posIn δ 0 * qCoef rS isX false wi 0

/-- The offset sign of the right port law of a product. -/
def prodD₂ {wo wi : List (Fin n)} (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) : Fin 2 :=
  posOut δ 1 * qCoef rS isX true wo 1 + posIn δ 0 * qCoef rS isX true wi 0

/-- The offset sign of the balance of a product at its second output. -/
def prodD₃ {wo wi : List (Fin n)} (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) : Fin 2 :=
  posOut δ 1 * qCoef rS isX false wo 1

/-- **The even linear coefficients of a product**: twice the scalar of the balance plus its offset sign at the second
output, twice the scalar of the left port law plus its offset sign at the input. -/
def prodLinE (wo wi : List (Fin n)) (h₁ h₃ : Fin 2) (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) :
    Fin wo.length ⊕ Fin wi.length → Fin 4 :=
  posLin (fun k => if k = 1 then 2 * f4 (h₃ + prodD₃ rS isX δ) else 0)
    (fun k => if k = 0 then 2 * f4 (h₁ + prodD₁ rS isX δ) else 0)

/-- **The scalars and the offset signs of a product add up.** -/
def ProdCons {wo wi : List (Fin n)} (h₁ h₂ h₃ : Fin 2) (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) : Prop :=
  h₁ + h₂ + h₃ + prodD₁ rS isX δ + prodD₂ rS isX δ + prodD₃ rS isX δ = 0

variable {rS isX}

/-- If `g₁ + g₂ = h + D` in `Fin 2`, then `iPow (2 * f4 g₁ + 2 * f4 g₂)` is `iPow (2 * f4 h)` times
    the sign of `D`. -/
theorem iPow_two_f4_eq {g₁ g₂ h D : Fin 2} (hg : g₁ + g₂ = h + D) :
    iPow (2 * f4 g₁ + 2 * f4 g₂) = iPow (2 * f4 h) * sgnOf D := by
  rw [sgnOf_eq_iPow, ← iPow_add, two_f4_add, two_f4_add, hg]

/-- The commutation signs after a sector shift. -/
theorem qSign_comm_shift (wo wi : List (Fin n)) (P Q : Bool) (h : Fin 2) (z : Bool) (m m' : ℕ)
    (δo δi : ℕ → Fin 2) (τ : Fin 2) :
    qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo δo τ) (qSecTmpl isX wi δi τ) (.comm P Q (2 * f4 h) z m m') =
      qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
        (.comm P Q 0 z m m') *
        (iPow (2 * f4 h) * sgnOf (δo m * qCoef rS isX P wo m + δi m' * qCoef rS isX Q wi m')) := by
  rw [qSign_tmpl_comm, qSign_tmpl_comm, sgnOf_add, sgnOf_add]
  simp only [zero_mul, add_zero, iPow_zero]
  ring

/-- The output signs after a sector shift. -/
theorem qSign_out_shift (wo wi : List (Fin n)) (P Q : Bool) (h : Fin 2) (m m' : ℕ) (δo δi : ℕ → Fin 2)
    (τ : Fin 2) :
    qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo δo τ) (qSecTmpl isX wi δi τ) (.out P Q (2 * f4 h) m m') =
      qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
        (.out P Q 0 m m') *
        (iPow (2 * f4 h) * sgnOf (δo m * qCoef rS isX P wo m + δo m' * qCoef rS isX Q wo m')) := by
  rw [qSign_tmpl_outδ, qSign_tmpl_out, sgnOf_add]
  simp only [iPow_zero]
  ring

/-- Toggling two distinct bits whose coefficients are `2 * f4 g₁` and `2 * f4 g₂` multiplies `iPow`
    of the linear dot product by `iPow (2 * f4 g₁ + 2 * f4 g₂)`. -/
theorem linDot_even_toggle {wo wi : List (Fin n)} (lin : Fin wo.length ⊕ Fin wi.length → Fin 4)
    {y z : WordIdx C.μx wo × WordIdx C.μx wi} {p₁ p₂ : Fin wo.length ⊕ Fin wi.length} (hne : p₁ ≠ p₂)
    (h : ∀ q, pairBits wo wi z q = pairBits wo wi y q + (if q = p₁ then 1 else 0) + (if q = p₂ then 1 else 0))
    (g₁ g₂ : Fin 2) (h₁ : lin p₁ = 2 * f4 g₁) (h₂ : lin p₂ = 2 * f4 g₂) :
    iPow (linDot wo wi lin z) = iPow (linDot wo wi lin y) * iPow (2 * f4 g₁ + 2 * f4 g₂) := by
  rw [linDot_toggle lin hne h, h₁, h₂, two_f4_mul_tog4, two_f4_mul_tog4, add_assoc, iPow_add]

/-- The phase of a bit part under an even toggle. -/
theorem phaseBt_even_eq {wo wi : List (Fin n)} (lin : Fin wo.length ⊕ Fin wi.length → Fin 4)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (κ off τ : Fin 2) (hub : Fin wo.length ⊕ Fin wi.length)
    (hl : lin hub = 2 * f4 0) (y : WordIdx C.μx wo × WordIdx C.μx wi) :
    phaseBt wo wi lin (-(lin hub * f4 off)) att κ off τ y =
      iPow (linDot wo wi lin y) *
        phaseBt wo wi (fun _ => 0) (-((fun _ => (0 : Fin 4)) hub * f4 off)) att κ off τ y := by
  have h0 : linDot wo wi (fun _ => (0 : Fin 4)) y = 0 := by simp [linDot]
  have hν : -(lin hub * f4 off) = 0 := by rw [hl]; revert off; decide
  unfold phaseBt
  rw [h0, hν]
  split_ifs
  · simp [iPow_zero]
  · simp

/-- A consistency identity in `Fin 2`. -/
theorem fin2_cons {h₁ h₂ h₃ D₁ D₂ D₃ : Fin 2} (h : h₁ + h₂ + h₃ + D₁ + D₂ + D₃ = 0) :
    h₃ + D₃ + (h₁ + D₁) = h₂ + D₂ := by
  revert h
  revert h₁ h₂ h₃ D₁ D₂ D₃
  decide

/-- If `h₁ + h₂ + h₃ + D₁ + D₂ + D₃ ≠ 0`, then `2 * f4 (h₂ + D₂) ≠ 2 * f4 (h₃ + D₃) + 2 * f4 (h₁ +
    D₁)`. -/
theorem fin2_cons_ne {h₁ h₂ h₃ D₁ D₂ D₃ : Fin 2} (h : ¬ h₁ + h₂ + h₃ + D₁ + D₂ + D₃ = 0) :
    2 * f4 (h₂ + D₂) ≠ 2 * f4 (h₃ + D₃) + 2 * f4 (h₁ + D₁) := by
  revert h
  revert h₁ h₂ h₃ D₁ D₂ D₃
  decide

include hμ in
/-- **The phase bit part of a product with even scalars** (Lemma 17.27): at the template of a twist with offsets
`δ` vanishing at the hub, the bit relations of a product with three ports of two bits, an even number of them of type
`X`, have the phase bit part of the attachment of the product with the even coefficients `prodLinE` as solution, `1`
at the base point at the first output, when the scalars and the offset signs add up, and only the zero solution
otherwise. -/
theorem prodPhaseE {wo wi : List (Fin n)} (h0 : 0 < wo.length) (h1 : 1 < wo.length) (hi : 0 < wi.length)
    (h20 : C.μx (wo[0]'h0) = 2) (h21 : C.μx (wo[1]'h1) = 2) (h2i : C.μx (wi[0]'hi) = 2)
    (hX3 : qXf isX wo 0 + qXf isX wo 1 + qXf isX wi 0 = 0) (hub : Fin wo.length ⊕ Fin wi.length)
    (hh : hub = Sum.inl ⟨0, h0⟩) (h₁ h₂ h₃ : Fin 2) (δ : Fin wo.length ⊕ Fin wi.length → Fin 2)
    (hδ : δ (Sum.inl ⟨0, h0⟩) = 0) (off τ : Fin 2)
    (hreach : ∀ y, bitSum wo wi y = off → Relation.ReflTransGen (fun y z => ∃ r : Fin (prodRelsE h₁ h₂ h₃).length,
      z = qMove wo wi (prodRelsE h₁ h₂ h₃)[r] y) (baseBits hμ wo wi hub off) y) :
    ((qBitRel wo wi (prodRelsE h₁ h₂ h₃) (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (posOut δ) τ)
        (qSecTmpl isX wi (posIn δ) τ) off (baseBits hμ wo wi hub off) hreach).Sat
        (phaseBt wo wi (prodLinE rS isX wo wi h₁ h₃ δ) (-(prodLinE rS isX wo wi h₁ h₃ δ hub * f4 off))
          (prodAtt rS isX wo wi) (prodAtt rS isX wo wi hub * off) off τ) ∧
      phaseBt wo wi (prodLinE rS isX wo wi h₁ h₃ δ) (-(prodLinE rS isX wo wi h₁ h₃ δ hub * f4 off))
          (prodAtt rS isX wo wi) (prodAtt rS isX wo wi hub * off) off τ (baseBits hμ wo wi hub off) = 1) ∨
    ∀ B, (qBitRel wo wi (prodRelsE h₁ h₂ h₃) (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (posOut δ) τ)
        (qSecTmpl isX wi (posIn δ) τ) off (baseBits hμ wo wi hub off) hreach).Sat B → B = 0 := by
  classical
  subst hh
  have hδo0 : posOut δ 0 = 0 := by simp [posOut, h0, hδ]
  have hne : (Sum.inl ⟨1, h1⟩ : Fin wo.length ⊕ Fin wi.length) ≠ Sum.inl ⟨0, h0⟩ := by simp
  have hne0 : (Sum.inl ⟨0, h0⟩ : Fin wo.length ⊕ Fin wi.length) ≠ Sum.inr ⟨0, hi⟩ := by simp
  have hne1 : (Sum.inl ⟨1, h1⟩ : Fin wo.length ⊕ Fin wi.length) ≠ Sum.inr ⟨0, hi⟩ := by simp
  have l0 : prodLinE rS isX wo wi h₁ h₃ δ (Sum.inl ⟨0, h0⟩) = 2 * f4 0 := by simp [prodLinE, posLin, f4]
  have l1 : prodLinE rS isX wo wi h₁ h₃ δ (Sum.inl ⟨1, h1⟩) = 2 * f4 (h₃ + prodD₃ rS isX δ) := by
    simp [prodLinE, posLin]
  have li : prodLinE rS isX wo wi h₁ h₃ δ (Sum.inr ⟨0, hi⟩) = 2 * f4 (h₁ + prodD₁ rS isX δ) := by
    simp [prodLinE, posLin]
  have hreach' : ∀ y, bitSum wo wi y = off → Relation.ReflTransGen (fun y z => ∃ r : Fin prodRels.length,
      z = qMove wo wi prodRels[r] y) (baseBits hμ wo wi (Sum.inl ⟨0, h0⟩) off) y := fun y hy => by
    have hr0 := hreach y hy
    clear hy
    induction hr0 with
    | refl => exact .refl
    | tail _ hyz ih =>
      obtain ⟨r, hr⟩ := hyz
      refine ih.tail ⟨⟨r.val, by simpa [prodRels, prodRelsE] using r.isLt⟩, ?_⟩
      rw [hr]
      have hq := qMove_prodRelsE (μ := C.μx) wo wi h₁ h₂ h₃ ⟨r.val, by simpa [prodRelsE] using r.isLt⟩
      exact congrFun hq _
  obtain ⟨⟨hm, hS⟩, hbase⟩ := prodPhase (rS := rS) (isX := isX) C hμ h0 h1 hi h20 h21 h2i hX3 _ rfl
    (fun _ => 0) (fun _ => rfl) off τ hreach'
  set P := phaseBt wo wi (fun _ => (0 : Fin 4))
    (-((fun _ => (0 : Fin 4)) (Sum.inl (⟨0, h0⟩ : Fin wo.length) : Fin wo.length ⊕ Fin wi.length) * f4 off))
    (prodAtt rS isX wo wi) (prodAtt rS isX wo wi (Sum.inl ⟨0, h0⟩) * off) off τ with hP
  have hbase' : P (baseBits hμ wo wi (Sum.inl ⟨0, h0⟩) off) = 1 := hbase
  have hB : ∀ y, phaseBt wo wi (prodLinE rS isX wo wi h₁ h₃ δ)
      (-(prodLinE rS isX wo wi h₁ h₃ δ (Sum.inl ⟨0, h0⟩) * f4 off)) (prodAtt rS isX wo wi)
      (prodAtt rS isX wo wi (Sum.inl ⟨0, h0⟩) * off) off τ y =
      iPow (linDot wo wi (prodLinE rS isX wo wi h₁ h₃ δ) y) * P y := fun y =>
    phaseBt_even_eq C _ _ _ off τ _ l0 y
  -- the moves of the product with even scalars
  have m1 : ∀ y, P (qMove wo wi (.comm false false 0 false 0 0) y) =
      qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
        (.comm false false 0 false 0 0) * P y := fun y => by
    have e := hm (⟨0, by simp [prodRels]⟩ : Fin prodRels.length) y
    have hz : zSign (μ := C.μx) wo wi (.comm false false 0 false 0 0) y = 1 := rfl
    rw [← mul_one (qSign _ _ _ _ (.comm false false 0 false 0 0)), ← hz]
    exact e
  have m2 : ∀ y, P (qMove wo wi (.comm true true 0 false 1 0) y) =
      qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
        (.comm true true 0 false 1 0) * P y := fun y => by
    have e := hm (⟨1, by simp [prodRels]⟩ : Fin prodRels.length) y
    have hz : zSign (μ := C.μx) wo wi (.comm true true 0 false 1 0) y = 1 := rfl
    rw [← mul_one (qSign _ _ _ _ (.comm true true 0 false 1 0)), ← hz]
    exact e
  have m3 : ∀ y, P (qMove wo wi (.out true false 0 0 1) y) =
      qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
        (.out true false 0 0 1) * P y := fun y => by
    have e := hm (⟨2, by simp [prodRels]⟩ : Fin prodRels.length) y
    have hz : zSign (μ := C.μx) wo wi (.out true false 0 0 1) y = 1 := rfl
    rw [← mul_one (qSign _ _ _ _ (.out true false 0 0 1)), ← hz]
    exact e
  have t1 : ∀ y, iPow (linDot wo wi (prodLinE rS isX wo wi h₁ h₃ δ)
      (qMove wo wi (.comm false false 0 false 0 0) y)) = iPow (linDot wo wi (prodLinE rS isX wo wi h₁ h₃ δ) y) *
        iPow (2 * f4 0 + 2 * f4 (h₁ + prodD₁ rS isX δ)) := fun y =>
    linDot_even_toggle C _ hne0 (pairBits_qMove_comm hμ wo wi false false 0 false 0 0 h0 hi h20 h2i y) _ _ l0 li
  have t2 : ∀ y, iPow (linDot wo wi (prodLinE rS isX wo wi h₁ h₃ δ)
      (qMove wo wi (.comm true true 0 false 1 0) y)) = iPow (linDot wo wi (prodLinE rS isX wo wi h₁ h₃ δ) y) *
        iPow (2 * f4 (h₃ + prodD₃ rS isX δ) + 2 * f4 (h₁ + prodD₁ rS isX δ)) := fun y =>
    linDot_even_toggle C _ hne1 (pairBits_qMove_comm hμ wo wi true true 0 false 1 0 h1 hi h21 h2i y) _ _ l1 li
  have t3 : ∀ y, iPow (linDot wo wi (prodLinE rS isX wo wi h₁ h₃ δ)
      (qMove wo wi (.out true false 0 0 1) y)) = iPow (linDot wo wi (prodLinE rS isX wo wi h₁ h₃ δ) y) *
        iPow (2 * f4 0 + 2 * f4 (h₃ + prodD₃ rS isX δ)) := fun y =>
    linDot_even_toggle C _ hne.symm (pairBits_qMove_out hμ wo wi true false 0 0 1 h0 h1 h20 h21 y) _ _ l0 l1
  have s1 := qSign_comm_shift (rS := rS) (isX := isX) wo wi false false h₁ false 0 0 (posOut δ) (posIn δ) τ
  have s2 := qSign_comm_shift (rS := rS) (isX := isX) wo wi true true h₂ false 1 0 (posOut δ) (posIn δ) τ
  have s3 := qSign_out_shift (rS := rS) (isX := isX) wo wi true false h₃ 0 1 (posOut δ) (posIn δ) τ
  have d1 : posOut δ 0 * qCoef rS isX false wo 0 + posIn δ 0 * qCoef rS isX false wi 0 = prodD₁ rS isX δ := by
    rw [hδo0, zero_mul, zero_add]; rfl
  have d3 : posOut δ 0 * qCoef rS isX true wo 0 + posOut δ 1 * qCoef rS isX false wo 1 = prodD₃ rS isX δ := by
    rw [hδo0, zero_mul, zero_add]; rfl
  have d2 : posOut δ 1 * qCoef rS isX true wo 1 + posIn δ 0 * qCoef rS isX true wi 0 = prodD₂ rS isX δ := rfl
  rw [d1] at s1
  rw [d2] at s2
  rw [d3] at s3
  by_cases hc : ProdCons rS isX h₁ h₂ h₃ δ
  · refine Or.inl ⟨⟨fun (r : Fin (prodRelsE h₁ h₂ h₃).length) y => ?_, fun y hy => ?_⟩, ?_⟩
    · obtain ⟨r, hr⟩ := r
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by simp [prodRelsE] at hr; omega
      rcases hr' with rfl | rfl | rfl
      · change _ = (qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (posOut δ) τ) (qSecTmpl isX wi (posIn δ) τ)
          (.comm false false (2 * f4 h₁) false 0 0) * 1) * _
        change phaseBt _ _ _ _ _ _ _ _ (qMove wo wi (.comm false false 0 false 0 0) y) = _
        rw [hB, hB, t1, m1, s1, iPow_two_f4_eq (zero_add _)]
        ring
      · change _ = (qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (posOut δ) τ) (qSecTmpl isX wi (posIn δ) τ)
          (.comm true true (2 * f4 h₂) false 1 0) * 1) * _
        change phaseBt _ _ _ _ _ _ _ _ (qMove wo wi (.comm true true 0 false 1 0) y) = _
        rw [hB, hB, t2, m2, s2, iPow_two_f4_eq (fin2_cons hc)]
        ring
      · change _ = (qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (posOut δ) τ) (qSecTmpl isX wi (posIn δ) τ)
          (.out true false (2 * f4 h₃) 0 1) * 1) * _
        change phaseBt _ _ _ _ _ _ _ _ (qMove wo wi (.out true false 0 0 1) y) = _
        rw [hB, hB, t3, m3, s3, iPow_two_f4_eq (zero_add _)]
        ring
    · have hy' : ¬ bitSum wo wi y = off := hy
      simp only [phaseBt, hy', ↓reduceIte]
    · rw [hB, ← hbase']
      have hz : linDot wo wi (prodLinE rS isX wo wi h₁ h₃ δ) (baseBits hμ wo wi (Sum.inl ⟨0, h0⟩) off) = 0 := by
        have hb : ∀ q, pairBits wo wi (baseBits hμ wo wi (Sum.inl ⟨0, h0⟩) off) q =
            if q = Sum.inl ⟨0, h0⟩ then off else 0 := fun q =>
          pairBits_baseBits hμ wo wi _ (show C.μx (posLetter wo wi (Sum.inl ⟨0, h0⟩)) = 2 from h20) off q
        unfold linDot
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [hb q]
        split_ifs with hq
        · rw [hq, l0]
          exact zero_mul _
        · simp [f4]
      rw [hz, iPow_zero, one_mul]
  · refine Or.inr fun B hB' => ?_
    funext y
    have n1 := hB'.1 ⟨0, by simp [prodRelsE]⟩ y
    have n2 := hB'.1 ⟨1, by simp [prodRelsE]⟩ y
    have n3 := hB'.1 ⟨2, by simp [prodRelsE]⟩ (qMove wo wi (.comm false false 0 false 0 0) y)
    change B (qMove wo wi (.comm false false 0 false 0 0) y) =
      (qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (posOut δ) τ) (qSecTmpl isX wi (posIn δ) τ)
        (.comm false false (2 * f4 h₁) false 0 0) * 1) * B y at n1
    change B (qMove wo wi (.comm true true 0 false 1 0) y) =
      (qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (posOut δ) τ) (qSecTmpl isX wi (posIn δ) τ)
        (.comm true true (2 * f4 h₂) false 1 0) * 1) * B y at n2
    change B (qMove wo wi (.out true false 0 0 1) (qMove wo wi (.comm false false 0 false 0 0) y)) =
      (qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (posOut δ) τ) (qSecTmpl isX wi (posIn δ) τ)
        (.out true false (2 * f4 h₃) 0 1) * 1) * B (qMove wo wi (.comm false false 0 false 0 0) y) at n3
    rw [qMove_out_comm_prod C hμ h0 h1 hi h20 h21 h2i 0 0 0, n1, n2] at n3
    rw [s1, s2, s3] at n3
    -- the old signs satisfy the product law at the base point
    have o1 := m1 (baseBits hμ wo wi (Sum.inl ⟨0, h0⟩) off)
    have o2 := m2 (baseBits hμ wo wi (Sum.inl ⟨0, h0⟩) off)
    have o3 := m3 (qMove wo wi (.comm false false 0 false 0 0) (baseBits hμ wo wi (Sum.inl ⟨0, h0⟩) off))
    rw [qMove_out_comm_prod C hμ h0 h1 hi h20 h21 h2i 0 0 0, o1, o2, hbase'] at o3
    have hq : qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
        (.comm true true 0 false 1 0) =
        qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
          (.out true false 0 0 1) *
        qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
          (.comm false false 0 false 0 0) := by
      simpa using o3
    have hq1 : qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
        (.comm false false 0 false 0 0) ≠ 0 := by
      rw [qSign_tmpl_comm]
      exact mul_ne_zero (iPow_ne_zero _) (sgnOf_ne_zero _)
    have hq3 : qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
        (.out true false 0 0 1) ≠ 0 := by
      rw [qSign_tmpl_out]
      exact mul_ne_zero (iPow_ne_zero _) (sgnOf_ne_zero _)
    have e1 : iPow (2 * f4 h₁) * sgnOf (prodD₁ rS isX δ) = iPow (2 * f4 (h₁ + prodD₁ rS isX δ)) := by
      rw [sgnOf_eq_iPow, ← iPow_add, two_f4_add]
    have e2 : iPow (2 * f4 h₂) * sgnOf (prodD₂ rS isX δ) = iPow (2 * f4 (h₂ + prodD₂ rS isX δ)) := by
      rw [sgnOf_eq_iPow, ← iPow_add, two_f4_add]
    have e3 : iPow (2 * f4 h₃) * sgnOf (prodD₃ rS isX δ) = iPow (2 * f4 (h₃ + prodD₃ rS isX δ)) := by
      rw [sgnOf_eq_iPow, ← iPow_add, two_f4_add]
    rw [e1, e2, e3, hq] at n3
    have hE : iPow (2 * f4 (h₂ + prodD₂ rS isX δ)) - iPow (2 * f4 (h₃ + prodD₃ rS isX δ)) *
        iPow (2 * f4 (h₁ + prodD₁ rS isX δ)) ≠ 0 := by
      rw [sub_ne_zero, ← iPow_add]
      intro h
      exact fin2_cons_ne hc (iPow_inj h)
    have key : (qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
        (.out true false 0 0 1) *
        qSign (posRS rS wo) (posRS rS wi) (qSecTmpl isX wo (fun _ => 0) τ) (qSecTmpl isX wi (fun _ => 0) τ)
          (.comm false false 0 false 0 0)) *
        (iPow (2 * f4 (h₂ + prodD₂ rS isX δ)) - iPow (2 * f4 (h₃ + prodD₃ rS isX δ)) *
          iPow (2 * f4 (h₁ + prodD₁ rS isX δ))) * B y = 0 := by
      linear_combination n3
    rcases mul_eq_zero.mp key with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' (mul_ne_zero hq3 hq1)
      · exact absurd h' hE
    · exact h

end Phase

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
