module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPatterns

/-!
# Good port data of the atoms of type Q

See Lemma 17.27.

Port data of an atom with output `wo` and input `wi` (a list of port laws and a hub) are **good** (`PortGood`) when the
hub has two bits or no port has, the moves of the port laws toggle the hub with every other port of two bits, and
every nonzero bit block of a matrix satisfying the port laws has the sector of its hub plus the offset of the port at
every port of type `X`. The
four port patterns give good data: a pair (`pairGood`), a product (`prod_good`), a cap (`cap_good`) and a single live
port or none (`single_good`, `dead_good`), when the letters of type `X` have two bits and the other letters carry the
sector `0`.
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

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool) (isX : Fin n → Prop) [DecidablePred isX]

/-- **Good port data** of an atom (Lemma 17.27, type Q): the hub reaches the bit pairs, and nonzero bit blocks carry
the sector of the hub plus the offset `δ` at the ports of type `X`. -/
structure PortGood (wo wi : List (Fin n)) (rels : List QRel) (hub : Fin wo.length ⊕ Fin wi.length)
    (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) : Prop where
  live : C.μx (posLetter wo wi hub) = 2 ∨ ∀ p, ¬ C.μx (posLetter wo wi p) = 2
  move : ∀ p, C.μx (posLetter wo wi p) = 2 → p ≠ hub → ∃ m : Fin rels.length,
    ∀ (x : WordIdx C.μx wo × WordIdx C.μx wi) q, pairBits wo wi (qMove wo wi rels[m] x) q =
      pairBits wo wi x q + (if q = hub then 1 else 0) + (if q = p then 1 else 0)
  sec : ∀ (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) (j : WordIdx C.dim₀ wo)
    (i : WordIdx C.dim₀ wi), (∀ r ∈ rels, KHolds C sec rS X r) → bitBlk C.sp X j i ≠ 0 → ∀ p,
      isX (posLetter wo wi p) →
        Sum.elim (fun p : Fin wo.length => posSec sec wo p j) (fun p : Fin wi.length => posSec sec wi p i) p =
          Sum.elim (fun p : Fin wo.length => posSec sec wo p j) (fun p : Fin wi.length => posSec sec wi p i) hub + δ p

/-- **The offsets of a pair**: `0` at the hub, `d` elsewhere. -/
def pairδ {wo wi : List (Fin n)} (hub : Fin wo.length ⊕ Fin wi.length) (d : Fin 2) :
    Fin wo.length ⊕ Fin wi.length → Fin 2 :=
  fun p => if p = hub then 0 else d

/-- If `a + b = d` in `Fin 2` then `a = b + d` and `b = a + d`. -/
theorem fin2_pair {a b d : Fin 2} (h : a + b = d) : a = b + d ∧ b = a + d := by
  subst h
  constructor <;> revert a b <;> decide

variable (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hXμ : ∀ x, isX x → C.μx x = 2)
  (hsec0 : ∀ x t, ¬ isX x → sec x t = 0)

include hsec0 in
/-- The position sector vanishes at letters that are not odd. -/
theorem posSec_zero_of_not (w : List (Fin n)) (m : ℕ) (hm : m < w.length) (hx : ¬ isX (w[m]'hm))
    (j : WordIdx C.dim₀ w) : posSec sec w m j = 0 := by
  obtain ⟨t, ht⟩ := posSec_lt sec w m hm j
  rw [ht, hsec0 _ t hx]

include hμ hXμ hsec0 in
/-- **A pair gives good port data**, with the hub at either of its ports and the offset half the difference of the
exponents at the other. -/
theorem pairGood {wo wi : List (Fin n)} (P₁ Q₁ P₂ Q₂ : Bool) (hPQ : (P₁ = false ∧ Q₁ = false ∧ P₂ = true ∧ Q₂ = true) ∨
      (P₁ = false ∧ Q₁ = true ∧ P₂ = true ∧ Q₂ = false)) (e₁ e₂ : Fin 4) (z : Bool) (m m' : ℕ) (hm : m < wo.length)
    (hm' : m' < wi.length)
    (hlv : (C.μx (wo[m]'hm) = 2 ∧ C.μx (wi[m']'hm') = 2) ∨ (¬ C.μx (wo[m]'hm) = 2 ∧ ¬ C.μx (wi[m']'hm') = 2))
    (hdead : ∀ p, p ≠ Sum.inl ⟨m, hm⟩ → p ≠ Sum.inr ⟨m', hm'⟩ → ¬ C.μx (posLetter wo wi p) = 2) (side : Bool)
    (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (hδ₀ : δ (if side then Sum.inl ⟨m, hm⟩ else Sum.inr ⟨m', hm'⟩) = 0)
    (hδ₁ : δ (if side then Sum.inr ⟨m', hm'⟩ else Sum.inl ⟨m, hm⟩) = eHalf (e₁ - e₂)) :
    PortGood C sec rS isX wo wi (pairRels P₁ Q₁ P₂ Q₂ e₁ e₂ z m m')
      (if side then Sum.inl ⟨m, hm⟩ else Sum.inr ⟨m', hm'⟩) δ := by
  refine ⟨?_, ?_, ?_⟩
  · rcases hlv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      cases side
      · exact h2
      · exact h1
    · right
      intro p
      by_cases e1 : p = Sum.inl ⟨m, hm⟩
      · subst e1
        exact h1
      by_cases e2 : p = Sum.inr ⟨m', hm'⟩
      · subst e2
        exact h2
      exact hdead p e1 e2
  · intro p hp hph
    rcases hlv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact pair_hmove hμ P₁ Q₁ P₂ Q₂ e₁ e₂ z m m' hm hm' h1 h2 hdead side p hp hph
    · exfalso
      by_cases e1 : p = Sum.inl ⟨m, hm⟩
      · subst e1
        exact h1 hp
      by_cases e2 : p = Sum.inr ⟨m', hm'⟩
      · subst e2
        exact h2 hp
      exact hdead p e1 e2 hp
  · intro X j i hX hne p hp
    have hs := pair_sec C sec rS X P₁ Q₁ P₂ Q₂ hPQ e₁ e₂ z m m' hX j i hne
    obtain ⟨h1, h2⟩ := fin2_pair hs
    have hlive := hXμ _ hp
    have hpm : p = Sum.inl ⟨m, hm⟩ ∨ p = Sum.inr ⟨m', hm'⟩ := by
      by_contra hc
      push Not at hc
      exact hdead p hc.1 hc.2 hlive
    rcases hpm with rfl | rfl <;> cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hδ₀ hδ₁ ⊢ <;>
      first | (rw [hδ₀, add_zero]) | (rw [hδ₁]; first | exact h1 | exact h2)

include hμ hXμ hsec0 in
/-- **A product gives good port data** with the hub at its first output, when its second output and its input are
not both of type `X`. -/
theorem prod_good {wo wi : List (Fin n)} (h0 : 0 < wo.length) (h1 : 1 < wo.length) (hi : 0 < wi.length)
    (h20 : C.μx (wo[0]'h0) = 2) (h21 : C.μx (wo[1]'h1) = 2) (h2i : C.μx (wi[0]'hi) = 2)
    (hdead : ∀ p, p ≠ Sum.inl ⟨0, h0⟩ → p ≠ Sum.inl ⟨1, h1⟩ → p ≠ Sum.inr ⟨0, hi⟩ → ¬ C.μx (posLetter wo wi p) = 2)
    (hXX : ¬ isX (wo[1]'h1) ∨ ¬ isX (wi[0]'hi)) :
    PortGood C sec rS isX wo wi prodRels (Sum.inl ⟨0, h0⟩) fun _ => 0 := by
  refine ⟨Or.inl h20, prod_hmove hμ h0 h1 hi h20 h21 h2i hdead, ?_⟩
  intro X j i hX hne p hp
  simp only [add_zero]
  have hs := prod_sec C sec rS hμ X h0 h1 hi h20 h21 h2i hX j i hne
  have hpm : p = Sum.inl ⟨0, h0⟩ ∨ p = Sum.inl ⟨1, h1⟩ ∨ p = Sum.inr ⟨0, hi⟩ := by
    by_contra hc
    push Not at hc
    exact hdead p hc.1 hc.2.1 hc.2.2 (hXμ _ hp)
  rcases hpm with rfl | rfl | rfl
  · rfl
  · have hi0 : ¬ isX (wi[0]'hi) := hXX.resolve_left (by simpa [posLetter] using hp)
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hs, posSec_zero_of_not C sec isX hsec0 wi 0 hi hi0 i, add_zero]
  · have ho1 : ¬ isX (wo[1]'h1) := hXX.resolve_right (by simpa [posLetter] using hp)
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hs, posSec_zero_of_not C sec isX hsec0 wo 1 h1 ho1 j, zero_add]

include hμ hXμ in
/-- **A cap gives good port data** with the hub at its first input. -/
theorem cap_good {wo wi : List (Fin n)} (h0 : 0 < wi.length) (h1 : 1 < wi.length)
    (h20 : C.μx (wi[0]'h0) = 2) (h21 : C.μx (wi[1]'h1) = 2)
    (hdead : ∀ p, p ≠ Sum.inr ⟨0, h0⟩ → p ≠ Sum.inr ⟨1, h1⟩ → ¬ C.μx (posLetter wo wi p) = 2) :
    PortGood C sec rS isX wo wi capRels (Sum.inr ⟨0, h0⟩) fun _ => 0 := by
  refine ⟨Or.inl h20, cap_hmove hμ h0 h1 h20 h21 hdead, ?_⟩
  intro X j i hX hne p hp
  simp only [add_zero]
  have hs := cap_sec C sec rS X hX j i hne
  have hpm : p = Sum.inr ⟨0, h0⟩ ∨ p = Sum.inr ⟨1, h1⟩ := by
    by_contra hc
    push Not at hc
    exact hdead p hc.1 hc.2 (hXμ _ hp)
  rcases hpm with rfl | rfl
  · rfl
  · simp [hs]

include hXμ in
/-- **A single live port gives good port data** with the hub there. -/
theorem single_good {wo wi : List (Fin n)} (rels : List QRel) (hub : Fin wo.length ⊕ Fin wi.length)
    (h2 : C.μx (posLetter wo wi hub) = 2) (hdead : ∀ p, p ≠ hub → ¬ C.μx (posLetter wo wi p) = 2) :
    PortGood C sec rS isX wo wi rels hub fun _ => 0 := by
  refine ⟨Or.inl h2, single_hmove rels hub hdead, ?_⟩
  intro X j i _ _ p hp
  simp only [add_zero]
  by_cases e : p = hub
  · rw [e]
  · exact absurd (hXμ _ hp) (hdead p e)

include hXμ in
/-- **Port data with no live port are good.** -/
theorem dead_good {wo wi : List (Fin n)} (rels : List QRel) (hub : Fin wo.length ⊕ Fin wi.length)
    (hdead : ∀ p, ¬ C.μx (posLetter wo wi p) = 2) : PortGood C sec rS isX wo wi rels hub fun _ => 0 := by
  refine ⟨Or.inr hdead, fun p hp => absurd hp (hdead p), ?_⟩
  intro X j i _ _ p hp
  exact absurd (hXμ _ hp) (hdead p)

section Family

variable {A : Type} {inp out : A → List (Fin n)}
  (Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ)
  (rels : A → List QRel) (hub : ∀ k, Fin (out k).length ⊕ Fin (inp k).length)
  (δ : ∀ k, Fin (out k).length ⊕ Fin (inp k).length → Fin 2)
  (hgood : ∀ k, PortGood C sec rS isX (out k) (inp k) (rels k) (hub k) (δ k)) (off : A → J₀ → J₀ → Fin 2)

end Family

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
