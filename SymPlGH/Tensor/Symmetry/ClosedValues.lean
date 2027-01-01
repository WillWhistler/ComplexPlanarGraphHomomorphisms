module

public import SymPlGH.Tensor.Symmetry.Brauer
public import SymPlGH.Tensor.Symmetry.Flatten

/-!
# Matched states in two categories at once

Theorem 13.32: each closed oriented component contributes `n`
for its label; the induction covers mixed labels, with caps joining only matching opposite
orientations.

Two symmetric categories `C₁`, `C₂` with exchanged duals `D₁`, `D₂` on the same letters and the
same loop values are compared. A pair of states `f₁`, `f₂` on the same word is *matched*
(`Matched2`) if both are the same multiple of the matched states of one list of pairs and one
permutation of the legs. Matched pairs are kept by permutations of the legs (`Matched2.perm`),
by a cup on top (`Matched2.cupTop`), by bubblings (`Matched2.insertTop`) and by a cap on the two
top legs (`Matched2.capW`). The last is the induction of the text: the top pair of the state is
peeled (`ExchangedDuals.stateMor_peel`); according to where its two legs were bubbled the cap
closes a loop, joins two pairs by a snake, or passes below both legs to the smaller state.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Equiv

universe u₁ v₁ u₂ v₂ u v w

variable {I : Type w}
variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁] [SymmetricCategory C₁]
  [Preadditive C₁] [Linear ℂ C₁] [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory C₂] [SymmetricCategory C₂]
  [Preadditive C₂] [Linear ℂ C₂] [MonoidalPreadditive C₂] [MonoidalLinear ℂ C₂]
variable {V₁ : I × Bool → C₁} {V₂ : I × Bool → C₂}
variable (D₁ : ExchangedDuals V₁) (D₂ : ExchangedDuals V₂)

/-- **Matched pairs of states**: the same multiple of the matched states of the same list of
pairs and the same permutation, in the two categories. -/
def Matched2 {n : ℕ} (w : Wd (I × Bool) n) (f₁ : 𝟙_ C₁ ⟶ word V₁ n w)
    (f₂ : 𝟙_ C₂ ⟶ word V₂ n w) : Prop :=
  ∃ (c : ℂ) (m : ℕ) (ps : Wd (I × Bool) m) (σ : Perm (Fin (dbl m)))
    (h : (⟨dbl m, Wd.tgt (dbl m) (std m ps) σ⟩ : Σ n, Wd (I × Bool) n) = ⟨n, w⟩),
    f₁ = c • (D₁.stateMor m ps σ ≫ sigCast V₁ h) ∧ f₂ = c • (D₂.stateMor m ps σ ≫ sigCast V₂ h)

variable {D₁ D₂}

namespace Matched2

/-- A scalar multiple of a matched state pair, transported along an equality of words, is matched. -/
theorem intro (m : ℕ) (ps : Wd (I × Bool) m) (σ : Perm (Fin (dbl m))) (c : ℂ)
    {w : Wd (I × Bool) (dbl m)} (hw : Wd.tgt (dbl m) (std m ps) σ = w) :
    Matched2 D₁ D₂ w (c • (D₁.stateMor m ps σ ≫ castW V₁ hw))
      (c • (D₂.stateMor m ps σ ≫ castW V₂ hw)) :=
  ⟨c, m, ps, σ, by rw [hw], rfl, rfl⟩

/-- The two standard state morphisms for the same pairing data and permutation are matched. -/
theorem state (m : ℕ) (ps : Wd (I × Bool) m) (σ : Perm (Fin (dbl m))) :
    Matched2 D₁ D₂ (Wd.tgt (dbl m) (std m ps) σ) (D₁.stateMor m ps σ) (D₂.stateMor m ps σ) := by
  have := intro (D₁ := D₁) (D₂ := D₂) m ps σ 1 rfl
  simpa using this

/-- Matched pairs stay matched when transported along an equality of length-indexed words. -/
theorem sigma {n n' : ℕ} {w : Wd (I × Bool) n} {w' : Wd (I × Bool) n'}
    {f₁ : 𝟙_ C₁ ⟶ word V₁ n w} {f₂ : 𝟙_ C₂ ⟶ word V₂ n w} (hm : Matched2 D₁ D₂ w f₁ f₂)
    (h' : (⟨n, w⟩ : Σ n, Wd (I × Bool) n) = ⟨n', w'⟩) :
    Matched2 D₁ D₂ w' (f₁ ≫ sigCast V₁ h') (f₂ ≫ sigCast V₂ h') := by
  obtain ⟨c, m, ps, σ, h, rfl, rfl⟩ := hm
  refine ⟨c, m, ps, σ, h.trans h', ?_, ?_⟩ <;>
    simp [sigCast, Linear.smul_comp]

/-- Matched pairs stay matched when transported along an equality of words. -/
theorem cast {n : ℕ} {w w' : Wd (I × Bool) n}
    {f₁ : 𝟙_ C₁ ⟶ word V₁ n w} {f₂ : 𝟙_ C₂ ⟶ word V₂ n w} (hm : Matched2 D₁ D₂ w f₁ f₂)
    (h' : w = w') : Matched2 D₁ D₂ w' (f₁ ≫ castW V₁ h') (f₂ ≫ castW V₂ h') := by
  subst h'; simpa using hm

/-- Matched pairs stay matched after multiplying both by the same scalar. -/
theorem smul {n : ℕ} {w : Wd (I × Bool) n}
    {f₁ : 𝟙_ C₁ ⟶ word V₁ n w} {f₂ : 𝟙_ C₂ ⟶ word V₂ n w} (hm : Matched2 D₁ D₂ w f₁ f₂)
    (k : ℂ) : Matched2 D₁ D₂ w (k • f₁) (k • f₂) := by
  obtain ⟨c, m, ps, σ, h, rfl, rfl⟩ := hm
  exact ⟨k * c, m, ps, σ, h, by rw [smul_smul], by rw [smul_smul]⟩

/-- A permutation of the legs keeps matched pairs. -/
theorem perm {n : ℕ} {w : Wd (I × Bool) n}
    {f₁ : 𝟙_ C₁ ⟶ word V₁ n w} {f₂ : 𝟙_ C₂ ⟶ word V₂ n w} (hm : Matched2 D₁ D₂ w f₁ f₂)
    (τ : Perm (Fin n)) :
    Matched2 D₁ D₂ (Wd.tgt n w τ) (f₁ ≫ permMor D₁.S n w τ) (f₂ ≫ permMor D₂.S n w τ) := by
  obtain ⟨c, m, ps, σ, h, rfl, rfl⟩ := hm
  obtain ⟨rfl, hw⟩ := Sigma.mk.inj_iff.mp h
  cases hw
  simp only [sigCast, eqToHom_refl, Category.comp_id, Linear.smul_comp]
  rw [D₁.stateMor_perm, D₂.stateMor_perm]
  exact intro m ps (τ * σ) c _

/-- A cup on top keeps matched pairs. -/
theorem cupTop {n : ℕ} {w : Wd (I × Bool) n}
    {f₁ : 𝟙_ C₁ ⟶ word V₁ n w} {f₂ : 𝟙_ C₂ ⟶ word V₂ n w} (hm : Matched2 D₁ D₂ w f₁ f₂)
    (a : I × Bool) :
    Matched2 D₁ D₂ (n := n + 2) ((w, a), bar a) (f₁ ≫ D₁.cupTop w a)
      (f₂ ≫ D₂.cupTop w a) := by
  obtain ⟨c, m, ps, σ, h, rfl, rfl⟩ := hm
  obtain ⟨rfl, hw⟩ := Sigma.mk.inj_iff.mp h
  cases hw
  simp only [sigCast, eqToHom_refl, Category.comp_id, Linear.smul_comp]
  rw [D₁.stateMor_cupTop, D₂.stateMor_cupTop]
  exact intro (m + 1) (ps, a) (extPerm (extPerm σ)) c _

/-- A bubbling keeps matched pairs. -/
theorem bubble {n k : ℕ} (hk : k ≤ n) {w : Wd (I × Bool) n} {a : I × Bool}
    {f₁ : 𝟙_ C₁ ⟶ word V₁ (n + 1) ((w, a) : Wd (I × Bool) (n + 1))}
    {f₂ : 𝟙_ C₂ ⟶ word V₂ (n + 1) ((w, a) : Wd (I × Bool) (n + 1))}
    (hm : Matched2 D₁ D₂ (n := n + 1) (w, a) f₁ f₂) :
    Matched2 D₁ D₂ (Wd.insTop n k a w) (f₁ ≫ Symmetry.insertTop D₁.S n k w a)
      (f₂ ≫ Symmetry.insertTop D₂.S n k w a) := by
  rw [insertTop_eq_permMor D₁.S n k hk, insertTop_eq_permMor D₂.S n k hk,
    ← Category.assoc, ← Category.assoc]
  exact (hm.perm _).cast _

/-- A bubbling below the top letter keeps matched pairs. -/
theorem bubble_whisker {n k : ℕ} (hk : k ≤ n) {w : Wd (I × Bool) n} {a b : I × Bool}
    {f₁ : 𝟙_ C₁ ⟶ word V₁ (n + 2) (((w, a), b) : Wd (I × Bool) (n + 2))}
    {f₂ : 𝟙_ C₂ ⟶ word V₂ (n + 2) (((w, a), b) : Wd (I × Bool) (n + 2))}
    (hm : Matched2 D₁ D₂ (n := n + 2) ((w, a), b) f₁ f₂) :
    Matched2 D₁ D₂ (n := n + 2) (Wd.insTop n k a w, b) (f₁ ≫ (Symmetry.insertTop D₁.S n k w a ▷ V₁ b))
      (f₂ ≫ (Symmetry.insertTop D₂.S n k w a ▷ V₂ b)) := by
  have e₁ := permMor_extPerm D₁.S (n + 1) (((w, a), b) : Wd (I × Bool) (n + 2))
    (topCycle (⟨n - k, by omega⟩ : Fin (n + 1)))
  have e₂ := permMor_extPerm D₂.S (n + 1) (((w, a), b) : Wd (I × Bool) (n + 2))
    (topCycle (⟨n - k, by omega⟩ : Fin (n + 1)))
  rw [insertTop_eq_permMor D₁.S n k hk, insertTop_eq_permMor D₂.S n k hk, comp_whiskerRight,
    comp_whiskerRight, castW_whiskerRight, castW_whiskerRight]
  have q₁ : (permMor D₁.S (n + 1) ((w, a) : Wd (I × Bool) (n + 1))
      (topCycle (⟨n - k, by omega⟩ : Fin (n + 1))) ▷ V₁ b) =
      permMor D₁.S (n + 2) (((w, a), b) : Wd (I × Bool) (n + 2))
        (extPerm (topCycle (⟨n - k, by omega⟩ : Fin (n + 1)))) ≫
        castW V₁ (tgt_extPerm (n + 1) (((w, a), b) : Wd (I × Bool) (n + 2)) _).symm := by
    rw [e₁]; simp
  have q₂ : (permMor D₂.S (n + 1) ((w, a) : Wd (I × Bool) (n + 1))
      (topCycle (⟨n - k, by omega⟩ : Fin (n + 1))) ▷ V₂ b) =
      permMor D₂.S (n + 2) (((w, a), b) : Wd (I × Bool) (n + 2))
        (extPerm (topCycle (⟨n - k, by omega⟩ : Fin (n + 1)))) ≫
        castW V₂ (tgt_extPerm (n + 1) (((w, a), b) : Wd (I × Bool) (n + 2)) _).symm := by
    rw [e₂]; simp
  rw [q₁, q₂]
  simp only [Category.assoc, castW_trans]
  rw [← Category.assoc f₁, ← Category.assoc f₂]
  exact (hm.perm _).cast _

/-- A cup on top with its two legs bubbled keeps matched pairs. -/
theorem ins2 {n : ℕ} {P : Wd (I × Bool) n} {f₁ : 𝟙_ C₁ ⟶ word V₁ n P}
    {f₂ : 𝟙_ C₂ ⟶ word V₂ n P} (hm : Matched2 D₁ D₂ P f₁ f₂) (a : I × Bool) {k1 k2 : ℕ}
    (hk1 : k1 ≤ n + 1) (hk2 : k2 ≤ n) :
    Matched2 D₁ D₂ (Wd.insTop (n + 1) k1 (bar a) (Wd.insTop n k2 a P))
      (f₁ ≫ D₁.ins2 n P a k1 k2) (f₂ ≫ D₂.ins2 n P a k1 k2) := by
  simp only [ExchangedDuals.ins2, ← Category.assoc]
  exact ((hm.cupTop a).bubble_whisker hk2).bubble hk1

end Matched2

variable (D₁ D₂) in
/-- Caps on the two top legs keep matched pairs of states of length `n + 2`. -/
def CapClosed (n : ℕ) : Prop :=
  ∀ (W : Wd (I × Bool) (n + 2)) (h : W.1.2 = bar W.2) (f₁ : 𝟙_ C₁ ⟶ word V₁ (n + 2) W)
    (f₂ : 𝟙_ C₂ ⟶ word V₂ (n + 2) W), Matched2 D₁ D₂ W f₁ f₂ →
    Matched2 D₁ D₂ W.1.1 (f₁ ≫ D₁.capW n W h) (f₂ ≫ D₂.capW n W h)

/-- **The cap after a cup and two bubblings**: the loop, the four snakes and the passage of the
cap below both legs. -/
theorem ins2_capW (hloop : D₁.loop = D₂.loop) {n : ℕ}
    (ih : ∀ n', n' + 2 = n → CapClosed D₁ D₂ n') {P : Wd (I × Bool) n}
    {f₁ : 𝟙_ C₁ ⟶ word V₁ n P} {f₂ : 𝟙_ C₂ ⟶ word V₂ n P} (hm : Matched2 D₁ D₂ P f₁ f₂)
    (a : I × Bool) {k1 k2 : ℕ} (hk1 : k1 ≤ n + 1) (hk2 : k2 ≤ n)
    (h : (Wd.insTop (n + 1) k1 (bar a) (Wd.insTop n k2 a P)).1.2 =
      bar (Wd.insTop (n + 1) k1 (bar a) (Wd.insTop n k2 a P)).2) :
    Matched2 D₁ D₂ (Wd.insTop (n + 1) k1 (bar a) (Wd.insTop n k2 a P)).1.1
      (f₁ ≫ D₁.ins2 n P a k1 k2 ≫ D₁.capW n _ h) (f₂ ≫ D₂.ins2 n P a k1 k2 ≫ D₂.capW n _ h) := by
  rcases k1 with _ | _ | k1
  · rcases k2 with _ | k2
    · rw [D₁.step00, D₂.step00, hloop]
      simp only [Linear.comp_smul, Category.comp_id]
      exact hm.smul _
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨Q, y⟩ := P
      obtain rfl : y = a := (show y = bar (bar a) from h).trans (bar_bar a)
      rw [D₁.step0k, D₂.step0k]
      exact hm.bubble (by omega)
  · rcases k2 with _ | k2
    · rw [D₁.step10, D₂.step10, hloop]
      simp only [Linear.comp_smul, Category.comp_id]
      exact hm.smul _
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨Q, y⟩ := P
      obtain rfl : y = a := by
        have := congrArg bar (show bar a = bar y from h)
        simpa using this.symm
      rw [D₁.step1k, D₂.step1k]
      exact hm.bubble (by omega)
  · rcases k2 with _ | _ | k2
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨Q, y⟩ := P
      obtain rfl : y = bar a := h
      rw [D₁.stepk0, D₂.stepk0]
      exact hm.bubble (by omega)
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨Q, y⟩ := P
      obtain rfl : y = bar a := by
        have := congrArg bar (show a = bar y from h)
        simpa using this.symm
      rw [D₁.stepk1, D₂.stepk1]
      exact hm.bubble (by omega)
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      obtain ⟨⟨R, z⟩, y⟩ := P
      obtain rfl : z = bar y := h
      have key := (ih n' rfl _ rfl _ _ hm).ins2 (k1 := k1) (k2 := k2) a (by omega) (by omega)
      rw [D₁.stepkk, D₂.stepkk, D₁.capTop_eq_capW, D₂.capTop_eq_capW]
      simp only [Category.assoc] at key ⊢
      exact key

/-- **A cap on the two top legs keeps matched pairs** (the matching calculation). -/
theorem cap_closed (hloop : D₁.loop = D₂.loop) : ∀ n, CapClosed D₁ D₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W h f₁ f₂ hm
  obtain ⟨c, m, ps, σ, hs, rfl, rfl⟩ := hm
  obtain ⟨hn, hw⟩ := Sigma.mk.inj_iff.mp hs
  cases m with
  | zero => simp [dbl] at hn
  | succ m =>
    obtain rfl : n = dbl m := by simp only [dbl] at hn; omega
    cases hw
    simp only [sigCast, eqToHom_refl, Category.comp_id, Linear.smul_comp]
    refine Matched2.smul ?_ c
    have key := ins2_capW hloop (fun n' hn' => ih n' (by omega))
      (Matched2.state (D₁ := D₁) (D₂ := D₂) m ps.1 (restPerm (restPerm σ))) ps.2
      (Nat.sub_le _ _) (Nat.sub_le _ _) h
    rw [D₁.stateMor_peel, D₂.stateMor_peel]
    simp only [Category.assoc] at key ⊢
    exact key

/-- When the two loop values agree, capping the last two letters of matched pairs gives matched
    pairs. -/
theorem Matched2.capW (hloop : D₁.loop = D₂.loop) {n : ℕ} {W : Wd (I × Bool) (n + 2)}
    {f₁ : 𝟙_ C₁ ⟶ word V₁ (n + 2) W} {f₂ : 𝟙_ C₂ ⟶ word V₂ (n + 2) W}
    (hm : Matched2 D₁ D₂ W f₁ f₂) (h : W.1.2 = bar W.2) :
    Matched2 D₁ D₂ W.1.1 (f₁ ≫ D₁.capW n W h) (f₂ ≫ D₂.capW n W h) :=
  cap_closed hloop n W h f₁ f₂ hm

/-- **Closed values agree**: a matched pair of states of the empty word is one scalar in both
categories. -/
theorem Matched2.closed {f₁ : 𝟙_ C₁ ⟶ word V₁ 0 PUnit.unit} {f₂ : 𝟙_ C₂ ⟶ word V₂ 0 PUnit.unit}
    (hm : Matched2 D₁ D₂ (n := 0) PUnit.unit f₁ f₂) :
    ∃ c : ℂ, f₁ = c • 𝟙 _ ∧ f₂ = c • 𝟙 _ := by
  obtain ⟨c, m, ps, σ, hs, rfl, rfl⟩ := hm
  obtain ⟨hn, hw⟩ := Sigma.mk.inj_iff.mp hs
  cases m with
  | zero =>
    refine ⟨c, ?_, ?_⟩ <;> simp [sigCast, ExchangedDuals.stateMor, ExchangedDuals.cupWord, permMor]
  | succ m => simp [dbl] at hn

end SymPlGH.Tensor.Symmetry
