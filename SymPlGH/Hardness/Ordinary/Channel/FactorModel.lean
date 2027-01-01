module

public import SymPlGH.Hardness.Ordinary.Channel.FactorLevel
public import SymPlGH.Hardness.Ordinary.Channel.Induction
public import SymPlGH.Evaluation.Parity.BTwoEntries

/-!
# The channel model of a top level

See Section 33. The tensor factors of a top level form a channel
model (`factorModel`): every factor carries its level (`Factor.level`), and a
split of the level of a factor composes with the factor into two factors of
the top level (`Factor.splitLeft`, `Factor.splitRight`): the new `W` is the
other split coordinate times the old `W`, the gauges multiply, and the
diagonal constant of the split is moved from one factor to the other.

**Theorem** (`bTwo_eq_one_of_top`): if the universal case of T69 holds at
every factor of a top level, then `B₂ ≡ 1` at the top level, and the triangle
slices of a normalized core commute (`triangleSlices_commute_of_top`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Factor

variable {Top : ChannelLevel ι}

/-- The all-ones matrix is available at every level: it is the support indicator of `B₂`. -/
theorem av_ones (Top : ChannelLevel ι) : Top.Av (indicator (Setoid.ker fun _ : ι => ())) := by
  have e : indicator (Setoid.ker fun _ : ι => ()) = supportInd (bTwoRe Top.H) := by
    ext y y'
    simp only [indicator, supportInd, Matrix.of_apply]
    rw [ite_eq_left (show (Setoid.ker fun _ : ι => ()) y y' from rfl),
      ite_eq_right (Top.bTwoRe_pos y y').ne']
  rw [e]
  exact Top.support_mem Top.bTwo_mem fun a b => (Top.bTwoRe_pos a b).le

/-- **The trivial factor** `H = H ⊗ [1]`. -/
def trivial (Top : ChannelLevel ι) : Factor Top ι where
  W := Unit
  form := {
    φ := (Equiv.prodPUnit ι).symm
    g := fun _ => 1
    U := Top.H
    V := fun _ _ => 1
    g_sq := fun _ => one_mul 1
    formula := fun y y' => by simp }
  U_diag := Top.diag
  W_diag := fun _ => rfl
  avEq := av_ones Top

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (F : Factor Top α)
  (S : SplitData F.level_core)

/-- The coordinates `y ↦ (a, (b, w))` of a split of a factor. -/
def splitLeftEquiv : ι ≃ S.α × (S.β × F.W) :=
  F.form.φ.trans ((Equiv.prodCongr S.φ (Equiv.refl F.W)).trans (Equiv.prodAssoc S.α S.β F.W))

/-- The coordinates `y ↦ (b, (a, w))` of a split of a factor. -/
def splitRightEquiv : ι ≃ S.β × (S.α × F.W) :=
  F.form.φ.trans ((Equiv.prodCongr (S.φ.trans (Equiv.prodComm S.α S.β)) (Equiv.refl F.W)).trans
    (Equiv.prodAssoc S.β S.α F.W))

/-- The right split of a nested factor has the stated coordinates. -/
theorem splitRightEquiv_apply (y : ι) :
    F.splitRightEquiv S y = ((S.φ (F.form.φ y).1).2, ((S.φ (F.form.φ y).1).1, (F.form.φ y).2)) :=
  rfl

/-- An entry of the top matrix factors through a nested tensor factor as a product of signs, the
    inner factors and the outer second factor. -/
theorem split_formula (y y' : ι) :
    Top.H y y' = (F.form.g y * S.g (F.form.φ y).1) * (F.form.g y' * S.g (F.form.φ y').1) *
      S.U (S.φ (F.form.φ y).1).1 (S.φ (F.form.φ y').1).1 *
      (S.V (S.φ (F.form.φ y).1).2 (S.φ (F.form.φ y').1).2 * F.form.V (F.form.φ y).2 (F.form.φ y').2) := by
  rw [F.form.formula]
  have := S.formula (F.form.φ y).1 (F.form.φ y').1
  change F.form.U _ _ = _ at this
  rw [this]; ring

/-- The combined sign of a nested factor squares to one. -/
theorem split_g_sq (y : ι) : (F.form.g y * S.g (F.form.φ y).1) * (F.form.g y * S.g (F.form.φ y).1) = 1 := by
  have h1 := F.form.g_sq y
  have h2 := S.g_sq (F.form.φ y).1
  linear_combination (S.g (F.form.φ y).1 * S.g (F.form.φ y).1) * h1 + h2

/-- **The left factor of a split of a factor.** -/
def splitLeft : Factor Top S.α where
  W := S.β × F.W
  nW := by
    obtain ⟨p⟩ := ‹Nonempty α›
    exact ⟨((S.φ p).2, Classical.arbitrary F.W)⟩
  form := {
    φ := F.splitLeftEquiv S
    g := fun y => F.form.g y * S.g (F.form.φ y).1
    U := S.U
    V := fun u v => S.V u.1 v.1 * F.form.V u.2 v.2
    g_sq := F.split_g_sq S
    formula := fun y y' => by rw [F.split_formula S]; rfl }
  U_diag := S.U_diag
  W_diag := fun u => by simp only [S.V_diag, F.W_diag, mul_one]
  avEq := by
    have key : ∀ y, (F.splitLeftEquiv S y).2 = ((S.φ (F.form.φ y).1).2, (F.form.φ y).2) :=
      fun y => rfl
    have e : indicator (Setoid.ker fun y => (F.splitLeftEquiv S y).2) =
        F.lift (indicator (Setoid.ker fun p => (S.φ p).2)) := by
      ext y y'
      simp only [indicator, Matrix.of_apply, lift_apply]
      have iff : (Setoid.ker fun y => (F.splitLeftEquiv S y).2) y y' ↔
          (S.φ (F.form.φ y).1).2 = (S.φ (F.form.φ y').1).2 ∧ (F.form.φ y).2 = (F.form.φ y').2 := by
        show (F.splitLeftEquiv S y).2 = (F.splitLeftEquiv S y').2 ↔ _
        rw [key, key, Prod.mk.injEq]
      have iff2 : (Setoid.ker fun p => (S.φ p).2) (F.form.φ y).1 (F.form.φ y').1 ↔
          (S.φ (F.form.φ y).1).2 = (S.φ (F.form.φ y').1).2 := Iff.rfl
      by_cases hw : (F.form.φ y).2 = (F.form.φ y').2
      · rw [ite_eq_left hw]
        by_cases hb : (S.φ (F.form.φ y).1).2 = (S.φ (F.form.φ y').1).2
        · rw [ite_eq_left (iff2.mpr hb), ite_eq_left (iff.mpr ⟨hb, hw⟩)]
        · rw [ite_eq_right (mt iff2.mp hb), ite_eq_right (fun h => hb (iff.mp h).1)]
      · rw [ite_eq_right hw, ite_eq_right (fun h => hw (iff.mp h).2)]
    rw [e]; exact S.avSnd

/-- **The right factor of a split of a factor.** -/
def splitRight : Factor Top S.β where
  W := S.α × F.W
  nW := by
    obtain ⟨p⟩ := ‹Nonempty α›
    exact ⟨((S.φ p).1, Classical.arbitrary F.W)⟩
  form := {
    φ := F.splitRightEquiv S
    g := fun y => F.form.g y * S.g (F.form.φ y).1
    U := S.V
    V := fun u v => S.U u.1 v.1 * F.form.V u.2 v.2
    g_sq := F.split_g_sq S
    formula := fun y y' => by
      rw [F.split_formula S]
      simp only [F.splitRightEquiv_apply]
      ring }
  U_diag := S.V_diag
  W_diag := fun u => by simp only [S.U_diag, F.W_diag, mul_one]
  avEq := by
    have key : ∀ y, (F.splitRightEquiv S y).2 = ((S.φ (F.form.φ y).1).1, (F.form.φ y).2) :=
      fun y => rfl
    have e : indicator (Setoid.ker fun y => (F.splitRightEquiv S y).2) =
        F.lift (indicator (Setoid.ker fun p => (S.φ p).1)) := by
      ext y y'
      simp only [indicator, Matrix.of_apply, lift_apply]
      have iff : (Setoid.ker fun y => (F.splitRightEquiv S y).2) y y' ↔
          (S.φ (F.form.φ y).1).1 = (S.φ (F.form.φ y').1).1 ∧ (F.form.φ y).2 = (F.form.φ y').2 := by
        show (F.splitRightEquiv S y).2 = (F.splitRightEquiv S y').2 ↔ _
        rw [key, key, Prod.mk.injEq]
      have iff2 : (Setoid.ker fun p => (S.φ p).1) (F.form.φ y).1 (F.form.φ y').1 ↔
          (S.φ (F.form.φ y).1).1 = (S.φ (F.form.φ y').1).1 := Iff.rfl
      by_cases hw : (F.form.φ y).2 = (F.form.φ y').2
      · rw [ite_eq_left hw]
        by_cases hb : (S.φ (F.form.φ y).1).1 = (S.φ (F.form.φ y').1).1
        · rw [ite_eq_left (iff2.mpr hb), ite_eq_left (iff.mpr ⟨hb, hw⟩)]
        · rw [ite_eq_right (mt iff2.mp hb), ite_eq_right (fun h => hb (iff.mp h).1)]
      · rw [ite_eq_right hw, ite_eq_right (fun h => hw (iff.mp h).2)]
    rw [e]; exact S.avFst

end Factor

/-- **The channel model of the factors of a top level.** -/
def factorModel (Top : ChannelLevel ι)
    (univ : ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (F : Factor Top α), F.UniversalAt) :
    ChannelModel where
  Good := fun {α} _ _ U => Nonempty α ∧ ∃ F : Factor Top α, F.form.U = U
  level := fun {α} _ _ _ h => by
    have := h.1
    exact h.2.choose.level_core
  level_H := fun {α} _ _ _ h => by
    have := h.1
    exact h.2.choose_spec
  split := fun {α} _ _ _ h S => by
    have := h.1
    have nα : Nonempty S.α := ⟨(S.φ (Classical.arbitrary α)).1⟩
    have nβ : Nonempty S.β := ⟨(S.φ (Classical.arbitrary α)).2⟩
    exact ⟨⟨nα, h.2.choose.splitLeft S, rfl⟩, ⟨nβ, h.2.choose.splitRight S, rfl⟩⟩
  universal := fun {α} _ _ _ h => by
    have := h.1
    exact fun {R} hR symm pd pos d => h.2.choose.universal_level (univ _) hR symm pd pos d

/-- **(Theorem 33.4) at a top level**: the universal case at every factor gives `B₂ ≡ 1`. -/
theorem bTwo_eq_one_of_top (Top : ChannelLevel ι) [Nonempty ι]
    (univ : ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (F : Factor Top α), F.UniversalAt) :
    ∀ a b, bTwo Top.H a b = 1 :=
  bTwo_eq_one_of_good (factorModel Top univ) _ rfl ⟨inferInstance, Factor.trivial Top, rfl⟩

/-- **(Theorem 33.4) at a normalized core**: if a level on the classes has the core
of an ordinary lift as its matrix and the universal case holds at its factors, the mixed
triangle matrices of the core commute (the input of Theorem 33.4 and Lemma 35.5). -/
theorem triangleSlices_commute_of_top {q : ℕ} {D : Fin q → Fin q → ℂ}
    (L : SymPlGH.Assembly.OrdinaryLift D) (hdiag : ∀ a, L.core a a = 1)
    (Top : ChannelLevel (Fin L.order)) (hTop : Top.H = L.core)
    (univ : ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (F : Factor Top α), F.UniversalAt)
    (a b : Fin L.order) :
    Commute ((SymPlGH.Evaluation.Parity.triangleDataOfLift L hdiag).U a)
      ((SymPlGH.Evaluation.Parity.triangleDataOfLift L hdiag).U b) := by
  have : Nonempty (Fin L.order) := ⟨a⟩
  have h : ∀ x y, bTwo Top.H x y = 1 := bTwo_eq_one_of_top Top univ
  refine TriangleBridge.commute_of_bTwo (SymPlGH.Evaluation.Parity.triangleDataOfLift L hdiag)
    (fun x y => ?_) a b
  have hH : (SymPlGH.Evaluation.Parity.triangleDataOfLift L hdiag).H = Top.H := hTop.symm
  rw [hH]
  exact h x y

end SymPlGH.Hardness.Ordinary.Channel
