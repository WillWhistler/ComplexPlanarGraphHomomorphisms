module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLegSupport
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# The turned action of a state read at a point (Lemma 15.17)

See Lemma 15.17 (the turned action `κ = ρ c` of the host on `Sᵛ`), Lemma 15.17 (the right leg
acts on `Sᵛ` at the matching cut), Lemma 15.17.

Through a reading at the points of a reference, a state `y : 𝟙 → H` acting on a word `Wᵛ` through a right action `r`,
`ρ⁻¹ (Wᵛ ◁ y) r`, reads at the point `t` as `Σ_(s, a) ŷ(s, a) r_t(a) B_(s t)`: the point passes `Wᵛ` from `t` to `s`,
where the state is read, with the block `B_(s t)` of the passage (`rd_turn_eq_sum`). When the right action lands in
the cut `Q_t = B_(t₀ t)` of the copied point `t₀`, `r_t(a) = Q_t X_a Q_t`, the blocks of one column of the magic
passage are orthogonal and only `s = t₀` survives: the state is read at the copied point for every `t`, and the turned
action at `t` is `Q_t X_(ŷ(t₀)) Q_t` (`rd_turn_of_cut`). A right action ending in a map `e` of `Wᵛ` read as the cut is
confined on the left to the cut, so its reading is its cut reading (`rd_eq_cutRAct_of_end`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

namespace PtRead

/-- **A map ending in a map read as an idempotent cut is confined on the left to the cut**, so its reading is its cut
reading: if `r = k ≫ e` with `e_t = Q` and `Q Q = Q`, then `r_t = Q r_t`. -/
theorem rd_eq_cutRAct_of_end {Wd X₁ : C} {k : Wd ⊗ X₁ ⟶ Wd} {e : Wd ⟶ Wd} (hk : K.act k) (he : K.act e)
    (t₀ t : K.Pt) (her : ∀ y y', K.rd e (t, y) (t, y') = K.passCut Wd t₀ t y y')
    (hQ : K.passCut Wd t₀ t * K.passCut Wd t₀ t = K.passCut Wd t₀ t) (a : K.ι X₁) (y' y : K.ι Wd) :
    K.cutRAct (k ≫ e) t₀ (t, a) y' y = K.rd (k ≫ e) (t, y') (t, K.pt Wd X₁ y a) := by
  have h1 : ∀ y'' w, K.rd (k ≫ e) (t, y'') w = ∑ y₃, K.passCut Wd t₀ t y'' y₃ * K.rd k (t, y₃) w := by
    intro y'' w
    rw [K.rd_comp hk he, Matrix.mul_apply, K.sum_pair,
      Finset.sum_eq_single t (fun s _ hs => Finset.sum_eq_zero fun x _ => by
        rw [K.rd_diag he _ _ (Ne.symm hs), zero_mul]) (by simp)]
    exact Finset.sum_congr rfl fun y₃ _ => by rw [her]
  have hc : K.cutRAct (k ≫ e) t₀ (t, a) y' y =
      ∑ y₃, K.passCut Wd t₀ t y' y₃ * K.rd (k ≫ e) (t, y₃) (t, K.pt Wd X₁ y a) := by
    unfold cutRAct passCut
    exact Finset.sum_congr rfl fun y₃ _ => by rw [Finset.sum_mul]
  rw [hc, h1]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₄ _ => ?_
  have e2 := congrFun (congrFun hQ y') y₄
  rw [Matrix.mul_apply] at e2
  rw [← e2, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y₃ _ => by ring

variable {Wv H : C}

end PtRead

end SymPlGH.Evaluation.Odd.Chains
