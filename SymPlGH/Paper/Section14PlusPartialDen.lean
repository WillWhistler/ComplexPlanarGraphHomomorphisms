module

public import SymPlGH.Paper.Section14PlusPartialTerm
public import SymPlGH.Evaluation.Odd.Record.LeftLinear

/-!
# The summed term at the unit (proof of Lemma 14.36, with Lemma 14.43)

With the resolution of every node read through a matrix on the second factor, as in the lifted record, every term
with lifts is left-linear (`RecordDatum.liftTerm_leftLinear`), and so is the summed term at prescribed codes
(`partTerm_leftLinear`): it is the left extension of its value at the unit (`partDen`). At the unit the rules of the
summed term are plain:

* `partDen_comp`: the value at the unit of a composite is the product of the values of its arms;
* `partDen_tensor`: that of a tensor product is the tensor rule at two lifts of the values of its arms;
* `partDen_free`: with no prescribed code, it is the conjugate of the value by the passages of its words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators Kronecker

attribute [local instance] Classical.propDecidable

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
  {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {H : Type} [Group H] (σ : Fin n → H)
  (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
  (B : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ}
  (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- The summed term at the resolutions read through `B`. -/
local notation "𝐏𝐓" => partTerm code hr (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) Θ

theorem leftLinear_sum {Y V ι : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype ι]
    (M : ι → Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) (h : ∀ i, R.LeftLinear (M i)) :
    R.LeftLinear (∑ i, M i) := by
  intro x
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i x

theorem leftLinear_ite {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] (p : Prop) [Decidable p]
    {M : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K} (h : R.LeftLinear M) :
    R.LeftLinear (if p then M else 0) := by
  split_ifs
  · exact h
  · intro x
    rw [Matrix.zero_mul, Matrix.mul_zero]

/-- **The summed term is left-linear.** -/
theorem partTerm_leftLinear (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (c : ℕ → Option (Fin d)) :
    R.LeftLinear (𝐏𝐓 ρ e c) :=
  leftLinear_sum R _ fun _ => leftLinear_ite R _ (liftTerm_leftLinear laws dim σ P mat B readers Θ ρ e _)

/-- **The summed term at the unit.** -/
def partDen (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (c : ℕ → Option (Fin d)) :
    Matrix (R.Reg × WordIdx dim v) (R.Reg × WordIdx dim u) L.K :=
  atUnit (R.regAlgebra laws) (𝐏𝐓 ρ e c)

/-- **The summed term is the left extension of its value at the unit.** -/
theorem partTerm_eq_leftExtend (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (c : ℕ → Option (Fin d)) :
    𝐏𝐓 ρ e c = leftExtend (R.regAlgebra laws) (partDen R laws dim σ P mat B Θ code hr ρ e c) :=
  eq_leftExtend_atUnit laws (partTerm_leftLinear R laws dim σ P mat B Θ code hr ρ e c)

/-- **The value at the unit of a composite** whose root carries no prescribed code is the product of those of its
arms. -/
theorem partDen_comp (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1) (ρ : H) {u v w : List (Fin n)}
    (f : Expr S u v) (g : Expr S v w) (c : ℕ → Option (Fin d)) (h0 : c 0 = none) :
    partDen R laws dim σ P mat B Θ code hr ρ (Expr.comp f g) c =
      partDen R laws dim σ P mat B Θ code hr ρ g (cArmR f c) *
        partDen R laws dim σ P mat B Θ code hr ρ f (cArmL f c) := by
  unfold partDen
  rw [partTerm_comp code hr _ dim σ P mat _ Θ complete ρ f g c h0,
    partTerm_eq_leftExtend R laws dim σ P mat B Θ code hr ρ g, compNode_leftExtend, atUnit_leftExtend,
    atUnit_leftExtend]

theorem atUnit_submatrix {Y V Y' V' : Type} [Fintype Y] [Fintype V] [Fintype Y'] [Fintype V']
    (M : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) (eV : V' ≃ V) (eY : Y' ≃ Y) :
    atUnit (R.regAlgebra laws) (M.submatrix (Equiv.prodCongr (Equiv.refl _) eV)
        (Equiv.prodCongr (Equiv.refl _) eY)) =
      (atUnit (R.regAlgebra laws) M).submatrix (Equiv.prodCongr (Equiv.refl _) eV)
        (Equiv.prodCongr (Equiv.refl _) eY) := by
  ext p q
  rfl

/-- **The value at the unit of a tensor product** whose root carries no prescribed code is the tensor rule at two lifts
of the summed terms of its arms (which reads them at the unit), the first arm at the left lift. -/
theorem partDen_tensor (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1) (ρ : H) {u v u' v' : List (Fin n)}
    (f : Expr S u v) (g : Expr S u' v') (c : ℕ → Option (Fin d)) (h0 : c 0 = none) :
    partDen R laws dim σ P mat B Θ code hr ρ (Expr.tensor f g) c =
      (tensorConjAt (R.regAlgebra laws) (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
          (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
          (𝐏𝐓 (leftLift σ v' ρ) f (cArmL f c)) (𝐏𝐓 ρ g (cArmR f c))).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim u u')) := by
  unfold partDen
  rw [partTerm_tensor code hr _ dim σ P mat _ Θ complete ρ f g c h0, atUnit_submatrix, tensorNodeAt,
    atUnit_leftExtend]

/-- **With no prescribed code** the value at the unit is the conjugate of the value by the passages of its words at
their lifts. -/
theorem partDen_free (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H) {u v : List (Fin n)} (e : Expr S u v) :
    partDen R laws dim σ P mat B Θ code hr ρ e (fun _ => none) =
      conjugate (wordPassageAt σ P u (leftLift σ u ρ)) (wordPassageAt σ P v (leftLift σ v ρ))
        (Expr.value dim mat e) := by
  unfold partDen
  rw [partTerm_free code hr _ dim σ P mat _ Θ complete readers_complete ρ e, completion_eq_leftExtend,
    atUnit_leftExtend]

end SymPlGH.Paper.Section14Record
