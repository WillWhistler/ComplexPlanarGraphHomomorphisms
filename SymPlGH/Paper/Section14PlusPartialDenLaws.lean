module

public import SymPlGH.Paper.Section14PlusPartialDen

/-!
# Identities in the summed term at the unit (proof of Lemma 14.36, with Lemma 14.43)

The summed term at the unit of a part with no prescribed code is the conjugate of its value (`partDen_free`), so parts
with no prescribed code and equal values are interchangeable (`partDen_free_congr`), and a part of value one between
equal words is a unit:

* `partDen_comp_one_right`, `partDen_comp_one_left`: composing with a part of value one with no prescribed code;
* `partDen_tensor_one_right`, `partDen_tensor_one_left`: the tensor product with a part of value one on the empty
  word with no prescribed code, the words read through `u ++ [] = u` and `[] ++ u = u`.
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

local notation "𝐃" => partDen R laws dim σ P mat B Θ code hr

/-- **Parts with no prescribed code and equal values have equal summed terms at the unit.** -/
theorem partDen_free_congr (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H) {u v : List (Fin n)} {e e' : Expr S u v}
    (h : Expr.value dim mat e = Expr.value dim mat e') :
    𝐃 ρ e (fun _ => none) = 𝐃 ρ e' (fun _ => none) := by
  rw [partDen_free R laws dim σ P mat B Θ code hr complete readers_complete,
    partDen_free R laws dim σ P mat B Θ code hr complete readers_complete, h]

/-- A part of value one between equal words with no prescribed code is the identity at the unit. -/
theorem partDen_free_one (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H) {v : List (Fin n)} {g : Expr S v v} (hg : Expr.value dim mat g = 1) :
    𝐃 ρ g (fun _ => none) = 1 := by
  rw [partDen_free R laws dim σ P mat B Θ code hr complete readers_complete, hg, conjugate_one]

/-- **Composing after a part of value one** with no prescribed code. -/
theorem partDen_comp_one_right (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H) {u v : List (Fin n)} (f : Expr S u v) (g : Expr S v v)
    (hg : Expr.value dim mat g = 1) (c : ℕ → Option (Fin d)) (h0 : c 0 = none) (hR : ∀ j, cArmR f c j = none) :
    𝐃 ρ (Expr.comp f g) c = 𝐃 ρ f (cArmL f c) := by
  rw [partDen_comp R laws dim σ P mat B Θ code hr complete ρ f g c h0, show cArmR f c = fun _ => none from funext hR,
    partDen_free_one R laws dim σ P mat B Θ code hr complete readers_complete ρ hg, Matrix.one_mul]

/-- **Composing before a part of value one** with no prescribed code. -/
theorem partDen_comp_one_left (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H) {u w : List (Fin n)} (f : Expr S u u) (g : Expr S u w)
    (hf : Expr.value dim mat f = 1) (c : ℕ → Option (Fin d)) (h0 : c 0 = none) (hL : ∀ j, cArmL f c j = none) :
    𝐃 ρ (Expr.comp f g) c = 𝐃 ρ g (cArmR f c) := by
  rw [partDen_comp R laws dim σ P mat B Θ code hr complete ρ f g c h0, show cArmL f c = fun _ => none from funext hL,
    partDen_free_one R laws dim σ P mat B Θ code hr complete readers_complete ρ hf, Matrix.mul_one]

/-- The index of `u ++ []` read as an index of `u`. -/
def appendNilEquiv (u : List (Fin n)) : WordIdx dim (u ++ []) ≃ WordIdx dim u :=
  (appendEquiv dim u []).trans (Equiv.prodPUnit _)

/-- The index of `[] ++ u` read as an index of `u`. -/
def nilAppendEquiv (u : List (Fin n)) : WordIdx dim ([] ++ u) ≃ WordIdx dim u :=
  (appendEquiv dim [] u).trans (Equiv.punitProd _)

/-- **The tensor product with a part of value one on the empty word** on the right, with no prescribed code there: the
summed term at the unit of the left arm, read through `u ++ [] = u`. -/
theorem partDen_tensor_one_right (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H) {u v : List (Fin n)} (f : Expr S u v) (g : Expr S [] [])
    (hg : Expr.value dim mat g = 1) (c : ℕ → Option (Fin d)) (h0 : c 0 = none) (hR : ∀ j, cArmR f c j = none) :
    𝐃 ρ (Expr.tensor f g) c =
      (𝐃 ρ f (cArmL f c)).submatrix (Equiv.prodCongr (Equiv.refl _) (appendNilEquiv dim v))
        (Equiv.prodCongr (Equiv.refl _) (appendNilEquiv dim u)) := by
  rw [partDen_tensor R laws dim σ P mat B Θ code hr complete ρ f g c h0, show cArmR f c = fun _ => none from funext hR]
  have hX : atUnit (R.regAlgebra laws) (partTerm code hr (R.regAlgebra laws) dim σ P mat
      (fun t g => R.conjResolution (B t) g) Θ ρ g (fun _ => none)) = 1 :=
    partDen_free_one R laws dim σ P mat B Θ code hr complete readers_complete ρ hg
  have hP : wordPassageAt σ P u (leftLift σ (u ++ []) ρ) = wordPassageAt σ P u (leftLift σ u (leftLift σ [] ρ)) := by
    simp
  rw [hP]
  ext ⟨p₁, pv⟩ ⟨q₁, qu⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, appendNilEquiv,
    Equiv.trans_apply, Equiv.prodPUnit_apply]
  generalize appendEquiv dim v [] pv = a
  generalize appendEquiv dim u [] qu = b
  obtain ⟨a, ⟨⟩⟩ := a
  obtain ⟨b, ⟨⟩⟩ := b
  simp only [tensorConjAt, Matrix.of_apply, hX, leftLift_nil]
  have h1 : ∀ x₂ x₁ : R.Reg, (1 : Matrix (R.Reg × WordIdx dim []) (R.Reg × WordIdx dim []) L.K) (x₂, PUnit.unit)
      (x₁, PUnit.unit) = if x₂ = x₁ then 1 else 0 := by
    intro x₂ x₁
    simp [Matrix.one_apply]
  simp only [h1, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : 𝐃 ρ f (cArmL f c) = 𝐃 ρ f (cArmL f c) * (wordPassageAt σ P u (leftLift σ u ρ)).cinv *
      (wordPassageAt σ P u (leftLift σ u ρ)).c := by
    rw [Matrix.mul_assoc, RefPassage.cinv_c, Matrix.mul_one]
  rw [h2, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

/-- **The tensor product with a part of value one on the empty word** on the left, with no prescribed code there: the
summed term at the unit of the right arm, read through `[] ++ u = u`. -/
theorem partDen_tensor_one_left (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H) {u v : List (Fin n)} (f : Expr S [] []) (g : Expr S u v)
    (hf : Expr.value dim mat f = 1) (c : ℕ → Option (Fin d)) (h0 : c 0 = none) (hL : ∀ j, cArmL f c j = none) :
    𝐃 ρ (Expr.tensor f g) c =
      (𝐃 ρ g (cArmR f c)).submatrix (Equiv.prodCongr (Equiv.refl _) (nilAppendEquiv dim v))
        (Equiv.prodCongr (Equiv.refl _) (nilAppendEquiv dim u)) := by
  rw [partDen_tensor R laws dim σ P mat B Θ code hr complete ρ f g c h0, show cArmL f c = fun _ => none from funext hL]
  have hZ : atUnit (R.regAlgebra laws) (partTerm code hr (R.regAlgebra laws) dim σ P mat
      (fun t g => R.conjResolution (B t) g) Θ (leftLift σ v ρ) f (fun _ => none)) = 1 :=
    partDen_free_one R laws dim σ P mat B Θ code hr complete readers_complete (leftLift σ v ρ) hf
  ext ⟨p₁, pv⟩ ⟨q₁, qu⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, nilAppendEquiv,
    Equiv.trans_apply, Equiv.punitProd_apply]
  simp only [tensorConjAt, Matrix.of_apply, hZ, Matrix.one_mul, wordPassageAt, RefPassage.trivial, Fintype.sum_unique]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single q₁ (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_eq_single p₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rfl

end SymPlGH.Paper.Section14Record
