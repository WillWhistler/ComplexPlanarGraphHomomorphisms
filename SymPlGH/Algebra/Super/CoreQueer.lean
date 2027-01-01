module

public import SymPlGH.Algebra.Super.CoreMatrix

/-!
# (S2) The queer-type case of the classification

Data: an even projection `f ∈ A` and an odd self-adjoint `j ∈ A` with `j² = f`, `f j = j f = j`,
`f A f = ℂ f + ℂ j`; an even family `g_i ∈ A f` with `g_iᴴ g_j = δ_{ij} f`, `A f` spanned by the
`g_i` and the `g_i j`; an isometry `V` with even columns and `V Vᴴ + j V Vᴴ j = f`. With
`J 0 = f`, `J 1 = j`, the unitary `W = [g_i J_s V]_{(i,s)}` carries `A` onto `M_k ⊗ Cl_1 ⊗ 1_m`
(`queer_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators Kronecker

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-- `J 0 = f`, `J 1 = j`. -/
def jSel (f j : Matrix n n ℂ) (s : Fin 2) : Matrix n n ℂ := if s = 0 then f else j

/-- **The queer-type case.** -/
theorem queer_core {A : GradedStarSub par} (hA : GradedSimple A) {f j : Matrix n n ℂ}
    (hfA : f ∈ A.carrier) (hff : f * f = f) (hfh : fᴴ = f) (hf0 : f ≠ 0) (hfhom : IsHom par 0 f)
    (hjA : j ∈ A.carrier) (hjhom : IsHom par 1 j) (hjh : jᴴ = j) (hjj : j * j = f) (hfj : f * j = j)
    (hjf : j * f = j)
    (corner : ∀ x ∈ A.carrier, ∃ a b : ℂ, f * x * f = a • f + b • j) {k m : ℕ}
    (g : Fin k → Matrix n n ℂ) (gA : ∀ i, g i ∈ A.carrier) (ghom : ∀ i, IsHom par 0 (g i))
    (gf : ∀ i, g i * f = g i) (gorth : ∀ i l, (g i)ᴴ * g l = if i = l then f else 0)
    (gspan : ∀ u ∈ A.carrier, u * f = u →
      ∃ c d : Fin k → ℂ, u = ∑ i, c i • g i + ∑ i, d i • (g i * j))
    (V : Matrix n (Fin m) ℂ) (Viso : Vᴴ * V = 1) (Vproj : V * Vᴴ + j * (V * Vᴴ) * j = f)
    (fV : f * V = V) (Veven : ∀ a μ, V a μ ≠ 0 → par a = 0) :
    let W := blockCols fun is : Fin k × Fin 2 => g is.1 * jSel f j is.2 * V
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ a l, W a l ≠ 0 → par a = ((l.1.2 : ℕ) : ZMod 2) + (fun _ : Fin m => (0 : ZMod 2)) l.2) ∧
      (fun x => Wᴴ * x * W) '' (A.carrier : Set (Matrix n n ℂ)) = queerModel k m := by
  intro W
  have Jh : ∀ s, (jSel f j s)ᴴ = jSel f j s := by
    intro s; unfold jSel; split_ifs <;> assumption
  have Jprod : ∀ s t, jSel f j s * f * jSel f j t = if s = t then f else j := by
    intro s t
    fin_cases s <;> fin_cases t <;> simp [jSel, hff, hfj, hjf, hjj]
  have Jprodj : ∀ s t, jSel f j s * j * jSel f j t = if s = t then j else f := by
    intro s t
    fin_cases s <;> fin_cases t <;> simp [jSel, hff, hfj, hjf, hjj]
  have VjV : Vᴴ * j * V = 0 := by
    ext μ ν
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h1 : V a μ = 0
    · simp [h1]
    by_cases h2 : V b ν = 0
    · simp [h2]
    by_cases h3 : j a b = 0
    · simp [h3]
    exfalso
    have e1 := Veven a μ h1
    have e2 := Veven b ν h2
    have e3 := hjhom a b h3
    rw [e1, e2, add_zero] at e3
    exact absurd e3 (by decide)
  have VfV : Vᴴ * f * V = 1 := by rw [Matrix.mul_assoc, fV, Viso]
  -- the conjugated corner
  have corner2 : ∀ (Y : Matrix n n ℂ) (a b : ℂ) (i l : Fin k) (s t : Fin 2),
      (g i)ᴴ * Y * g l = a • f + b • j →
      (g i * jSel f j s * V)ᴴ * Y * (g l * jSel f j t * V) = (if s = t then a else b) • 1 := by
    intro Y a b i l s t h
    have e : (g i * jSel f j s * V)ᴴ * Y * (g l * jSel f j t * V) =
        Vᴴ * (jSel f j s * ((g i)ᴴ * Y * g l) * jSel f j t) * V := by
      simp only [conjTranspose_mul, Jh, Matrix.mul_assoc]
    rw [e, h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Jprod, Jprodj]
    split_ifs
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, VfV, VjV, smul_zero, add_zero]
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, VjV, VfV, smul_zero, zero_add]
  have gh : ∀ i, (g i)ᴴ = f * (g i)ᴴ := by
    intro i; conv_lhs => rw [← gf i]
    rw [conjTranspose_mul, hfh]
  have gorthJ : ∀ i l s t, (g i * jSel f j s)ᴴ * (g l * jSel f j t) =
      if i = l then (if s = t then f else j) else 0 := by
    intro i l s t
    rw [conjTranspose_mul, Jh, Matrix.mul_assoc, ← Matrix.mul_assoc (g i)ᴴ, gorth]
    split_ifs with h1 h2
    · rw [← Matrix.mul_assoc, Jprod, ite_eq_left h2]
    · rw [← Matrix.mul_assoc, Jprod, ite_eq_right h2]
    · simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨⟨i, s⟩, μ⟩ ⟨⟨l, t⟩, ν⟩
    rw [blockCols_gram]
    have e : (g i * jSel f j s * V)ᴴ * (g l * jSel f j t * V) =
        Vᴴ * ((g i * jSel f j s)ᴴ * (g l * jSel f j t)) * V := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [e, gorthJ, Matrix.one_apply]
    by_cases h1 : i = l
    · subst h1
      by_cases h2 : s = t
      · subst h2; simp [VfV, Matrix.one_apply]
      · simp [h2, VjV, Prod.ext_iff]
    · simp [h1, Prod.ext_iff]
  · rw [blockCols_range, Fintype.sum_prod_type]
    have inner : ∀ i, ∑ s : Fin 2, g i * jSel f j s * V * (g i * jSel f j s * V)ᴴ = g i * (g i)ᴴ := by
      intro i
      rw [Fin.sum_univ_two]
      simp only [jSel, conjTranspose_mul, hfh, hjh, Fin.isValue, ite_true,
        show (1 : Fin 2) ≠ 0 by decide, ite_false]
      have e1 : g i * f * V * (Vᴴ * (f * (g i)ᴴ)) = g i * (V * Vᴴ) * (g i)ᴴ := by
        rw [gf, ← gh i]; simp only [Matrix.mul_assoc]
      have e2 : g i * j * V * (Vᴴ * (j * (g i)ᴴ)) = g i * (j * (V * Vᴴ) * j) * (g i)ᴴ := by
        simp only [Matrix.mul_assoc]
      rw [e1, e2, ← Matrix.add_mul, ← Matrix.mul_add, Vproj, gf]
    simp only [inner]
    refine sum_g_eq_one hA hfA hff hf0 g gA (fun i => ⟨_, ghom i⟩) gf fun u hu huf => ?_
    obtain ⟨c, d, rfl⟩ := gspan u hu huf
    have Pg : ∀ l, (∑ i, g i * (g i)ᴴ) * g l = g l := by
      intro l
      rw [Finset.sum_mul, Finset.sum_eq_single l]
      · rw [Matrix.mul_assoc, gorth, ite_eq_left rfl, gf]
      · intro i _ hi; rw [Matrix.mul_assoc, gorth, ite_eq_right hi, Matrix.mul_zero]
      · simp
    rw [Matrix.mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by rw [Matrix.mul_smul, Pg]
    · exact Finset.sum_congr rfl fun l _ => by rw [Matrix.mul_smul, ← Matrix.mul_assoc, Pg]
  · intro a l hW
    obtain ⟨⟨i, s⟩, μ⟩ := l
    change (g i * jSel f j s * V) a μ ≠ 0 at hW
    have hom : IsHom par ((s : ℕ) : ZMod 2) (g i * jSel f j s) := by
      fin_cases s
      · simpa [jSel] using (ghom i).mul hfhom
      · simpa [jSel] using (ghom i).mul hjhom
    rw [Matrix.mul_apply] at hW
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW
    have h1 := hom a c (left_ne_zero_of_mul hc)
    have h2 := Veven c μ (right_ne_zero_of_mul hc)
    simp only [add_zero]
    rw [h2, add_zero] at h1
    exact h1
  · ext X
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hc : ∀ i l, ∃ a b : ℂ, (g i)ᴴ * x * g l = a • f + b • j := by
        intro i l
        obtain ⟨a, b, hab⟩ := corner ((g i)ᴴ * x * g l)
          (A.carrier.mul_mem (A.carrier.mul_mem (A.star_mem _ (gA i)) hx) (gA l))
        refine ⟨a, b, ?_⟩
        have e : (g i)ᴴ * x * g l = f * ((g i)ᴴ * x * g l) * f := by
          conv_lhs => rw [gh i, ← gf l]
          simp only [Matrix.mul_assoc]
        rw [e, hab]
      choose Y Z hYZ using hc
      refine ⟨Matrix.of Y, Matrix.of Z, ?_⟩
      ext ⟨⟨i, s⟩, μ⟩ ⟨⟨l, t⟩, ν⟩
      show ((blockCols fun is : Fin k × Fin 2 => g is.1 * jSel f j is.2 * V)ᴴ * x *
        blockCols fun is : Fin k × Fin 2 => g is.1 * jSel f j is.2 * V) ((i, s), μ) ((l, t), ν) = _
      rw [blockCols_conj, corner2 x (Y i l) (Z i l) i l s t (hYZ i l), Matrix.smul_apply, smul_eq_mul,
        kroneckerMap_apply, Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply]
      fin_cases s <;> fin_cases t <;> simp
    · rintro ⟨Y, Z, rfl⟩
      refine ⟨∑ i, ∑ l, (Y i l • (g i * (g l)ᴴ) + Z i l • (g i * j * (g l)ᴴ)), ?_, ?_⟩
      · exact A.carrier.sum_mem fun i _ => A.carrier.sum_mem fun l _ => A.carrier.add_mem
          (A.carrier.smul_mem (A.carrier.mul_mem (gA i) (A.star_mem _ (gA l))) _)
          (A.carrier.smul_mem (A.carrier.mul_mem (A.carrier.mul_mem (gA i) hjA) (A.star_mem _ (gA l))) _)
      · ext ⟨⟨i', s⟩, μ⟩ ⟨⟨l', t⟩, ν⟩
        have h : (g i')ᴴ * (∑ i, ∑ l, (Y i l • (g i * (g l)ᴴ) + Z i l • (g i * j * (g l)ᴴ))) * g l' =
            Y i' l' • f + Z i' l' • j := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i']
          · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single l']
            · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.smul_mul]
              congr 2
              · rw [← Matrix.mul_assoc, gorth, ite_eq_left rfl, Matrix.mul_assoc, gorth, ite_eq_left rfl, hff]
              · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, gorth, ite_eq_left rfl, Matrix.mul_assoc,
                  gorth, ite_eq_left rfl, hfj, hjf]
            · intro l _ hl
              rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.smul_mul]
              simp only [Matrix.mul_assoc, gorth, ite_eq_right hl, Matrix.mul_zero, smul_zero, add_zero]
            · simp
          · intro i _ hi
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_eq_zero fun l _ => ?_
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.smul_mul]
            simp only [← Matrix.mul_assoc, gorth, ite_eq_right (Ne.symm hi), Matrix.zero_mul, smul_zero,
              add_zero]
          · simp
        show ((blockCols fun is : Fin k × Fin 2 => g is.1 * jSel f j is.2 * V)ᴴ *
          (∑ i, ∑ l, (Y i l • (g i * (g l)ᴴ) + Z i l • (g i * j * (g l)ᴴ))) *
          blockCols fun is : Fin k × Fin 2 => g is.1 * jSel f j is.2 * V) ((i', s), μ) ((l', t), ν) = _
        rw [blockCols_conj, corner2 _ (Y i' l') (Z i' l') i' l' s t h, Matrix.smul_apply, smul_eq_mul,
          kroneckerMap_apply, Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply]
        fin_cases s <;> fin_cases t <;> simp

end SymPlGH.Algebra.Super
