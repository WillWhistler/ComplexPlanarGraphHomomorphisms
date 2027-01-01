module

public import SymPlGH.Problem.GridMomentTieWeights

/-!
# The tied Fourier support of a character mixture

Reading the Walsh eigenvalue at the zero site detects every
character occurring in the active mixture. In a tied tensor,
the nonzero eigenvalues form a coordinate product set. Equality
of all tie weights then forces a common character.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube character bitCharacter character_orthogonality character_zero character_symm)
open scoped Classical BigOperators Matrix

variable {e : ℕ} {A G : Type}

/-- Read the multiplicity of one active character by a Walsh test
at the zero site. All the active weights have one common scalar. -/
theorem gridCharacterMixture_zeroWalsh
    (S : Matrix (Cube e) (Cube e) ℂ) (active : Finset A) (h : A → Cube e) (scale : ℂ)
    (read : ∀ s t, S s t = scale * ∑ a ∈ active, (character (h a) s : ℂ) * (character (h a) t : ℂ))
    (b : Cube e) :
    (∑ y : Cube e, S (fun _ => false) y * (character b y : ℂ)) =
      scale * (2 : ℂ)^e * ((active.filter (fun a => h a = b)).card : ℂ) := by
  have zeroRead (a : Cube e) : character a (fun _ => false) = 1 := by
    rw [character_symm,character_zero]
  simp only [read,zeroRead,Complex.ofReal_one,one_mul]
  have localProduct (y : Cube e) :
      (scale * ∑ a ∈ active, (character (h a) y : ℂ)) * (character b y : ℂ) =
        scale * ∑ a ∈ active, (character (h a) y : ℂ) * (character b y : ℂ) := by
    rw [mul_assoc,Finset.sum_mul]
  simp only [localProduct,← Finset.mul_sum]
  rw [Finset.sum_comm]
  have orthogonal (a : A) :
      (∑ y : Cube e, (character (h a) y : ℂ) * (character b y : ℂ)) =
        if h a = b then (2 : ℂ) ^ e else 0 := by
    have exactRead := congrArg Complex.ofReal (character_orthogonality (h a) b)
    simp only [Complex.ofReal_sum,Complex.ofReal_mul] at exactRead
    rw [exactRead]
    split_ifs <;> simp
  simp only [orthogonal,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,
    nsmul_eq_mul]
  ring

/-- A tied two-entry tensor has a coordinate product of Walsh
eigenvalues with the same two coefficients throughout each tie. -/
theorem gridTiedTensor_zeroWalsh
    (S : Matrix (Cube e) (Cube e) ℂ) (group : Fin e → G) (a b : G → ℂ)
    (read : ∀ s t, S s t = ∏ j, if s j = t j then a (group j) else b (group j))
    (h : Cube e) :
    (∑ y : Cube e, S (fun _ => false) y * (character h y : ℂ)) =
      ∏ j, (a (group j) + (if h j then -b (group j) else b (group j))) := by
  simp only [read,character,Complex.ofReal_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin e) (v : Bool) =>
    (if false = v then a (group j) else b (group j)) * (bitCharacter (h j) v : ℂ))]
  apply Finset.prod_congr rfl
  intro j _
  cases h j <;> simp [bitCharacter,add_comm]

private theorem tieWeight_update_ne (group : Fin e → G) (h : Cube e) (j : Fin e) (b : Bool)
    (different : h j ≠ b) :
    tieWeight group (group j) h ≠ tieWeight group (group j) (Function.update h j b) := by
  let inc (y : Cube e) (i : Fin e) : ℕ := if group i = group j ∧ y i = true then 1 else 0
  have form (y : Cube e) : tieWeight group (group j) y = ∑ i : Fin e, inc y i := by
    unfold tieWeight
    exact (Finset.sum_boole (R := ℕ) (fun (i : Fin e) => group i = group j ∧ y i = true) Finset.univ).symm
  let t := Function.update h j b
  have except :
      (∑ i ∈ Finset.univ.erase j, inc h i) = ∑ i ∈ Finset.univ.erase j, inc t i := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold inc t
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have old := Finset.sum_erase_add Finset.univ (inc h) (Finset.mem_univ j)
  have new := Finset.sum_erase_add Finset.univ (inc t) (Finset.mem_univ j)
  rw [← form] at old new
  rw [← except] at new
  intro eq
  change tieWeight group (group j) h = tieWeight group (group j) t at eq
  have sameInc : inc h j = inc t j := by omega
  have bits (x : Cube e) : inc x j = if x j = true then 1 else 0 := by simp [inc]
  rw [bits,bits,show t j = b from Function.update_self _ _ _] at sameInc
  cases hx : h j <;> cases b <;> simp_all

/-- In a coordinate product set, a supported update at one
coordinate changes its tie weight. Thus a product support with
constant tie weights has at most one point. -/
theorem eq_of_equalTieWeights_on_productSupport {K : Type} [Field K]
    (group : Fin e → G) (factor : G → Bool → K)
    (weight : ∀ s t : Cube e, (∏ j, factor (group j) (s j)) ≠ 0 →
      (∏ j, factor (group j) (t j)) ≠ 0 → ∀ g, tieWeight group g s = tieWeight group g t)
    (s t : Cube e) (sLive : (∏ j, factor (group j) (s j)) ≠ 0)
    (tLive : (∏ j, factor (group j) (t j)) ≠ 0) : s = t := by
  funext j
  by_contra different
  let u := Function.update s j (t j)
  have uLive : (∏ i, factor (group i) (u i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    by_cases equal : i = j
    · subst i
      rw [show u j = t j from Function.update_self _ _ _]
      exact Finset.prod_ne_zero_iff.mp tLive _ hi
    · rw [show u i = s i from Function.update_of_ne equal _ _]
      exact Finset.prod_ne_zero_iff.mp sLive _ hi
  exact tieWeight_update_ne group s j (t j) different (weight s u sLive uLive (group j))

/-- The character mixture has one active character when it is a
tied tensor and all active tie weights agree. -/
theorem exists_uniformCharacter_of_tiedGridMixture
    (group : Fin e → G) (active : Finset A) (h : A → Cube e) (scale : ℂ) (scaleLive : scale ≠ 0)
    (S : Matrix (Cube e) (Cube e) ℂ)
    (mixture : ∀ s t, S s t = scale * ∑ a ∈ active, (character (h a) s : ℂ) * (character (h a) t : ℂ))
    (a b : G → ℂ) (tied : ∀ s t, S s t = ∏ j, if s j = t j then a (group j) else b (group j))
    (weight : ∀ i ∈ active, ∀ j ∈ active, ∀ g, tieWeight group g (h i) = tieWeight group g (h j)) :
    ∃ k : Cube e, ∀ i ∈ active, h i = k := by
  let f (g : G) (k : Bool) := a g + (if k then -b g else b g)
  have scalePow : scale * (2 : ℂ) ^ e ≠ 0 := mul_ne_zero scaleLive (pow_ne_zero _ (by norm_num))
  have support (k : Cube e) :
      (∏ j, f (group j) (k j)) ≠ 0 ↔ ∃ i ∈ active, h i = k := by
    rw [show (∏ j, f (group j) (k j)) =
      ∑ y : Cube e, S (fun _ => false) y * (character k y : ℂ)
      from (gridTiedTensor_zeroWalsh S group a b tied k).symm,
      gridCharacterMixture_zeroWalsh S active h scale mixture k,
      mul_ne_zero_iff,and_iff_right scalePow,Nat.cast_ne_zero]
    rw [← Nat.pos_iff_ne_zero,Finset.card_pos]
    exact ⟨fun ⟨i,hi⟩ => ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩,
      fun ⟨i,hi,equal⟩ => ⟨i,Finset.mem_filter.mpr ⟨hi,equal⟩⟩⟩
  have all (u v : Cube e) (hl : (∏ j, f (group j) (u j)) ≠ 0) (hr : (∏ j, f (group j) (v j)) ≠ 0)
      (g : G) : tieWeight group g u = tieWeight group g v := by
    obtain ⟨i,hi,rfl⟩ := (support u).mp hl
    obtain ⟨j,hj,rfl⟩ := (support v).mp hr
    exact weight i hi j hj g
  by_cases live : active.Nonempty
  · obtain ⟨i,hi⟩ := live
    exact ⟨h i,fun j hj => eq_of_equalTieWeights_on_productSupport group f all (h j) (h i)
      ((support _).mpr ⟨j,hj,rfl⟩) ((support _).mpr ⟨i,hi,rfl⟩)⟩
  · exact ⟨fun _ => false,fun j hj => (live ⟨j,hj⟩).elim⟩

end SymPlGH.TwoSorted
