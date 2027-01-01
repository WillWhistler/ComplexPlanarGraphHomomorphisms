module

public import PlanarHom.CubeDirections

/-!
# Coordinate changes of a strict Ising tensor

Equality in the two-step product recovers the Boolean interval.
The resulting bijection of the neighbours of a base point reads
each coordinate and carries sign characters to sign characters.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean
open scoped BigOperators Classical

variable {d e : ℕ}

private theorem tensor_twoStep_eq_iff (ρ : Fin d → ℝ)
    (strict : ∀ i, 0 < ρ i ∧ ρ i < 1) (x z y : Cube d) :
    tensor ρ x z * tensor ρ z y = tensor ρ x y ↔ ∀ i, z i = x i ∨ z i = y i := by
  rw [tensor,tensor,tensor,← Finset.prod_mul_distrib]
  have step (i : Fin d) :
      W (ρ i) (x i) (z i) * W (ρ i) (z i) (y i) =
        W (ρ i) (x i) (y i) * (if z i = x i ∨ z i = y i then 1 else ρ i ^ 2) := by
    cases x i <;> cases z i <;> cases y i <;> simp [W,pow_two]
  simp only [step,Finset.prod_mul_distrib]
  let base := ∏ i : Fin d, W (ρ i) (x i) (y i)
  have live : base ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (W_pos (strict i).1 _ _).ne')
  have cancel (a : ℝ) : base * a = base ↔ a = 1 := by
    constructor
    · intro eq
      exact mul_left_cancel₀ live (eq.trans (mul_one _).symm)
    · rintro rfl
      exact mul_one _
  change base * (∏ i, if z i = x i ∨ z i = y i then 1 else ρ i ^ 2) = base ↔ _
  rw [cancel]
  constructor
  · intro eq i
    by_contra different
    let f (j : Fin d) : ℝ := if z j = x j ∨ z j = y j then 1 else ρ j ^ 2
    have small : (∏ j, f j) < ∏ _j : Fin d, (1 : ℝ) := by
      refine Finset.prod_lt_prod₀ (fun j _ => ?_) (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
      · dsimp [f]
        split_ifs
        · exact zero_lt_one
        · exact pow_pos (strict j).1 _
      · dsimp [f]
        split_ifs
        · exact le_rfl
        · exact (pow_lt_one₀ (strict j).1.le (strict j).2 (by decide : 2 ≠ 0)).le
      · dsimp [f]
        rw [ite_eq_right different]
        exact pow_lt_one₀ (strict i).1.le (strict i).2 (by decide)
    exact (ne_of_lt (by simpa using small : (∏ j, f j) < 1)) eq
  · intro between
    simp only [between, ite_true, Finset.prod_const_one]

/-- The strict tensor has modulus one exactly on its diagonal. -/
theorem strictTensor_eq_one_iff (ρ : Fin d → ℝ)
    (strict : ∀ i, 0 < ρ i ∧ ρ i < 1) (x y : Cube d) :
    tensor ρ x y = 1 ↔ x = y := by
  constructor
  · intro read
    have twoStep : tensor ρ x y * tensor ρ y x = tensor ρ x x := by
      rw [tensor_symm ρ y x,read,tensor_diag,mul_one]
    exact funext fun i => (((tensor_twoStep_eq_iff ρ strict _ _ _).mp twoStep i).elim id id).symm
  · rintro rfl
    exact tensor_diag _ _

private theorem neighbours_iff_tensor_twoStep (ρ : Fin d → ℝ)
    (strict : ∀ i, 0 < ρ i ∧ ρ i < 1) (x y : Cube d) :
    (∃ i, y = flip x i) ↔ x ≠ y ∧
      ∀ z, tensor ρ x z * tensor ρ z y = tensor ρ x y → z = x ∨ z = y := by
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨(flip_ne_self x i).symm,fun z twoStep => ?_⟩
    have between := (tensor_twoStep_eq_iff ρ strict _ _ _).mp twoStep
    have away (j : Fin d) (ne : j ≠ i) : z j = x j := by
      simpa only [flip_apply_ne x i j ne, or_self] using between j
    rcases between i with same | changed
    · exact Or.inl (funext fun j => if h : j = i then h ▸ same else away j h)
    · refine Or.inr (funext fun j => ?_)
      by_cases h : j = i
      · exact h ▸ changed
      · exact (away j h).trans (flip_apply_ne x i j h).symm
  · rintro ⟨different,internal⟩
    obtain ⟨i,ne⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact different (funext h)
    have sameAt : flip x i i = y i := by
      rw [flip_apply_same]
      cases hx : x i <;> cases hy : y i <;> simp_all
    have between (j : Fin d) : flip x i j = x j ∨ flip x i j = y j := by
      by_cases h : j = i
      · subst j
        exact Or.inr sameAt
      · exact Or.inl (flip_apply_ne _ _ _ h)
    exact ⟨i,((internal _ ((tensor_twoStep_eq_iff ρ strict _ _ _).mpr between)).resolve_left
      (flip_ne_self x i)).symm⟩

private theorem tensor_lt_flip_iff (ρ : Fin d → ℝ)
    (strict : ∀ i, 0 < ρ i ∧ ρ i < 1) (x y : Cube d) (i : Fin d) :
    tensor ρ x y < tensor ρ x (flip y i) ↔ x i ≠ y i := by
  have increases (a b : Cube d) (different : a i ≠ b i) :
      tensor ρ a b < tensor ρ a (flip b i) := by
    have equal : a i = flip b i i := by
      rw [flip_apply_same]
      cases ha : a i <;> cases hb : b i <;> simp_all
    unfold tensor
    refine Finset.prod_lt_prod₀ (fun j _ => W_pos (strict j).1 _ _) (fun j _ => ?_) ?_
    · by_cases eq : j = i
      · subst j
        rw [W,ite_eq_right different,W,ite_eq_left equal]
        exact (strict i).2.le
      · rw [flip_apply_ne b i j eq]
    · refine ⟨i,Finset.mem_univ _,?_⟩
      rw [W,ite_eq_right different,W,ite_eq_left equal]
      exact (strict i).2
  refine ⟨fun lt same => ?_, increases x y⟩
  have neq : x i ≠ flip y i i := by
    rw [same,flip_apply_same]
    cases y i <;> decide
  exact (not_lt_of_gt (by simpa only [PlanarHom.Boolean.flip_flip] using increases x (flip y i) neq)) lt

/-- Any exact reindexing between strict Ising tensors is a coordinate
permutation followed by a fixed translation. The proof also determines
the bijection of coordinate types, including dimension zero. -/
theorem exists_signedCoordinates_of_tensor_equiv (ρ : Fin d → ℝ) (σ : Fin e → ℝ)
    (strict : ∀ i, 0 < ρ i ∧ ρ i < 1) (strict' : ∀ j, 0 < σ j ∧ σ j < 1)
    (f : Cube d ≃ Cube e) (read : ∀ x y, tensor σ (f x) (f y) = tensor ρ x y) :
    ∃ p : Fin d ≃ Fin e, ∀ x : Cube d, f x = PlanarHom.Boolean.xor (f (fun _ => false)) (fun j => x (p.symm j)) := by
  let o : Cube d := fun _ => false
  have adj (x y : Cube d) : (∃ i, y = flip x i) ↔ ∃ j, f y = flip (f x) j := by
    rw [neighbours_iff_tensor_twoStep ρ strict, neighbours_iff_tensor_twoStep σ strict']
    constructor
    · rintro ⟨different,intermediate⟩
      refine ⟨fun eq => different (f.injective eq),fun z step => ?_⟩
      obtain ⟨u,rfl⟩ := f.surjective z
      rw [read,read,read] at step
      exact (intermediate u step).imp (congrArg f) (congrArg f)
    · rintro ⟨different,intermediate⟩
      refine ⟨fun eq => different (congrArg f eq),fun z step => ?_⟩
      have target : tensor σ (f x) (f z) * tensor σ (f z) (f y) = tensor σ (f x) (f y) := by
        rwa [read,read,read]
      exact (intermediate (f z) target).imp (fun eq => f.injective eq) (fun eq => f.injective eq)
  have neighbours (i : Fin d) : ∃ j, f (flip o i) = flip (f o) j :=
    (adj o _).mp ⟨i,rfl⟩
  choose next nextRead using neighbours
  have inj : Function.Injective next := by
    intro i j eq
    apply (flip_eq_flip_iff _ _ _).mp
    apply f.injective
    rw [nextRead,nextRead,eq]
  have surj : Function.Surjective next := by
    intro j
    obtain ⟨y,eq⟩ := f.surjective (flip (f o) j)
    obtain ⟨i,rfl⟩ := (adj o y).mpr ⟨j,eq⟩
    exact ⟨i,(flip_eq_flip_iff _ _ _).mp ((nextRead i).symm.trans eq)⟩
  let p := Equiv.ofBijective next ⟨inj,surj⟩
  refine ⟨p,fun x => ?_⟩
  have different (i : Fin d) : f x (p i) ≠ f o (p i) ↔ x i ≠ o i := by
    rw [← tensor_lt_flip_iff σ strict', show flip (f o) (p i) = f (flip o i) from (nextRead i).symm,
      read,read,tensor_lt_flip_iff ρ strict]
  funext j
  have bit := different (p.symm j)
  rw [p.apply_symm_apply] at bit
  unfold PlanarHom.Boolean.xor
  simp only [o] at bit
  cases hx : x (p.symm j) <;> cases hy : f o j <;> cases hz : f x j <;> simp_all [o]

end SymPlGH.TwoSorted
