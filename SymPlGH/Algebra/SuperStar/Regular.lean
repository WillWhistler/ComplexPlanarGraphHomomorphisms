module

public import SymPlGH.Algebra.Super.Separating
public import SymPlGH.Algebra.Super.Split

/-!
# A faithful action of a graded-simple algebra of the dimension of its space is regular

See Section 15.

Let `B` be a graded-simple finite `*`-superalgebra acting faithfully, evenly, unitally and as a star map
on a super Hilbert space `ℂ^D` with `dim B = D`, by products (`exists_regular_of_hom`) or reversed
products (`exists_regular_of_antihom`). Then `ℂ^D` is the regular module: some `y₀` makes
`x ↦ x · y₀` bijective. In a homogeneous orthonormal basis the image of `B` is a graded `*`-subalgebra
whose graded centre is the image of the supercentre of `B`, hence the scalars; it has the dimension of
its space, so it has a separating vector (`exists_separating_of_finrank`), and `x ↦ x · y₀` is an
injective linear map between spaces of the same dimension.

* `Supercommutes.comm_of_even`, `Supercommutes.odd_left`, `Supercommutes.odd_right`: supercommutation
  with a homogeneous matrix as a product rule.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.Super

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-- The even part of an even matrix is the matrix itself. -/
theorem evenPart_of_even {y : Matrix n n ℂ} (hy : gradingOp par * y * gradingOp par = y) :
    evenPart par y = y := by
  rw [evenPart, hy, ← two_smul ℂ y, smul_smul]; norm_num

/-- The odd part of an odd matrix is the matrix itself. -/
theorem oddPart_of_odd {y : Matrix n n ℂ} (hy : gradingOp par * y * gradingOp par = -y) :
    oddPart par y = y := by
  rw [oddPart, hy, sub_neg_eq_add, ← two_smul ℂ y, smul_smul]; norm_num

/-- A matrix supercommuting with an even matrix commutes with it. -/
theorem Supercommutes.comm_of_even {z y : Matrix n n ℂ} (h : Supercommutes par z y)
    (hy : gradingOp par * y * gradingOp par = y) : z * y = y * z := by
  obtain ⟨h1, h2, -⟩ := h
  rw [evenPart_of_even hy] at h2
  rw [← evenPart_add_oddPart (par := par) z, Matrix.add_mul, Matrix.mul_add, h1, h2]

/-- If `z` supercommutes with a matrix `y` that the grading conjugation negates, then `y * z` is
    the grading conjugate of `z` times `y`. -/
theorem Supercommutes.odd_left {z y : Matrix n n ℂ} (h : Supercommutes par z y)
    (hy : gradingOp par * y * gradingOp par = -y) :
    y * z = (gradingOp par * z * gradingOp par) * y := by
  obtain ⟨h1, -, h3⟩ := h
  rw [oddPart_of_odd hy] at h3
  rw [gradingOp_conj_eq, Matrix.sub_mul, h3, h1]
  conv_lhs => rw [← evenPart_add_oddPart (par := par) z]
  rw [Matrix.mul_add, sub_neg_eq_add]

/-- If `z` supercommutes with an odd matrix `y`, then `z * y` equals `y` times the grading
    conjugate of `z`. -/
theorem Supercommutes.odd_right {z y : Matrix n n ℂ} (h : Supercommutes par z y)
    (hy : gradingOp par * y * gradingOp par = -y) :
    z * y = y * (gradingOp par * z * gradingOp par) := by
  obtain ⟨h1, -, h3⟩ := h
  rw [oddPart_of_odd hy] at h3
  rw [gradingOp_conj_eq, Matrix.mul_sub, ← h1]
  conv_lhs => rw [← evenPart_add_oddPart (par := par) z]
  rw [Matrix.add_mul, h3, sub_eq_add_neg]

end SymPlGH.Algebra.Super

namespace SymPlGH.Algebra.SuperStar

open Matrix FinSuperStarAlgebra
open SymPlGH.Algebra.Super

variable (B : FinSuperStarAlgebra)

/-- **The image of a graded-simple algebra in a homogeneous basis has a separating vector.** The
action `L` is written in a basis where the parity is `gradingOp par`. -/
theorem exists_separating_of_graded {D : ℕ} (par : Fin D → ZMod 2)
    (L : (Fin B.N → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) (hinj : Function.Injective L)
    (hdim : B.N = D) (hone : L B.u = 1) (hstar : ∀ x, L (B.sstar x) = (L x)ᴴ)
    (heven : ∀ x, gradingOp par * L x * gradingOp par = L (B.γ *ᵥ x))
    (hclosed : ∀ x y, ∃ w, L x * L y = L w)
    (hcentre : ∀ t, (∀ y, B.γ *ᵥ y = y → L t * L y = L y * L t) →
      (∀ y, B.γ *ᵥ y = -y → L y * L t = L (B.γ *ᵥ t) * L y ∧ L t * L y = L y * L (B.γ *ᵥ t)) →
      ∃ c : ℂ, t = c • B.u) :
    ∃ y₀ : Fin D → ℂ, ∀ x, L x *ᵥ y₀ = 0 → x = 0 := by
  let S : Subalgebra ℂ (Matrix (Fin D) (Fin D) ℂ) :=
    { carrier := Set.range L
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        obtain ⟨w, hw⟩ := hclosed x y
        exact ⟨w, hw.symm⟩
      one_mem' := ⟨B.u, hone⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add L x y⟩
      zero_mem' := ⟨0, map_zero L⟩
      algebraMap_mem' := fun c => ⟨c • B.u, by rw [map_smul, hone, Algebra.algebraMap_eq_smul_one]⟩ }
  let A : GradedStarSub par :=
    { carrier := S
      star_mem := by
        rintro _ ⟨x, rfl⟩
        exact ⟨B.sstar x, hstar x⟩
      graded_mem := by
        rintro _ ⟨x, rfl⟩
        exact ⟨B.γ *ᵥ x, (heven x).symm⟩ }
  have hneg : ∀ y, B.γ *ᵥ y = -y → gradingOp par * L y * gradingOp par = -L y := by
    intro y hy; rw [heven, hy, map_neg]
  have hA : GradedSimple A := by
    rintro _ ⟨t, rfl⟩ hz
    obtain ⟨c, hc⟩ := hcentre t
      (fun y hy => Super.Supercommutes.comm_of_even (hz (L y) ⟨y, rfl⟩) (by rw [heven, hy]))
      (fun y hy => by
        rw [← heven]
        exact ⟨Super.Supercommutes.odd_left (hz (L y) ⟨y, rfl⟩) (hneg y hy),
          Super.Supercommutes.odd_right (hz (L y) ⟨y, rfl⟩) (hneg y hy)⟩)
    exact ⟨c, by rw [hc, map_smul, hone]⟩
  have hfin : Module.finrank ℂ A.carrier = Fintype.card (Fin D) := by
    have hrange : Subalgebra.toSubmodule A.carrier = LinearMap.range L := by
      apply SetLike.coe_injective
      rw [LinearMap.coe_range]
      rfl
    rw [← Subalgebra.finrank_toSubmodule, hrange, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fin_fun, Fintype.card_fin, hdim]
  obtain ⟨y₀, hy₀⟩ := exists_separating_of_finrank par A hA hfin
  exact ⟨y₀, fun x hx => hinj ((hy₀ (L x) ⟨x, rfl⟩ hx).trans (map_zero L).symm)⟩

/-- The supercentre condition for a multiplicative action. -/
theorem centre_of_hom (hB : B.GradedSimple) {D : ℕ}
    (L : (Fin B.N → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) (hinj : Function.Injective L)
    (hmul : ∀ x y, L (B.mul x y) = L x * L y) (t : Fin B.N → ℂ)
    (heven : ∀ y, B.γ *ᵥ y = y → L t * L y = L y * L t)
    (hodd : ∀ y, B.γ *ᵥ y = -y → L y * L t = L (B.γ *ᵥ t) * L y ∧ L t * L y = L y * L (B.γ *ᵥ t)) :
    ∃ c : ℂ, t = c • B.u :=
  eq_smul_unit_of_supercentral hB
    (fun y hy => hinj (by rw [hmul, hmul, heven y hy]))
    (fun y hy => hinj (by rw [hmul, hmul, (hodd y hy).1]))

/-- The supercentre condition for an action reversing products. -/
theorem centre_of_antihom (hB : B.GradedSimple) {D : ℕ}
    (L : (Fin B.N → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) (hinj : Function.Injective L)
    (hmul : ∀ x y, L (B.mul x y) = L y * L x) (t : Fin B.N → ℂ)
    (heven : ∀ y, B.γ *ᵥ y = y → L t * L y = L y * L t)
    (hodd : ∀ y, B.γ *ᵥ y = -y → L y * L t = L (B.γ *ᵥ t) * L y ∧ L t * L y = L y * L (B.γ *ᵥ t)) :
    ∃ c : ℂ, t = c • B.u :=
  eq_smul_unit_of_supercentral hB
    (fun y hy => hinj (by rw [hmul, hmul, heven y hy]))
    (fun y hy => hinj (by rw [hmul, hmul, (hodd y hy).2]))

/-- **Regularity from a separating vector.** For an action `L` of `B` on `ℂ^D` with parity `γ`, faithful,
unital, star, even, closed under products, whose graded centre is the image of `ℂ 1`, and with
`dim B = D`, some `y₀` makes `x ↦ L x y₀` bijective. -/
theorem exists_regular_of_graded {D : ℕ} (γ : Matrix (Fin D) (Fin D) ℂ) (hγ1 : γ * γ = 1) (hγ2 : γᴴ = γ)
    (L : (Fin B.N → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) (hinj : Function.Injective L)
    (hdim : B.N = D) (hone : L B.u = 1) (hstar : ∀ x, L (B.sstar x) = (L x)ᴴ)
    (heven : ∀ x, γ * L x * γ = L (B.γ *ᵥ x))
    (hclosed : ∀ x y, ∃ w, L x * L y = L w)
    (hcentre : ∀ t, (∀ y, B.γ *ᵥ y = y → L t * L y = L y * L t) →
      (∀ y, B.γ *ᵥ y = -y → L y * L t = L (B.γ *ᵥ t) * L y ∧ L t * L y = L y * L (B.γ *ᵥ t)) →
      ∃ c : ℂ, t = c • B.u) :
    ∃ y₀ : Fin D → ℂ, Function.Bijective fun x => L x *ᵥ y₀ := by
  obtain ⟨V, par, Viso, Vco, Vγ⟩ := exists_homogeneousBasis γ hγ1 hγ2
  have VγL : Vᴴ * γ = gradingOp par * Vᴴ := by
    have := congrArg (fun M => Vᴴ * M * Vᴴ) Vγ
    simp only [Matrix.mul_assoc] at this
    rwa [Vco, Matrix.mul_one, ← Matrix.mul_assoc Vᴴ V, Viso, Matrix.one_mul] at this
  let L' : (Fin B.N → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    { toFun := fun x => Vᴴ * L x * V
      map_add' := fun x y => by rw [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hL' : ∀ x, L' x = Vᴴ * L x * V := fun _ => rfl
  have cancel : ∀ M N : Matrix (Fin D) (Fin D) ℂ, Vᴴ * M * V = Vᴴ * N * V → M = N := by
    intro M N h
    have := congrArg (fun P => V * P * Vᴴ) h
    simp only [← Matrix.mul_assoc, Vco, Matrix.one_mul] at this
    simpa only [Matrix.mul_assoc, Vco, Matrix.mul_one] using this
  have hmul' : ∀ x y, L' x * L' y = Vᴴ * (L x * L y) * V := by
    intro x y
    rw [hL', hL']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, Vco, Matrix.one_mul]
  have hrel : ∀ x y w, L' x * L' y = L' w ↔ L x * L y = L w := by
    intro x y w
    rw [hmul', hL']
    exact ⟨cancel _ _, fun h => by rw [h]⟩
  have hrel2 : ∀ x y w z, L' x * L' y = L' w * L' z ↔ L x * L y = L w * L z := by
    intro x y w z
    rw [hmul', hmul']
    exact ⟨cancel _ _, fun h => by rw [h]⟩
  obtain ⟨y₀, hy₀⟩ := exists_separating_of_graded B par L'
    (fun x y h => hinj (cancel _ _ h)) hdim (by rw [hL', hone, Matrix.mul_one, Viso])
    (fun x => by rw [hL', hL', hstar, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc])
    (fun x => by
      rw [hL', hL', ← heven]
      have h2 : V * gradingOp par = γ * V := Vγ.symm
      simp only [← Matrix.mul_assoc]
      rw [← VγL]
      simp only [Matrix.mul_assoc]
      rw [h2])
    (fun x y => by
      obtain ⟨w, hw⟩ := hclosed x y
      exact ⟨w, (hrel x y w).2 hw⟩)
    (fun t he ho => hcentre t (fun y hy => (hrel2 _ _ _ _).1 (he y hy))
      (fun y hy => ⟨(hrel2 _ _ _ _).1 (ho y hy).1, (hrel2 _ _ _ _).1 (ho y hy).2⟩))
  let f : (Fin B.N → ℂ) →ₗ[ℂ] (Fin D → ℂ) :=
    { toFun := fun x => L x *ᵥ (V *ᵥ y₀)
      map_add' := fun x y => by rw [map_add, Matrix.add_mulVec]
      map_smul' := fun c x => by rw [map_smul, Matrix.smul_mulVec]; rfl }
  have finj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply hy₀ x
    have h := congrArg (fun v => Vᴴ *ᵥ v) hx
    simp only [Matrix.mulVec_zero] at h
    rw [hL', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h
  refine ⟨V *ᵥ y₀, finj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fin_fun, Module.finrank_fin_fun, hdim])).1 finj

/-- **A multiplicative action is regular.** -/
theorem exists_regular_of_hom (hB : B.GradedSimple) {D : ℕ} (γ : Matrix (Fin D) (Fin D) ℂ)
    (hγ1 : γ * γ = 1) (hγ2 : γᴴ = γ)
    (L : (Fin B.N → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) (hinj : Function.Injective L)
    (hdim : B.N = D) (hone : L B.u = 1) (hstar : ∀ x, L (B.sstar x) = (L x)ᴴ)
    (heven : ∀ x, γ * L x * γ = L (B.γ *ᵥ x)) (hmul : ∀ x y, L (B.mul x y) = L x * L y) :
    ∃ y₀ : Fin D → ℂ, Function.Bijective fun x => L x *ᵥ y₀ :=
  exists_regular_of_graded B γ hγ1 hγ2 L hinj hdim hone hstar heven
    (fun x y => ⟨B.mul x y, (hmul x y).symm⟩)
    (fun t he ho => centre_of_hom B hB L hinj hmul t he ho)

/-- **An action reversing products is regular.** -/
theorem exists_regular_of_antihom (hB : B.GradedSimple) {D : ℕ} (γ : Matrix (Fin D) (Fin D) ℂ)
    (hγ1 : γ * γ = 1) (hγ2 : γᴴ = γ)
    (L : (Fin B.N → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) (hinj : Function.Injective L)
    (hdim : B.N = D) (hone : L B.u = 1) (hstar : ∀ x, L (B.sstar x) = (L x)ᴴ)
    (heven : ∀ x, γ * L x * γ = L (B.γ *ᵥ x)) (hmul : ∀ x y, L (B.mul x y) = L y * L x) :
    ∃ y₀ : Fin D → ℂ, Function.Bijective fun x => L x *ᵥ y₀ :=
  exists_regular_of_graded B γ hγ1 hγ2 L hinj hdim hone hstar heven
    (fun x y => ⟨B.mul y x, (hmul y x).symm⟩)
    (fun t he ho => centre_of_antihom B hB L hinj hmul t he ho)

end SymPlGH.Algebra.SuperStar
