module

public import SymPlGH.Paper.Section15StepsBundlesPairEqualCross

/-!
# Section 15.11, Lemma 15.59, the passages of the lifts through one another: the algebra on the free modules

For two parts of bundles, identified with lifts `U`, `V` over a list algebra `𝒩` by isometries `W_X : U → 𝒩 ⊗ X̲`,
`W_Y : V → 𝒩 ⊗ Y̲` that carry the left actions, put `D_X = W_X^*`, `i_X = D_X (𝟙 ⊗ ·)` and
`K_{X,Y} = B (D_X ⊗ i_Y) : (𝒩 ⊗ X̲) ⊗ Y̲ → U ⊗_𝒩 V`, `B` the product over `𝒩`. Then

* `K_{X,Y} K_{X,Y}^* = B`: the map `K_{X,Y}` is onto the product `U ⊗_𝒩 V` (`placeK_range`);
* if a map `c` with `c B = c` commuting with the left actions carries the generators as
  `c (i_X ⊗ i_Y) = B' (i_Y ⊗ i_X) C`, then `c K_{X,Y} = K_{Y,X} (1_𝒩 ⊗ C)` (`placeK_cross`), and
  `K_{Y,X}^* c K_{X,Y} = (K_{Y,X}^* K_{Y,X}) (1_𝒩 ⊗ C) = (1_𝒩 ⊗ C)(K_{X,Y}^* K_{X,Y})` for a unitary `C`
  (`placeK_square`);
* `cross_generators_of_free`: the generator equation, from the passage of the first lift through the string of
  the realisation of the second, read on the free module (proof of Lemma 15.59).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Herm

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {U : Type} [Fintype U] [DecidableEq U]
  (r : (F.Tup sort → ℂ) → Matrix U U ℂ)

/-- The product of a right module with the free left module `𝒩 ⊗ Y`, in entries. -/
theorem balanceWith_adjLeft_apply {Y : Type} [Fintype Y] [DecidableEq Y] (u u' : U) (n n' : F.Tup sort) (y y' : Y) :
    balanceWith sort r (adjLeft (Y := Y) F sort) (u, (n, y)) (u', (n', y')) =
      balanceWith sort r (listLeft F sort) (u, n) (u', n') * (if y = y' then 1 else 0) := by
  simp only [balanceWith, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
    Matrix.one_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The product with a free left module is self-adjoint for every spectator** once it is for one. -/
theorem balanceWith_adjLeft_herm_of {Z₀ : Type} [Fintype Z₀] [DecidableEq Z₀] (z₀ : Z₀)
    (h : (balanceWith sort r (adjLeft (Y := Z₀) F sort))ᴴ = balanceWith sort r (adjLeft (Y := Z₀) F sort))
    (Y : Type) [Fintype Y] [DecidableEq Y] :
    (balanceWith sort r (adjLeft (Y := Y) F sort))ᴴ = balanceWith sort r (adjLeft (Y := Y) F sort) := by
  have h0 : ∀ u u' n n', star (balanceWith sort r (listLeft F sort) (u', n') (u, n)) =
      balanceWith sort r (listLeft F sort) (u, n) (u', n') := by
    intro u u' n n'
    have e := congrFun (congrFun h (u, (n, z₀))) (u', (n', z₀))
    rw [Matrix.conjTranspose_apply, balanceWith_adjLeft_apply, balanceWith_adjLeft_apply] at e
    simpa using e
  ext ⟨u, n, y⟩ ⟨u', n', y'⟩
  rw [Matrix.conjTranspose_apply, balanceWith_adjLeft_apply, balanceWith_adjLeft_apply, star_mul', h0]
  by_cases hy : y = y'
  · subst hy; simp
  · simp [hy, Ne.symm hy]

end Herm

section Generators

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
  {U V Lx Lz : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype Lx] [DecidableEq Lx]
  [Fintype Lz] [DecidableEq Lz]

/-- **The generator equation of the passage of one lift through another, read on the free module.** Let `R` be a
passage of a bimodule (actions `l`, `r`) through `𝒩 ⊗ T`, read on the free module through an insertion `ι`:
`R (ι ⊗ 𝟙) = freeLA (1 ⊗ ι) R̲`. Let `ρ` be a map of bimodules from a second bimodule (actions `l₂`, `r₂`) into
`𝒩 ⊗ T` with `ρ^* ρ = ν`, `c` a map with `R (1 ⊗ ρ) B = (ρ ⊗ 1) c`, and `ρ ι' = ∑_b r_{𝒩⊗T}(d_b) (𝟙 ⊗ G_b)`. If
`∑_b (1 ⊗ r(d_b) ι) R̲ (1 ⊗ G_b) = ∑_b (G_b ⊗ l(d_b) ι) C`, then `c (ι ⊗ ι') = B' (ι' ⊗ ι) C`. -/
theorem cross_generators_of_free (P : F.Carrier Y)
    {l r : (F.Tup sort → ℂ) → Matrix U U ℂ} (hr : IsRightActionOf sort r) (hl : IsLeftActionOf sort l)
    (hcomm : ∀ η η', l η * r η' = r η' * l η)
    {l₂ r₂ : (F.Tup sort → ℂ) → Matrix V V ℂ}
    (Rm : Matrix ((F.Tup sort × Y) × U) (U × (F.Tup sort × Y)) ℂ)
    (hRR : Rmᴴ * Rm = balanceWith sort r (adjLeft (Y := Y) F sort))
    (hRr : ∀ η, Rm * ((1 : Matrix U U ℂ) ⊗ₖ adjRight F sort P η) =
      ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ r η) * Rm)
    (ins : Matrix U Lx ℂ) (Rb : Matrix (Y × Lx) (Lx × Y) ℂ)
    (hkey : Rm * (ins ⊗ₖ unitIns (F := F) sort Y) = freeLA sort Y P l * ((1 : Matrix Y Y ℂ) ⊗ₖ ins) * Rb)
    (ρ : Matrix (F.Tup sort × Y) V ℂ) {ν : ℂ} (hν : ν ≠ 0) (hg : ρᴴ * ρ = ν • 1)
    (hρl : ∀ η, ρ * l₂ η = adjLeft (Y := Y) F sort η * ρ) (hρr : ∀ η, ρ * r₂ η = adjRight F sort P η * ρ)
    (c : Matrix (V × U) (U × V) ℂ)
    (hc : Rm * ((1 : Matrix U U ℂ) ⊗ₖ ρ) * balanceWith sort r l₂ = (ρ ⊗ₖ (1 : Matrix U U ℂ)) * c)
    (insZ : Matrix V Lz ℂ) {ι : Type} [Fintype ι] (dd : ι → F.Tup sort → ℂ) (G : ι → Matrix Y Lz ℂ)
    (hw : ρ * insZ = ∑ b, adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b)
    (Cm : Matrix (Lz × Lx) (Lx × Lz) ℂ)
    (hmid : ∑ b, ((1 : Matrix Y Y ℂ) ⊗ₖ (r (dd b) * ins)) * Rb * ((1 : Matrix Lx Lx ℂ) ⊗ₖ G b) =
      ∑ b, (G b ⊗ₖ (l (dd b) * ins)) * Cm) :
    c * (ins ⊗ₖ insZ) = balanceWith sort r₂ l * (insZ ⊗ₖ ins) * Cm := by
  have hlA : IsLeftActionOf sort (adjLeft (Y := Y) F sort) := isLeftActionOf_adjLeft
  have hrA : IsRightActionOf sort (adjRight F sort P) := isRightActionOf_adjRight (sort := sort) P
  have hsrc : Rm * balanceWith sort r (adjLeft (Y := Y) F sort) = Rm := by
    refine mul_gram_eq_self Rm _ hRR (balanceWith_idem hr hlA) ?_
    rw [← hRR, conjTranspose_mul, conjTranspose_conjTranspose]
  have h2 : (ρ ⊗ₖ (1 : Matrix U U ℂ)) * c = Rm * ((1 : Matrix U U ℂ) ⊗ₖ ρ) := by
    rw [← hc, Matrix.mul_assoc Rm, balanceWith_mapR_free sort r ρ hρl, ← Matrix.mul_assoc, hsrc]
  have eF : ∀ b, ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ r (dd b)) * freeLA sort Y P l =
      freeLA sort Y P l * ((1 : Matrix Y Y ℂ) ⊗ₖ r (dd b)) := by
    intro b
    unfold freeLA
    rw [← Matrix.mul_assoc, balanceWith_commute_right (fun η => (hcomm η (dd b)).symm), Matrix.mul_assoc,
      Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  have h3 : Rm * (ins ⊗ₖ (ρ * insZ)) = freeLA sort Y P l *
      ∑ b, ((1 : Matrix Y Y ℂ) ⊗ₖ (r (dd b) * ins)) * Rb * ((1 : Matrix Lx Lx ℂ) ⊗ₖ G b) := by
    rw [hw, ← const_kron_sum, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ins ⊗ₖ (adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b) =
        ((1 : Matrix U U ℂ) ⊗ₖ adjRight F sort P (dd b)) * (ins ⊗ₖ unitIns (F := F) sort Y) *
          ((1 : Matrix Lx Lx ℂ) ⊗ₖ G b) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRr, Matrix.mul_assoc _ Rm, hkey, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, eF]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ r (dd b)), ← mul_kronecker_mul, Matrix.one_mul]
  have h4' : (ρ ⊗ₖ (1 : Matrix U U ℂ)) * (balanceWith sort r₂ l * (insZ ⊗ₖ ins)) = freeLA sort Y P l *
      ∑ b, (G b ⊗ₖ (l (dd b) * ins)) := by
    rw [← Matrix.mul_assoc, balanceWith_mapL_free sort l ρ hρr, Matrix.mul_assoc _ (ρ ⊗ₖ _),
      ← mul_kronecker_mul, Matrix.one_mul, hw, ← sum_kron_const, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : (adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b) ⊗ₖ ins =
        (adjRight F sort P (dd b) ⊗ₖ (1 : Matrix U U ℂ)) * (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix U U ℂ)) *
          (G b ⊗ₖ ins) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, balanceWith_balance hrA hl (dd b),
      Matrix.mul_assoc _ (_ ⊗ₖ l (dd b)),
      show ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ l (dd b)) *
          (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix U U ℂ)) =
        (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix U U ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ l (dd b)) by
          rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_one]]
    unfold freeLA
    simp only [Matrix.mul_assoc]
    rw [← mul_kronecker_mul, Matrix.one_mul]
  refine kron_left_cancel ρ hν hg ?_
  rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, h3, hmid,
    ← Matrix.mul_assoc (ρ ⊗ₖ (1 : Matrix U U ℂ)), h4', Matrix.mul_assoc, Matrix.sum_mul]

end Generators

section Parts

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {U V X Y : Type} [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **`i_X = W_X^* (𝟙 ⊗ ·)`**: the generators of the part, in the lift. -/
abbrev partIns (W : Matrix (F.Tup sort × X) U ℂ) : Matrix U X ℂ := Wᴴ * unitIns (F := F) sort X

/-- **`K_{X,Y} = B (W_X^* ⊗ i_Y) : (𝒩 ⊗ X̲) ⊗ Y̲ → U ⊗_𝒩 V`**, `B` the product over `𝒩` of the lifts. -/
abbrev placeK (rU : (F.Tup sort → ℂ) → Matrix U U ℂ) (lV : (F.Tup sort → ℂ) → Matrix V V ℂ)
    (WX : Matrix (F.Tup sort × X) U ℂ) (WY : Matrix (F.Tup sort × Y) V ℂ) :
    Matrix (U × V) ((F.Tup sort × X) × Y) ℂ :=
  balanceWith sort rU lV * (WXᴴ ⊗ₖ partIns sort WY)

/-- **`1_𝒩 ⊗ C`**, from `(𝒩 ⊗ X̲) ⊗ Y̲` to `(𝒩 ⊗ Y̲) ⊗ X̲`. -/
abbrev oneKronAssoc (Cm : Matrix (Y × X) (X × Y) ℂ) : Matrix ((F.Tup sort × Y) × X) ((F.Tup sort × X) × Y) ℂ :=
  ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ Cm).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

/-- **The adjoint of an isometry carrying the left actions carries them back**, when its range commutes with the
left actions. -/
theorem partAdj_left {lU : (F.Tup sort → ℂ) → Matrix U U ℂ} (W : Matrix (F.Tup sort × X) U ℂ) (hW : Wᴴ * W = 1)
    (hWl : ∀ η, W * lU η = adjLeft (Y := X) F sort η * W)
    (hΘ : ∀ η, W * Wᴴ * adjLeft (Y := X) F sort η = adjLeft (Y := X) F sort η * (W * Wᴴ))
    (η : F.Tup sort → ℂ) : Wᴴ * adjLeft (Y := X) F sort η = lU η * Wᴴ := by
  calc Wᴴ * adjLeft (Y := X) F sort η = Wᴴ * (W * Wᴴ * adjLeft (Y := X) F sort η) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul]
    _ = Wᴴ * (adjLeft (Y := X) F sort η * W) * Wᴴ := by rw [hΘ]; simp only [Matrix.mul_assoc]
    _ = lU η * Wᴴ := by rw [← hWl, ← Matrix.mul_assoc, hW, Matrix.one_mul]

/-- `W^*` on the free generators: `W^* = ∑_a l(e_a) i_X (e_a ⊗ ·)^*`. -/
theorem partAdj_eq_sum {lU : (F.Tup sort → ℂ) → Matrix U U ℂ} (W : Matrix (F.Tup sort × X) U ℂ)
    (hD : ∀ η, Wᴴ * adjLeft (Y := X) F sort η = lU η * Wᴴ) :
    Wᴴ = ∑ a, lU (Pi.single a 1) * partIns sort W * (pointIns (F := F) sort X a)ᴴ := by
  conv_lhs => rw [← Matrix.mul_one Wᴴ, ← sum_pointIns_mul_adj (F := F) sort X, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← adjLeft_single_unitIns, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hD, Matrix.mul_assoc _ Wᴴ]

theorem pointIns_adj_kron_oneKron (Cm : Matrix (Y × X) (X × Y) ℂ) (a : F.Tup sort) :
    ((pointIns (F := F) sort Y a)ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * oneKronAssoc (F := F) sort Cm =
      Cm * ((pointIns (F := F) sort X a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨y, x⟩ ⟨⟨n, x'⟩, y'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    pointIns, Matrix.of_apply, Matrix.one_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply]
  simp only [apply_ite star, star_one, star_zero, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

variable {lU rU : (F.Tup sort → ℂ) → Matrix U U ℂ} {lV rV : (F.Tup sort → ℂ) → Matrix V V ℂ}
  (hrU : IsRightActionOf sort rU) (hlU : IsLeftActionOf sort lU) (hcU : ∀ η η', lU η * rU η' = rU η' * lU η)
  (hrV : IsRightActionOf sort rV) (hlV : IsLeftActionOf sort lV) (hcV : ∀ η η', lV η * rV η' = rV η' * lV η)
  (WX : Matrix (F.Tup sort × X) U ℂ) (WY : Matrix (F.Tup sort × Y) V ℂ)
  (hDX : ∀ η, WXᴴ * adjLeft (Y := X) F sort η = lU η * WXᴴ)
  (hDY : ∀ η, WYᴴ * adjLeft (Y := Y) F sort η = lV η * WYᴴ)

include hcU hDX in
/-- `K_{X,Y}` on the free generators. -/
theorem placeK_eq_sum :
    placeK sort rU lV WX WY = ∑ a, (lU (Pi.single a 1) ⊗ₖ (1 : Matrix V V ℂ)) * balanceWith sort rU lV *
      (partIns sort WX ⊗ₖ partIns sort WY) * ((pointIns (F := F) sort X a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  unfold placeK
  rw [partAdj_eq_sum sort WX hDX, ← sum_kron_const, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [balanceWith_commute_left (fun η => hcU _ η)]
  have e : (lU (Pi.single a 1) * partIns sort WX * (pointIns (F := F) sort X a)ᴴ) ⊗ₖ partIns sort WY =
      (lU (Pi.single a 1) ⊗ₖ (1 : Matrix V V ℂ)) * (partIns sort WX ⊗ₖ partIns sort WY) *
        ((pointIns (F := F) sort X a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [e]; simp only [Matrix.mul_assoc]

include hcU hcV hDX hDY in
/-- **The passage on the parts, from the generators** (Lemma 15.59): if `c B = c`, `c` commutes with the left
actions and `c (i_X ⊗ i_Y) = B' (i_Y ⊗ i_X) C`, then `c K_{X,Y} = K_{Y,X} (1_𝒩 ⊗ C)`. -/
theorem placeK_cross (c : Matrix (V × U) (U × V) ℂ) (hcB : c * balanceWith sort rU lV = c)
    (hcl : ∀ η, c * (lU η ⊗ₖ (1 : Matrix V V ℂ)) = (lV η ⊗ₖ (1 : Matrix U U ℂ)) * c)
    (Cm : Matrix (Y × X) (X × Y) ℂ)
    (hgen : c * (partIns sort WX ⊗ₖ partIns sort WY) =
      balanceWith sort rV lU * (partIns sort WY ⊗ₖ partIns sort WX) * Cm) :
    c * placeK sort rU lV WX WY = placeK sort rV lU WY WX * oneKronAssoc (F := F) sort Cm := by
  rw [placeK_eq_sum sort hcU WX WY hDX, placeK_eq_sum sort hcV WY WX hDY, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc c * ((lU (Pi.single a 1) ⊗ₖ (1 : Matrix V V ℂ)) * balanceWith sort rU lV *
        (partIns sort WX ⊗ₖ partIns sort WY) * ((pointIns (F := F) sort X a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)))
      = (lV (Pi.single a 1) ⊗ₖ (1 : Matrix U U ℂ)) * (c * balanceWith sort rU lV) *
        (partIns sort WX ⊗ₖ partIns sort WY) * ((pointIns (F := F) sort X a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        simp only [← Matrix.mul_assoc]; rw [hcl]
    _ = (lV (Pi.single a 1) ⊗ₖ (1 : Matrix U U ℂ)) * balanceWith sort rV lU *
        (partIns sort WY ⊗ₖ partIns sort WX) * (Cm * ((pointIns (F := F) sort X a)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [hcB, Matrix.mul_assoc _ c, hgen]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← pointIns_adj_kron_oneKron]; simp only [Matrix.mul_assoc]

include hrU hlV in
/-- **`K_{X,Y}` is onto the product** (Lemma 15.59): `K_{X,Y} K_{X,Y}^* = B`, when `W_X` is an isometry, `W_Y`
carries the left actions, its range commutes with them, and the product of `U` with the free module `𝒩 ⊗ Y̲` is
self-adjoint. -/
theorem placeK_range (hWX : WXᴴ * WX = 1) (hWY : WYᴴ * WY = 1)
    (hWYl : ∀ η, WY * lV η = adjLeft (Y := Y) F sort η * WY)
    (hΘY : ∀ η, WY * WYᴴ * adjLeft (Y := Y) F sort η = adjLeft (Y := Y) F sort η * (WY * WYᴴ))
    (hH : (balanceWith sort rU (adjLeft (Y := Y) F sort))ᴴ = balanceWith sort rU (adjLeft (Y := Y) F sort)) :
    placeK sort rU lV WX WY * (placeK sort rU lV WX WY)ᴴ = balanceWith sort rU lV := by
  set H := balanceWith sort rU (adjLeft (Y := Y) F sort) with hHdef
  have hA : ((1 : Matrix U U ℂ) ⊗ₖ WY) * balanceWith sort rU lV = H * ((1 : Matrix U U ℂ) ⊗ₖ WY) :=
    balanceWith_mapR_free sort rU WY hWYl
  have hΘ : ((1 : Matrix U U ℂ) ⊗ₖ (WY * WYᴴ)) * H = H * ((1 : Matrix U U ℂ) ⊗ₖ (WY * WYᴴ)) :=
    balanceWith_commute_right (fun η => hΘY η)
  have hB' : balanceWith sort rU lV * ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ) = ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ) * H := by
    have e1 : ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ) * ((1 : Matrix U U ℂ) ⊗ₖ WY) = 1 := by
      rw [← mul_kronecker_mul, Matrix.one_mul, hWY, one_kronecker_one]
    have e2 : ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ) * ((1 : Matrix U U ℂ) ⊗ₖ (WY * WYᴴ)) = (1 : Matrix U U ℂ) ⊗ₖ WYᴴ := by
      rw [← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hWY, Matrix.one_mul]
    calc balanceWith sort rU lV * ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ)
        = ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ) * (((1 : Matrix U U ℂ) ⊗ₖ WY) * balanceWith sort rU lV) *
            ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ) := by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
      _ = ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ) * (H * ((1 : Matrix U U ℂ) ⊗ₖ (WY * WYᴴ))) := by
            rw [hA]; simp only [Matrix.mul_assoc]; rw [← mul_kronecker_mul, Matrix.one_mul]
      _ = ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ) * H := by rw [← hΘ, ← Matrix.mul_assoc, e2]
  have hK : placeK sort rU lV WX WY = ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ) * freeRA sort Y rU * (WXᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    unfold placeK partIns freeRA
    have e : WXᴴ ⊗ₖ (WYᴴ * unitIns (F := F) sort Y) =
        ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ) * ((1 : Matrix U U ℂ) ⊗ₖ unitIns (F := F) sort Y) *
          (WXᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB']
    simp only [Matrix.mul_assoc]
    rfl
  have hR := freeRA_range sort Y hrU hH
  have hX : (WXᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (WXᴴ ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, ← mul_kronecker_mul, hWX,
      Matrix.one_mul, one_kronecker_one]
  rw [hK, conjTranspose_mul, conjTranspose_mul,
    show ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ) * freeRA sort Y rU * (WXᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
      ((WXᴴ ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * ((freeRA sort Y rU)ᴴ * ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ)ᴴ)) =
      ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ) * freeRA sort Y rU * ((WXᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (WXᴴ ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) * (freeRA sort Y rU)ᴴ * ((1 : Matrix U U ℂ) ⊗ₖ WYᴴ)ᴴ by
      simp only [Matrix.mul_assoc], hX, Matrix.mul_one, Matrix.mul_assoc _ (freeRA sort Y rU), hR,
    conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, Matrix.mul_assoc, ← hA,
    ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hWY, one_kronecker_one, Matrix.one_mul]

/-- **The passage on the parts, as a square** (Lemma 15.59): from `c K_{X,Y} = K_{Y,X} (1_𝒩 ⊗ C)` with `c^* c = B`,
`B K_{X,Y} = K_{X,Y}` and `C` unitary,
`K_{Y,X}^* c K_{X,Y} = (K_{Y,X}^* K_{Y,X}) (1_𝒩 ⊗ C) = (1_𝒩 ⊗ C)(K_{X,Y}^* K_{X,Y})`. -/
theorem placeK_square {KXY : Matrix (U × V) ((F.Tup sort × X) × Y) ℂ} {KYX : Matrix (V × U) ((F.Tup sort × Y) × X) ℂ}
    {c : Matrix (V × U) (U × V) ℂ} {E : Matrix (U × V) (U × V) ℂ} (Cm : Matrix (Y × X) (X × Y) ℂ)
    (h : c * KXY = KYX * oneKronAssoc (F := F) sort Cm) (hE : cᴴ * c = E) (hEK : E * KXY = KXY) (hC : Cm * Cmᴴ = 1) :
    KYXᴴ * c * KXY = KYXᴴ * KYX * oneKronAssoc (F := F) sort Cm ∧
      KYXᴴ * KYX * oneKronAssoc (F := F) sort Cm = oneKronAssoc (F := F) sort Cm * (KXYᴴ * KXY) := by
  have hC' : oneKronAssoc (F := F) sort Cm * (oneKronAssoc (F := F) sort Cm)ᴴ = 1 := by
    rw [oneKronAssoc, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, hC, one_kronecker_one, submatrix_one_equiv]
  refine ⟨by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc], ?_⟩
  calc KYXᴴ * KYX * oneKronAssoc (F := F) sort Cm
      = oneKronAssoc (F := F) sort Cm * (oneKronAssoc (F := F) sort Cm)ᴴ * (KYXᴴ * KYX * oneKronAssoc (F := F) sort Cm) := by
        rw [hC', Matrix.one_mul]
    _ = oneKronAssoc (F := F) sort Cm * ((KYX * oneKronAssoc (F := F) sort Cm)ᴴ * (KYX * oneKronAssoc (F := F) sort Cm)) := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = oneKronAssoc (F := F) sort Cm * ((c * KXY)ᴴ * (c * KXY)) := by rw [h]
    _ = oneKronAssoc (F := F) sort Cm * (KXYᴴ * (E * KXY)) := by
        rw [conjTranspose_mul, ← hE]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hEK]

end Parts

end SymPlGH.Paper.Section15Steps
