module

public import SymPlGH.Paper.Section15StepsBundlesLegs
public import SymPlGH.Paper.Section15StepsBothSidesListPass
public import SymPlGH.Paper.Section14StepsDualCarrier
public import SymPlGH.Paper.Section15StepsLiftsPlaces

/-!
# Section 15.11, Lemma 15.56 (iv): the fine classes pass the longer lists

Over the list algebra with further numbers `𝒩' = 𝒩 ⊗ ℛ`, a wire `U` that passes the list wire by the inverse `ρ` of
the passage of the lists through it, and then a string `Y` by a map of carriers `S`, passes `𝒩' ⊗ Y` as follows:
carried by `Γ_Y : 𝒩' ⊗ Y → (𝒩 ⊗ Y) ⊗ ℛ`, it passes `𝒩 ⊗ Y` as before and then the further lists `ℛ` by `ρ`.

* `PassBeside`: `(Γ ⊗ 1) c' = (c then B) (1 ⊗ Γ)`, the passage `c'` over the longer lists read through `Γ` as the
  passage `c` followed by the passage `B` through the factor `ℛ`;
* `passBeside_iff_block`: the same, on the blocks of the passages;
* `listPass_appended`: the passage of `U` through `𝒩' ⊗ Y`, the lists passed by `ρ` and the string by `S`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Beside

variable {W W' R U : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype R] [DecidableEq R]
  [Fintype U] [DecidableEq U]

/-- **A passage over the longer lists, read through `Γ`**: `(Γ ⊗ 1) c' = (c then B) (1 ⊗ Γ)`, the wire `U` passing
`W' ≅ W ⊗ R` by its passage `c` through `W` followed by its passage `B` through `R` (Lemma 15.56, (iv)). -/
def PassBeside (Γ : Matrix (W × R) W' ℂ) (c' : Matrix (W' × U) (U × W') ℂ) (c : Matrix (W × U) (U × W) ℂ)
    (B : Matrix (R × U) (U × R) ℂ) : Prop :=
  (Γ ⊗ₖ (1 : Matrix U U ℂ)) * c' = successiveCarrierPassage c B * ((1 : Matrix U U ℂ) ⊗ₖ Γ)

/-- The blocks of a map `D ⊗ Y → X ⊗ D`. -/
def rectBlock {X Y D : Type} (p : Matrix (X × D) (D × Y) ℂ) (a b : D) : Matrix X Y ℂ :=
  fun x y => p (x, a) (b, y)

theorem rectBlock_ext {X Y D : Type} {c₁ c₂ : Matrix (X × D) (D × Y) ℂ}
    (h : ∀ a b, rectBlock c₁ a b = rectBlock c₂ a b) : c₁ = c₂ := by
  ext ⟨x, a⟩ ⟨b, y⟩
  exact congrFun (congrFun (h a b) x) y

theorem rectBlock_kron_one_mul {X X' Y D : Type} [Fintype X] [Fintype D] [DecidableEq D]
    (J : Matrix X' X ℂ) (p : Matrix (X × D) (D × Y) ℂ) (a b : D) :
    rectBlock ((J ⊗ₖ (1 : Matrix D D ℂ)) * p) a b = J * rectBlock p a b := by
  ext y z
  simp only [rectBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero]
  exact Finset.sum_congr rfl fun x _ => by simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem rectBlock_mul_one_kron {X Y Y' D : Type} [Fintype Y] [Fintype D] [DecidableEq D]
    (p : Matrix (X × D) (D × Y) ℂ) (J : Matrix Y Y' ℂ) (a b : D) :
    rectBlock (p * ((1 : Matrix D D ℂ) ⊗ₖ J)) a b = rectBlock p a b * J := by
  ext y z
  simp only [rectBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]
  rw [Fintype.sum_eq_single b (fun x hx => by simp [hx])]
  simp only [mul_ite, mul_zero, ite_true]

theorem rectBlock_eq {X D : Type} (p : Matrix (X × D) (D × X) ℂ) (a b : D) : rectBlock p a b = passageBlock p a b :=
  rfl

theorem passBlock_kronOne_mul {X D : Type} [Fintype X] [Fintype D] [DecidableEq D]
    (J : Matrix X X ℂ) (p : Matrix (X × D) (D × X) ℂ) (a b : D) :
    passageBlock ((J ⊗ₖ (1 : Matrix D D ℂ)) * p) a b = J * passageBlock p a b :=
  rectBlock_kron_one_mul J p a b

theorem passBlock_mul_oneKron {X D : Type} [Fintype X] [Fintype D] [DecidableEq D]
    (p : Matrix (X × D) (D × X) ℂ) (J : Matrix X X ℂ) (a b : D) :
    passageBlock (p * ((1 : Matrix D D ℂ) ⊗ₖ J)) a b = passageBlock p a b * J :=
  rectBlock_mul_one_kron p J a b

/-- `PassBeside` on the blocks of the passages: `Γ B'(a, b) = (∑ₕ B(h, b) ⊗ B_ℛ(a, h)) Γ`. -/
theorem passBeside_iff_block (Γ : Matrix (W × R) W' ℂ) (c' : Matrix (W' × U) (U × W') ℂ) (c : Matrix (W × U) (U × W) ℂ)
    (B : Matrix (R × U) (U × R) ℂ) :
    PassBeside Γ c' c B ↔
      ∀ a b, Γ * passageBlock c' a b = (∑ h, passageBlock c h b ⊗ₖ passageBlock B a h) * Γ := by
  unfold PassBeside
  constructor
  · intro h a b
    have := congrArg (fun m => rectBlock m a b) h
    simpa only [rectBlock_kron_one_mul, rectBlock_mul_one_kron, rectBlock_eq,
      passageBlock_successiveCarrierPassage] using this
  · intro h
    refine rectBlock_ext fun a b => ?_
    rw [rectBlock_kron_one_mul, rectBlock_mul_one_kron, rectBlock_eq, rectBlock_eq,
      passageBlock_successiveCarrierPassage, h a b]

/-- The relation survives a cut on the right by projections that `Γ` carries one to the other. -/
theorem PassBeside.cutRight {Γ : Matrix (W × R) W' ℂ} {c' : Matrix (W' × U) (U × W') ℂ} {c : Matrix (W × U) (U × W) ℂ}
    {B : Matrix (R × U) (U × R) ℂ} (h : PassBeside Γ c' c B) {Q' : Matrix W' W' ℂ} {Q : Matrix W W ℂ}
    (hQ : Γ * Q' = (Q ⊗ₖ (1 : Matrix R R ℂ)) * Γ) :
    PassBeside Γ (c' * ((1 : Matrix U U ℂ) ⊗ₖ Q')) (c * ((1 : Matrix U U ℂ) ⊗ₖ Q)) B := by
  rw [passBeside_iff_block] at h ⊢
  intro a b
  rw [passBlock_mul_oneKron, ← Matrix.mul_assoc, h a b, Matrix.mul_assoc, hQ, ← Matrix.mul_assoc,
    Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [passBlock_mul_oneKron, ← mul_kronecker_mul, Matrix.mul_one]

/-- The relation survives a cut on the left by projections that `Γ` carries one to the other. -/
theorem PassBeside.cutLeft {Γ : Matrix (W × R) W' ℂ} {c' : Matrix (W' × U) (U × W') ℂ} {c : Matrix (W × U) (U × W) ℂ}
    {B : Matrix (R × U) (U × R) ℂ} (h : PassBeside Γ c' c B) {Q' : Matrix W' W' ℂ} {Q : Matrix W W ℂ}
    (hQ : Γ * Q' = (Q ⊗ₖ (1 : Matrix R R ℂ)) * Γ) :
    PassBeside Γ ((Q' ⊗ₖ (1 : Matrix U U ℂ)) * c') ((Q ⊗ₖ (1 : Matrix U U ℂ)) * c) B := by
  rw [passBeside_iff_block] at h ⊢
  intro a b
  rw [passBlock_kronOne_mul, ← Matrix.mul_assoc, hQ, Matrix.mul_assoc, h a b, ← Matrix.mul_assoc,
    Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [passBlock_kronOne_mul, ← mul_kronecker_mul, Matrix.one_mul]

theorem PassBeside.smul {Γ : Matrix (W × R) W' ℂ} {c' : Matrix (W' × U) (U × W') ℂ} {c : Matrix (W × U) (U × W) ℂ}
    {B : Matrix (R × U) (U × R) ℂ} (h : PassBeside Γ c' c B) (κ : ℂ) : PassBeside Γ (κ • c') (κ • c) B := by
  rw [passBeside_iff_block] at h ⊢
  intro a b
  rw [passageBlock_smul, Matrix.mul_smul, h a b]
  simp only [passageBlock_smul, smul_kronecker, ← Finset.smul_sum, Matrix.smul_mul]

/-- **The relation for the passage carried across `Θ`** (15.thetapass), for `Θ`, `Θ'` that `Γ` carries one to the
other together with their adjoints. -/
theorem PassBeside.theta {Γ : Matrix (W × R) W' ℂ} {c' : Matrix (W' × U) (U × W') ℂ} {c : Matrix (W × U) (U × W) ℂ}
    {B : Matrix (R × U) (U × R) ℂ} (h : PassBeside Γ c' c B) (κ : ℂ) {Θ' : Matrix W' W' ℂ} {Θ : Matrix W W ℂ}
    (h1 : Γ * Θ' = (Θ ⊗ₖ (1 : Matrix R R ℂ)) * Γ) (h2 : Γ * Θ'ᴴ = (Θᴴ ⊗ₖ (1 : Matrix R R ℂ)) * Γ) :
    PassBeside Γ (thetaPass κ Θ' c') (thetaPass κ Θ c) B :=
  ((h.cutLeft h1).cutRight h2).smul κ⁻¹

/-- **Strings, letter by letter**: the relation for two wires gives the relation for the string of the two, the
further lists passing the string letter by letter. -/
theorem PassBeside.cable {U₁ U₂ : Type} [Fintype U₁] [DecidableEq U₁] [Fintype U₂] [DecidableEq U₂]
    {Γ : Matrix (W × R) W' ℂ} {c₁' : Matrix (W' × U₁) (U₁ × W') ℂ} {c₁ : Matrix (W × U₁) (U₁ × W) ℂ}
    {B₁ : Matrix (R × U₁) (U₁ × R) ℂ} {c₂' : Matrix (W' × U₂) (U₂ × W') ℂ} {c₂ : Matrix (W × U₂) (U₂ × W) ℂ}
    {B₂ : Matrix (R × U₂) (U₂ × R) ℂ} (h₁ : PassBeside Γ c₁' c₁ B₁) (h₂ : PassBeside Γ c₂' c₂ B₂) :
    PassBeside Γ (successiveCablePassage c₁' c₂') (successiveCablePassage c₁ c₂) (successiveCablePassage B₁ B₂) := by
  rw [passBeside_iff_block] at h₁ h₂ ⊢
  rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  rw [passageBlock_successiveCablePassage, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc, h₂, ← Matrix.mul_assoc]
  congr 1
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage, mul_kronecker_mul]

theorem letterPassDual_compress {X Y D : Type} [Fintype X] [Fintype Y] [Fintype D] [DecidableEq D]
    (A : Matrix Y X ℂ) (c : Matrix (X × D) (D × X) ℂ) (Bm : Matrix X Y ℂ) :
    letterPassDual ((A ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ Bm)) =
      (Bmᴴ ⊗ₖ (1 : Matrix D D ℂ)) * letterPassDual c * ((1 : Matrix D D ℂ) ⊗ₖ Aᴴ) := by
  ext ⟨y, a⟩ ⟨b, y'⟩
  have hL : ∀ g : D → ℂ, (∑ x, star (if x = b then g x else 0)) = star (g b) := fun g => by
    rw [Fintype.sum_eq_single b (fun x hx => by simp [hx])]; simp
  have hR : ∀ g : D → X → ℂ, (∑ x, ∑ x₁, if x = b then g x x₁ else 0) = ∑ x₁, g b x₁ := fun g => by
    rw [Fintype.sum_eq_single b (fun x hx => by simp [hx])]; simp
  simp only [letterPassDual, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hL, hR, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem letterPassDual_successive {X Y D : Type} [Fintype D] (c : Matrix (X × D) (D × X) ℂ)
    (B : Matrix (Y × D) (D × Y) ℂ) :
    letterPassDual (successiveCarrierPassage c B) = successiveCarrierPassage (letterPassDual c) (letterPassDual B) := by
  ext ⟨⟨x, y⟩, a⟩ ⟨b, ⟨x', y'⟩⟩
  simp only [letterPassDual, of_apply, successiveCarrierPassage_apply, star_sum, star_mul']

/-- **The relation for the dual of a wire**: the passages through the dual are the mates. -/
theorem PassBeside.dual {Γ : Matrix (W × R) W' ℂ} {c' : Matrix (W' × U) (U × W') ℂ} {c : Matrix (W × U) (U × W) ℂ}
    {B : Matrix (R × U) (U × R) ℂ} (h : PassBeside Γ c' c B) (hu : Γ * Γᴴ = 1 ∧ Γᴴ * Γ = 1) :
    PassBeside Γ (letterPassDual c') (letterPassDual c) (letterPassDual B) := by
  unfold PassBeside at h ⊢
  have hc : c' = (Γᴴ ⊗ₖ (1 : Matrix U U ℂ)) * successiveCarrierPassage c B * ((1 : Matrix U U ℂ) ⊗ₖ Γ) := by
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, ← mul_kronecker_mul, hu.2, Matrix.one_mul, one_kronecker_one,
      Matrix.one_mul]
  rw [hc, letterPassDual_compress, conjTranspose_conjTranspose, letterPassDual_successive, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← mul_kronecker_mul, hu.1, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]

end Beside

section Lists

/-- Four sums with the last one first. -/
theorem sum_rot4_last {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ d, ∑ a, ∑ b, ∑ c, f a b c d = ∑ p : D × A × B × C, f p.2.1 p.2.2.1 p.2.2.2 p.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2, p.1, p.2.1, p.2.2.1)
      invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {U Y : Type} [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y]

theorem longOut_apply' (Pc : F.Carrier Y) (z : F.Tup s) (y : Y) (r : F.Tup t) (w : F.Tup s) (rt : F.Tup t) (y₁ : Y) :
    longOut F s t Pc ((z, y), r) (F.tupJoin t s w rt, y₁) = if z = w then F.framePassage Pc t (y, r) (rt, y₁) else 0 := by
  simp only [longOut, submatrix_apply, longMidEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.prodAssoc_apply, Equiv.refl_apply, CodeFamily.tupJoinEquiv, Equiv.coe_fn_symm_mk, F.tupSplit_tupJoin,
    kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem listRhoPass_appendSort_apply (PU : F.Carrier U) (z a : F.Tup s) (rt b : F.Tup t) (v u : U) :
    listRhoPass F (CodeFamily.appendSort t s) PU (F.tupJoin t s z rt, v) (u, F.tupJoin t s a b) =
      ∑ m, listRhoPass F s PU (z, m) (u, a) * listRhoPass F t PU (rt, v) (m, b) := by
  simp only [listRhoPass, conjTranspose_apply]
  change star (cableBlocks (fun i => PU.pass (CodeFamily.appendSort t s i)) (F.tupJoin t s a b)
    (F.tupJoin t s z rt) u v) = _
  rw [F.cableBlocks_appendSort (fun r => PU.pass r) t s, Matrix.mul_apply, star_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [star_mul']
  rfl

/-- **The Yang–Baxter relation of `ℛ`, `U` and the string**: for a map of carriers `S : U Y → Y U`, the passage of
`U` through `ℛ` and then `Y`, carried by the passage `Φ` of `ℛ` through `Y`, is its passage through `Y` and then `ℛ`. -/
theorem framePassage_rho_braid (PU : F.Carrier U) (Pc : F.Carrier Y) {S : Matrix (Y × U) (U × Y) ℂ}
    (hS : CodeFamily.Carrier.Hom (PU.tensor Pc) (Pc.tensor PU) S) :
    (F.framePassage Pc t ⊗ₖ (1 : Matrix U U ℂ)) * successiveCarrierPassage (listRhoPass F t PU) S =
      successiveCarrierPassage S (listRhoPass F t PU) * ((1 : Matrix U U ℂ) ⊗ₖ F.framePassage Pc t) := by
  have hc := rhoPass_framePassage_comm (F := F) (w := t) PU Pc hS
  unfold CommutesPass at hc
  obtain ⟨u1, u2⟩ := framePassage_unitary F t Pc
  set Φ := F.framePassage Pc t
  have k1 : (Φ ⊗ₖ (1 : Matrix U U ℂ)) * (Φᴴ ⊗ₖ (1 : Matrix U U ℂ)) = 1 := by
    rw [← mul_kronecker_mul, u1, Matrix.one_mul, one_kronecker_one]
  have k2 : ((1 : Matrix U U ℂ) ⊗ₖ Φᴴ) * ((1 : Matrix U U ℂ) ⊗ₖ Φ) = 1 := by
    rw [← mul_kronecker_mul, u2, Matrix.one_mul, one_kronecker_one]
  calc (Φ ⊗ₖ (1 : Matrix U U ℂ)) * successiveCarrierPassage (listRhoPass F t PU) S
      = (Φ ⊗ₖ (1 : Matrix U U ℂ)) * (successiveCarrierPassage (listRhoPass F t PU) S *
          ((1 : Matrix U U ℂ) ⊗ₖ Φᴴ)) * ((1 : Matrix U U ℂ) ⊗ₖ Φ) := by
        rw [Matrix.mul_assoc _ _ ((1 : Matrix U U ℂ) ⊗ₖ Φ), Matrix.mul_assoc, k2, Matrix.mul_one]
    _ = (Φ ⊗ₖ (1 : Matrix U U ℂ)) * (Φᴴ ⊗ₖ (1 : Matrix U U ℂ)) * successiveCarrierPassage S (listRhoPass F t PU) *
          ((1 : Matrix U U ℂ) ⊗ₖ Φ) := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [k1, Matrix.one_mul]

/-- **The passage of `U` through `𝒩' ⊗ Y` over the longer lists** (Lemma 15.56, (iv)): the lists passed by `ρ` and
the string by a map of carriers `S`; carried by `Γ_Y` it is the passage through `𝒩 ⊗ Y` followed by the passage of
`U` through the further lists by `ρ`. -/
theorem listPass_appended (PU : F.Carrier U) (Pc : F.Carrier Y) {S : Matrix (Y × U) (U × Y) ℂ}
    (hS : CodeFamily.Carrier.Hom (PU.tensor Pc) (Pc.tensor PU) S) :
    PassBeside (longOut F s t Pc) (successiveCarrierPassage (listRhoPass F (CodeFamily.appendSort t s) PU) S)
      (successiveCarrierPassage (listRhoPass F s PU) S) (listRhoPass F t PU) := by
  have hYB := framePassage_rho_braid F t PU Pc hS
  unfold PassBeside
  ext ⟨⟨⟨z, y⟩, r⟩, u⟩ ⟨u', ⟨z', y'⟩⟩
  rw [← F.tupJoin_tupSplit t s z']
  generalize (F.tupSplit t s z').1 = a
  generalize (F.tupSplit t s z').2 = b
  have e : ∀ m, ∑ rt, ∑ y₁, F.framePassage Pc t (y, r) (rt, y₁) *
        ∑ h, listRhoPass F t PU (rt, h) (m, b) * S (y₁, u) (h, y') =
      ∑ y₂, ∑ r₂, (∑ h, S (y, h) (m, y₂) * listRhoPass F t PU (r, u) (h, r₂)) *
        F.framePassage Pc t (y₂, r₂) (b, y') := by
    intro m
    have e := congrFun (congrFun hYB ((y, r), u)) (m, (b, y'))
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      successiveCarrierPassage_apply] at e
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      ite_true, Finset.mem_univ] at e
    rw [Fintype.sum_eq_single m (fun x hx => by simp [hx])] at e
    simpa only [ite_true] using e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply]
  rw [F.sum_tupJoin t s]
  simp only [longOut_apply', listRhoPass_appendSort_apply]
  rw [Fintype.sum_eq_single z (fun w hw => by simp [Ne.symm hw])]
  rw [Fintype.sum_eq_single u' (fun x hx => by simp [hx])]
  rw [Fintype.sum_eq_single a (fun x hx => by simp [hx])]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hL : ∑ rt, ∑ y₁, F.framePassage Pc t (y, r) (rt, y₁) *
        ∑ h, (∑ m, listRhoPass F s PU (z, m) (u', a) * listRhoPass F t PU (rt, h) (m, b)) * S (y₁, u) (h, y') =
      ∑ m, listRhoPass F s PU (z, m) (u', a) * ∑ rt, ∑ y₁, F.framePassage Pc t (y, r) (rt, y₁) *
        ∑ h, listRhoPass F t PU (rt, h) (m, b) * S (y₁, u) (h, y') := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum_rot4_last]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hR : ∑ y₂, ∑ r₂, (∑ h, (∑ m, listRhoPass F s PU (z, m) (u', a) * S (y, h) (m, y₂)) *
        listRhoPass F t PU (r, u) (h, r₂)) * F.framePassage Pc t (y₂, r₂) (b, y') =
      ∑ m, listRhoPass F s PU (z, m) (u', a) * ∑ y₂, ∑ r₂, (∑ h, S (y, h) (m, y₂) *
        listRhoPass F t PU (r, u) (h, r₂)) * F.framePassage Pc t (y₂, r₂) (b, y') := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum_rot4_last]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, hR]
  exact Finset.sum_congr rfl fun m _ => by rw [e m]

/-- **The further lists pass a string of two carriers letter by letter.** -/
theorem listRhoPass_tensor (P₁ : F.Carrier U) (P₂ : F.Carrier Y) :
    listRhoPass F t (P₁.tensor P₂) = successiveCablePassage (listRhoPass F t P₁) (listRhoPass F t P₂) := by
  ext ⟨r, ⟨x, y⟩⟩ ⟨⟨x', y'⟩, r'⟩
  simp only [listRhoPass, conjTranspose_apply, successiveCablePassage, passageBlock, Matrix.mul_apply]
  change star (cableBlocks (fun i => (P₁.tensor P₂).pass (t i)) r' r (x', y') (x, y)) = _
  rw [F.cableBlocks_tensor P₁ P₂ t, star_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [star_mul']
  rfl

/-- **The further lists pass the dual of a carrier by the mate.** -/
theorem letterPassDual_listRhoPass (P₀ : F.Carrier U) :
    letterPassDual (listRhoPass F t P₀) = listRhoPass F t (StepsDualCarrier.dualCarrier P₀) := by
  ext ⟨r, x⟩ ⟨x', r'⟩
  simp only [letterPassDual, of_apply, listRhoPass, conjTranspose_apply, star_star]
  change cableBlocks (fun i => P₀.pass (t i)) r r' x' x =
    star (cableBlocks (fun i => (StepsDualCarrier.dualCarrier P₀).pass (t i)) r' r x' x)
  rw [StepsDualCarrier.cableBlocks_mate, star_star]

/-- **The further lists pass the empty string literally.** -/
theorem listRhoPass_unitC :
    listRhoPass F t (CodeFamily.Carrier.unitC F) = Matrix.of fun p r => if p.1 = r.2 then 1 else 0 := by
  ext ⟨r, x⟩ ⟨x', r'⟩
  simp only [listRhoPass, conjTranspose_apply, of_apply]
  change star (cableBlocks (fun i => (CodeFamily.Carrier.unitC F).pass (t i)) r' r x' x) = _
  rw [cableBlocks_unitC]
  by_cases h : r' = r
  · subst h; simp
  · simp [h, Ne.symm h]

end Lists

end SymPlGH.Paper.Section15Steps
