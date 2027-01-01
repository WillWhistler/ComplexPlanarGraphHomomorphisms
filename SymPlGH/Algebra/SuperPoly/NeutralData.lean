module

public import SymPlGH.Algebra.SuperPoly.Reorder
public import SymPlGH.Algebra.SuperPoly.OrthoProj

/-!
# Neutral states as tensors

See Section 15.

`NeutralData` abstracts the neutral states of the verification category read in the fibre: a set of
factors (tensors on class sequences), each supported on its class sequence and even, containing the unit
and closed under place permutations (the cabled symmetries), tensor products, contraction of a tail with
the conjugate of a state (composition with the adjoint of a state), and the class parity signs (the curls on
the positions of a set of classes). `NeutralData.N col` is the complex span of its tensors on `col`.

The closure properties pass to the spans, and the maps used in the projection argument have adjoints for
the Hermitian form `herm`: place permutations (by the inverse permutation), the isotypic projection (by
itself), tensoring with a tensor (by contraction with it) and the parts of fixed class parities (by
themselves).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperPoly

open Equiv

variable {C : Type} [Fintype C] [LinearOrder C] {W : Type} [Fintype W] [DecidableEq W]
  {cls : W → C} {p : W → ZMod 2} {ε : C → ZMod 2}

/-- Contraction of the tail of a tensor with the conjugate of a tensor. -/
def contractVec {n m : ℕ} (x : (Fin (n + m) → W) → ℂ) (y : (Fin m → W) → ℂ) : (Fin n → W) → ℂ :=
  fun v => ∑ w, x (Fin.append v w) * star (y w)

variable (cls p) in
/-- **Neutral states as tensors**: the axioms of Section 15 read in the fibre. -/
structure NeutralData where
  St : Set (Factor C W)
  supp : ∀ F ∈ St, F.Supp cls
  even : ∀ F ∈ St, F.Even cls p
  unit_mem : Factor.unit C W ∈ St
  perm_mem : ∀ {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ}, (⟨n, col, x⟩ : Factor C W) ∈ St →
    ∀ σ : Perm (Fin n), (⟨n, fun i => col (σ⁻¹ i), permVec p σ x⟩ : Factor C W) ∈ St
  tensor_mem : ∀ {F G : Factor C W}, F ∈ St → G ∈ St → F.tensor G ∈ St
  contract_mem : ∀ {n m : ℕ} {col : Fin (n + m) → C} {col₂ : Fin m → C} {x : (Fin (n + m) → W) → ℂ}
    {y : (Fin m → W) → ℂ}, (⟨n + m, col, x⟩ : Factor C W) ∈ St → (⟨m, col₂, y⟩ : Factor C W) ∈ St →
      (⟨n, fun i => col (Fin.castAdd m i), contractVec x y⟩ : Factor C W) ∈ St
  parity_mem : ∀ {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ}, (⟨n, col, x⟩ : Factor C W) ∈ St →
    ∀ T : Finset C, (⟨n, col, classParitySign cls p T x⟩ : Factor C W) ∈ St

namespace NeutralData

variable (D : NeutralData cls p)

/-- The complex span of the neutral tensors on a class sequence. -/
def N {n : ℕ} (col : Fin n → C) : Submodule ℂ ((Fin n → W) → ℂ) :=
  Submodule.span ℂ {x | (⟨n, col, x⟩ : Factor C W) ∈ D.St}

/-- The tensor of a neutral state lies in the neutral space of its class sequence. -/
theorem mem_N_of_mem {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ}
    (h : (⟨n, col, x⟩ : Factor C W) ∈ D.St) : x ∈ D.N col := Submodule.subset_span h

/-- A linear map carrying the neutral tensors on one class sequence to the span on another carries the
span. -/
theorem map_N {n m : ℕ} {col : Fin n → C} {col' : Fin m → C}
    (f : ((Fin n → W) → ℂ) →ₗ[ℂ] ((Fin m → W) → ℂ))
    (hf : ∀ x, (⟨n, col, x⟩ : Factor C W) ∈ D.St → f x ∈ D.N col') {x : (Fin n → W) → ℂ}
    (hx : x ∈ D.N col) : f x ∈ D.N col' := by
  have : D.N col ≤ (D.N col').comap f := Submodule.span_le.mpr fun y hy => hf y hy
  exact this hx

/-- Every tensor of the neutral space of a class sequence is supported on that class sequence. -/
theorem N_supported {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ} (hx : x ∈ D.N col) :
    Supported cls col x := by
  have : D.N col ≤ supportedSub cls col := Submodule.span_le.mpr fun _ hy => D.supp _ hy
  exact this hx

/-- Neutral tensors are closed under graded permutation. -/
theorem N_permVec {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ} (hx : x ∈ D.N col)
    (σ : Perm (Fin n)) : permVec p σ x ∈ D.N (fun i => col (σ⁻¹ i)) :=
  D.map_N (permVec p σ) (fun _ hy => D.mem_N_of_mem (D.perm_mem hy σ)) hx

/-- The class parity sign as a linear map. -/
def paritySignMap {n : ℕ} (T : Finset C) : ((Fin n → W) → ℂ) →ₗ[ℂ] ((Fin n → W) → ℂ) where
  toFun := classParitySign cls p T
  map_add' x y := by funext v; simp [classParitySign, mul_add]
  map_smul' c x := by funext v; simp [classParitySign]; ring

/-- The class parity sign maps the neutral space to itself. -/
theorem N_classParitySign {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ} (hx : x ∈ D.N col)
    (T : Finset C) : classParitySign cls p T x ∈ D.N col :=
  D.map_N (paritySignMap (cls := cls) (p := p) T) (fun _ hy => D.mem_N_of_mem (D.parity_mem hy T)) hx

/-- Neutral tensors are closed under parity projections. -/
theorem N_parProj {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ} (hx : x ∈ D.N col)
    (π : C → ZMod 2) : parProj cls p π x ∈ D.N col := by
  rw [parProj_eq_sum]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun T _ =>
    Submodule.smul_mem _ _ (D.N_classParitySign hx T))

/-- Neutral tensors are closed under the isotypic projection. -/
theorem N_isoProj {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ} (hx : x ∈ D.N col) :
    isoProj p ε col x ∈ D.N col := by
  rw [isoProj_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ ?_)
  have h := D.N_permVec hx σ
  have hcol : (fun i => col (σ⁻¹ i)) = col := by
    funext i
    have := (mem_classPerms.mp hσ) (σ⁻¹ i)
    simp only [Perm.inv_def, Equiv.apply_symm_apply] at this
    rw [Perm.inv_def, ← this]
  rwa [hcol] at h

/-- Tensoring with a tensor on the right, as a linear map. -/
def tensorRight {n m : ℕ} (y : (Fin m → W) → ℂ) :
    ((Fin n → W) → ℂ) →ₗ[ℂ] ((Fin (n + m) → W) → ℂ) where
  toFun x := tensorVec x y
  map_add' x x' := by funext u; simp [tensorVec, add_mul]
  map_smul' c x := by funext u; simp [tensorVec, mul_assoc]

/-- Tensoring with a tensor on the left, as a linear map. -/
def tensorLeft {n m : ℕ} (x : (Fin n → W) → ℂ) :
    ((Fin m → W) → ℂ) →ₗ[ℂ] ((Fin (n + m) → W) → ℂ) where
  toFun y := tensorVec x y
  map_add' y y' := by funext u; simp [tensorVec, mul_add]
  map_smul' c y := by funext u; simp [tensorVec]; ring

/-- Neutral tensors are closed under tensor products. -/
theorem N_tensor {n m : ℕ} {col₁ : Fin n → C} {col₂ : Fin m → C} {x : (Fin n → W) → ℂ}
    {y : (Fin m → W) → ℂ} (hx : x ∈ D.N col₁) (hy : y ∈ D.N col₂) :
    tensorVec x y ∈ D.N (Fin.append col₁ col₂) := by
  have step : ∀ y', (⟨m, col₂, y'⟩ : Factor C W) ∈ D.St → tensorVec x y' ∈ D.N (Fin.append col₁ col₂) :=
    fun y' hy' => D.map_N (tensorRight y') (fun x' hx' =>
      D.mem_N_of_mem (show (⟨n + m, Fin.append col₁ col₂, tensorRight y' x'⟩ : Factor C W) ∈ D.St from
        D.tensor_mem (F := ⟨n, col₁, x'⟩) (G := ⟨m, col₂, y'⟩) hx' hy')) hx
  exact D.map_N (tensorLeft x) step hy

/-- Contraction with a tensor, as a linear map. -/
def contractRight {n m : ℕ} (y : (Fin m → W) → ℂ) :
    ((Fin (n + m) → W) → ℂ) →ₗ[ℂ] ((Fin n → W) → ℂ) where
  toFun x := contractVec x y
  map_add' x x' := by funext v; simp [contractVec, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by funext v; simp [contractVec, Finset.mul_sum, mul_assoc]

/-- Neutral tensors are closed under contraction with neutral tensors. -/
theorem N_contract {n m : ℕ} {col : Fin (n + m) → C} {col₂ : Fin m → C}
    {x : (Fin (n + m) → W) → ℂ} {y : (Fin m → W) → ℂ} (hx : x ∈ D.N col) (hy : y ∈ D.N col₂) :
    contractVec x y ∈ D.N (fun i => col (Fin.castAdd m i)) := by
  have step : ∀ y', (⟨m, col₂, y'⟩ : Factor C W) ∈ D.St →
      contractVec x y' ∈ D.N (fun i => col (Fin.castAdd m i)) :=
    fun y' hy' => D.map_N (contractRight y') (fun x' hx' => D.mem_N_of_mem (D.contract_mem hx' hy')) hx
  induction hy using Submodule.span_induction with
  | mem y' hy' => exact step y' hy'
  | zero =>
    have : contractVec x (0 : (Fin m → W) → ℂ) = 0 := by funext v; simp [contractVec]
    rw [this]; exact Submodule.zero_mem _
  | add y₁ y₂ _ _ h₁ h₂ =>
    have : contractVec x (y₁ + y₂) = contractVec x y₁ + contractVec x y₂ := by
      funext v; simp [contractVec, mul_add, Finset.sum_add_distrib]
    rw [this]; exact Submodule.add_mem _ h₁ h₂
  | smul c y' _ h =>
    have : contractVec x (c • y') = star c • contractVec x y' := by
      funext v; simp [contractVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    rw [this]; exact Submodule.smul_mem _ _ h

/-! ### Adjoints for the Hermitian form -/

/-- The sign `bitSign e` is real. -/
theorem star_bitSign (e : ZMod 2) : star (bitSign e) = bitSign e := by
  rcases zmod2_cases e with h | h <;> simp [h]

/-- The inversion parity sum of the inverse permutation with the permuted parities equals that of
    the permutation. -/
theorem invSum_inv {n : ℕ} (σ : Perm (Fin n)) (d : Fin n → ZMod 2) :
    invSum σ⁻¹ (fun i => d (σ⁻¹ i)) = invSum σ d := by
  have h := invSum_mul σ σ⁻¹ d
  rw [inv_mul_cancel, invSum_one] at h
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination -h - (invSum σ d) * h2

/-- Graded permutation is unitary for the Hermitian pairing. -/
theorem herm_permVec {n : ℕ} (σ : Perm (Fin n)) (x y : (Fin n → W) → ℂ) :
    herm (permVec p σ x) y = herm x (permVec p σ⁻¹ y) := by
  unfold herm
  simp only [permVec, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Equiv.sum_comp (tuplePerm σ)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hback : (fun a => tuplePerm σ v (σ a)) = v := by funext a; simp [tuplePerm_apply]
  have hback' : (fun a => v (σ⁻¹ a)) = tuplePerm σ v := rfl
  rw [hback, hback', star_mul', star_bitSign]
  have : (invSum σ⁻¹ fun a => p (v (σ⁻¹ a))) = invSum σ fun a => p (v a) :=
    invSum_inv σ (fun a => p (v a))
  have hp : (fun a => p (tuplePerm σ v (σ a))) = fun a => p (v a) := by
    funext a; simp [tuplePerm_apply]
  simp only [hp]
  rw [this]
  ring

/-- The Hermitian pairing is conjugate linear in its first argument. -/
theorem herm_smul_left {n : ℕ} (c : ℂ) (x y : (Fin n → W) → ℂ) :
    herm (c • x) y = star c * herm x y := by
  simp [herm, Finset.mul_sum, mul_assoc]

/-- The Hermitian pairing is linear in its second argument. -/
theorem herm_smul_right {n : ℕ} (c : ℂ) (x y : (Fin n → W) → ℂ) :
    herm x (c • y) = c * herm x y := by
  simp only [herm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- The Hermitian pairing distributes over finite sums in its first argument. -/
theorem herm_sum_left {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → (Fin n → W) → ℂ)
    (y : (Fin n → W) → ℂ) : herm (∑ i ∈ s, f i) y = ∑ i ∈ s, herm (f i) y := by
  simp only [herm, Finset.sum_apply, star_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- The Hermitian pairing distributes over finite sums in its second argument. -/
theorem herm_sum_right {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → (Fin n → W) → ℂ)
    (x : (Fin n → W) → ℂ) : herm x (∑ i ∈ s, f i) = ∑ i ∈ s, herm x (f i) := by
  simp only [herm, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- A class-preserving permutation and its inverse have the same class sign. -/
theorem classSign_inv {n : ℕ} {col : Fin n → C} {σ : Perm (Fin n)} (hσ : σ ∈ classPerms col) :
    classSign ε col σ⁻¹ = classSign ε col σ := by
  have h := classSign_mul (ε := ε) (σ := σ⁻¹) hσ
  rw [inv_mul_cancel] at h
  have h1 : classSign ε col (1 : Perm (Fin n)) = 1 := by simp [classSign, invSum_one]
  rw [h1] at h
  have h2 := classSign_mul_self (ε := ε) col σ
  calc classSign ε col σ⁻¹ = classSign ε col σ⁻¹ * (classSign ε col σ * classSign ε col σ) := by
        rw [h2, mul_one]
    _ = (classSign ε col σ⁻¹ * classSign ε col σ) * classSign ε col σ := by ring
    _ = classSign ε col σ := by rw [← h, one_mul]

/-- The class sign is real. -/
theorem star_classSign {n : ℕ} (col : Fin n → C) (σ : Perm (Fin n)) :
    star (classSign ε col σ) = classSign ε col σ := star_bitSign _

/-- **The isotypic projection is self-adjoint.** -/
theorem herm_isoProj {n : ℕ} (col : Fin n → C) (x y : (Fin n → W) → ℂ) :
    herm (isoProj p ε col x) y = herm x (isoProj p ε col y) := by
  rw [isoProj_apply, isoProj_apply, herm_smul_left, herm_smul_right, herm_sum_left, herm_sum_right]
  have hc : star (((classPerms col).card : ℂ)⁻¹) = ((classPerms col).card : ℂ)⁻¹ := by
    simp
  rw [hc]
  congr 1
  refine Finset.sum_nbij' (·⁻¹) (·⁻¹) (fun σ hσ => classPerms_inv hσ) (fun σ hσ => classPerms_inv hσ)
    (fun σ _ => by simp) (fun σ _ => by simp) (fun σ hσ => ?_)
  rw [herm_smul_left, herm_smul_right, herm_permVec, star_classSign, classSign_inv hσ]

/-- The Hermitian pairing of `tensorVec x y` with `w` equals the pairing of `x` with the
    contraction of `w` against `y`. -/
theorem herm_tensorVec {n m : ℕ} (x : (Fin n → W) → ℂ) (y : (Fin m → W) → ℂ)
    (w : (Fin (n + m) → W) → ℂ) : herm (tensorVec x y) w = herm x (contractVec w y) := by
  unfold herm contractVec tensorVec
  rw [← Equiv.sum_comp (Fin.appendEquiv n m), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, star_mul']
  rw [show (Fin.appendEquiv n m) (v, u) = Fin.append v u from rfl]
  ring

/-- Parity projections are self-adjoint for the Hermitian pairing. -/
theorem herm_parProj {n : ℕ} (π : C → ZMod 2) (x y : (Fin n → W) → ℂ) :
    herm (parProj cls p π x) y = herm x (parProj cls p π y) := by
  unfold herm parProj
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

end NeutralData

end SymPlGH.Algebra.SuperPoly
