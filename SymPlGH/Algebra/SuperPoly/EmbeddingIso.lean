module

public import SymPlGH.Algebra.SuperPoly.Embedding
public import SymPlGH.Algebra.SuperPoly.Monomials

/-!
# The embedding is an isomorphism on the isotypic tensors of a monotone class sequence

See Section 15.

For a monotone class sequence `col`, the tensors supported on its tuples and isotypic for the character
`sgn^ε` of the permutations preserving `col` (`IsoTensor col`) are carried by the sign-twisted
embedding bijectively onto the part of the free graded-commutative algebra of multidegree the class
counts of `col` (`embedIso`).

* `isoProj col`: the projection `|G|⁻¹ ∑_{σ ∈ G} sgn^ε(σ) ρ(σ)` onto the isotypic tensors, `G` the
  permutations preserving `col`.
* Injectivity: on one basis vector of the algebra the tuples of `col` that reach it form one orbit of
  `G` (`exists_perm_of_varCount`), on which an isotypic tensor and the embedding transform by the same
  character, so their contributions coincide; a tuple repeating an odd variable is killed by the
  transposition of the two repetitions, whose Koszul sign `p + ε = 1` differs from its character.
* Surjectivity: every basis vector is the product of a tuple with sorted classes
  (`exists_tuple_of_index`), whose classes are then `col`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperPoly

open Equiv

variable {C : Type} [Fintype C] [LinearOrder C] {W : Type} [Fintype W] [DecidableEq W]
  {cls : W → C} {p : W → ZMod 2} {ε : C → ZMod 2}

/-! ### Permutations of the positions -/

/-- `permVec` is a representation. -/
theorem permVec_mul {n : ℕ} (σ τ : Perm (Fin n)) (x : (Fin n → W) → ℂ) :
    permVec p σ (permVec p τ x) = permVec p (σ * τ) x := by
  funext w
  simp only [permVec, LinearMap.coe_mk, AddHom.coe_mk, Perm.mul_apply]
  rw [invSum_mul τ σ]
  simp only [Perm.inv_def, Equiv.apply_symm_apply, bitSign_add]
  ring

/-- The identity permutation acts trivially on tensors. -/
theorem permVec_one {n : ℕ} (x : (Fin n → W) → ℂ) : permVec p 1 x = x := by
  funext w
  simp [permVec, invSum_one]

variable (cls) in
/-- The permutations of the positions preserving a class sequence. -/
def classPerms {n : ℕ} (col : Fin n → C) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ i, col (σ i) = col i

/-- A permutation is class-preserving exactly when it maps each position to a position of the same
    class. -/
theorem mem_classPerms {n : ℕ} {col : Fin n → C} {σ : Perm (Fin n)} :
    σ ∈ classPerms col ↔ ∀ i, col (σ i) = col i := by
  simp [classPerms]

/-- The class-preserving permutations are closed under multiplication. -/
theorem classPerms_mul {n : ℕ} {col : Fin n → C} {σ τ : Perm (Fin n)} (hσ : σ ∈ classPerms col)
    (hτ : τ ∈ classPerms col) : σ * τ ∈ classPerms col := by
  rw [mem_classPerms] at *
  intro i
  rw [Perm.mul_apply, hσ, hτ]

/-- The colour-class permutations are closed under inverses. -/
theorem classPerms_inv {n : ℕ} {col : Fin n → C} {σ : Perm (Fin n)} (hσ : σ ∈ classPerms col) :
    σ⁻¹ ∈ classPerms col := by
  rw [mem_classPerms] at *
  intro i
  have := hσ (σ⁻¹ i)
  simp only [Perm.inv_def, Equiv.apply_symm_apply] at this
  exact this.symm

/-- The identity permutation is class-preserving. -/
theorem one_mem_classPerms {n : ℕ} (col : Fin n → C) : (1 : Perm (Fin n)) ∈ classPerms col := by
  rw [mem_classPerms]; intro i; rfl

/-- The class sign is multiplicative on colour-class permutations. -/
theorem classSign_mul {n : ℕ} {col : Fin n → C} {σ τ : Perm (Fin n)} (hτ : τ ∈ classPerms col) :
    classSign ε col (σ * τ) = classSign ε col σ * classSign ε col τ := by
  unfold classSign
  rw [invSum_mul τ σ, bitSign_add, mul_comm]
  congr 3
  funext a
  have := (mem_classPerms.mp hτ) (τ⁻¹ a)
  simp only [Perm.inv_def, Equiv.apply_symm_apply] at this
  rw [Perm.inv_def, ← this]

/-- The class sign of a permutation squares to `1`. -/
theorem classSign_mul_self {n : ℕ} (col : Fin n → C) (σ : Perm (Fin n)) :
    classSign ε col σ * classSign ε col σ = 1 := bitSign_mul_self _

/-! ### The isotypic tensors -/

variable (cls p ε)

/-- **The isotypic projection** `|G|⁻¹ ∑_{σ ∈ G} sgn^ε(σ) ρ(σ)`, `G` the permutations preserving
`col`. -/
def isoProj {n : ℕ} (col : Fin n → C) : ((Fin n → W) → ℂ) →ₗ[ℂ] ((Fin n → W) → ℂ) :=
  ((classPerms col).card : ℂ)⁻¹ • ∑ σ ∈ classPerms col, classSign ε col σ • permVec p σ

/-- A tensor supported on the tuples of a class sequence. -/
def Supported {n : ℕ} (col : Fin n → C) (x : (Fin n → W) → ℂ) : Prop :=
  ∀ v, x v ≠ 0 → (fun i => cls (v i)) = col

/-- **The isotypic tensors of a class sequence**: supported on its tuples and fixed by the isotypic
projection. -/
def IsoTensor {n : ℕ} (col : Fin n → C) : Submodule ℂ ((Fin n → W) → ℂ) where
  carrier := {x | Supported cls col x ∧ isoProj p ε col x = x}
  add_mem' {x y} hx hy := by
    refine ⟨fun v hv => ?_, by rw [map_add, hx.2, hy.2]⟩
    by_cases h : x v = 0
    · exact hy.1 v (by simpa [h] using hv)
    · exact hx.1 v h
  zero_mem' := ⟨fun v hv => absurd rfl hv, map_zero _⟩
  smul_mem' c x hx := by
    refine ⟨fun v hv => hx.1 v fun h => hv (by simp [h]), by rw [map_smul, hx.2]⟩

variable {cls p ε}

/-- The number of colour-class permutations is nonzero in `ℂ`. -/
theorem card_classPerms_ne_zero {n : ℕ} (col : Fin n → C) :
    ((classPerms col).card : ℂ) ≠ 0 := by
  exact_mod_cast (Finset.card_pos.mpr ⟨1, one_mem_classPerms col⟩).ne'

/-- The isotypic projection is the average, over class-preserving permutations, of the signed
    graded permutations of the tensor. -/
theorem isoProj_apply {n : ℕ} (col : Fin n → C) (x : (Fin n → W) → ℂ) :
    isoProj p ε col x =
      ((classPerms col).card : ℂ)⁻¹ • ∑ σ ∈ classPerms col, classSign ε col σ • permVec p σ x := by
  simp [isoProj]

/-- Class permutations act on the image of the isotypic projection by the character. -/
theorem permVec_isoProj {n : ℕ} {col : Fin n → C} {τ : Perm (Fin n)} (hτ : τ ∈ classPerms col)
    (x : (Fin n → W) → ℂ) :
    permVec p τ (isoProj p ε col x) = classSign ε col τ • isoProj p ε col x := by
  have key : ∑ σ ∈ classPerms col, classSign ε col σ • permVec p (τ * σ) x =
      classSign ε col τ • ∑ σ ∈ classPerms col, classSign ε col σ • permVec p σ x := by
    rw [Finset.smul_sum]
    exact Finset.sum_nbij' (τ * ·) (τ⁻¹ * ·) (fun σ hσ => classPerms_mul hτ hσ)
      (fun σ hσ => classPerms_mul (classPerms_inv hτ) hσ) (fun σ _ => by simp) (fun σ _ => by simp)
      (fun σ hσ => by
        rw [smul_smul, classSign_mul hσ, ← mul_assoc, classSign_mul_self, one_mul])
  rw [isoProj_apply, map_smul, map_sum]
  simp only [map_smul, permVec_mul]
  rw [key, smul_comm]

/-- An isotypic tensor is transformed by the character. -/
theorem permVec_of_mem {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ}
    (hx : x ∈ IsoTensor cls p ε col) {τ : Perm (Fin n)} (hτ : τ ∈ classPerms col) :
    permVec p τ x = classSign ε col τ • x := by
  have h := permVec_isoProj (p := p) (ε := ε) hτ x
  rwa [hx.2] at h

/-- Permuting a supported tensor by a class-preserving permutation keeps it supported. -/
theorem supported_permVec {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ}
    (hx : Supported cls col x) {τ : Perm (Fin n)} (hτ : τ ∈ classPerms col) :
    Supported cls col (permVec p τ x) := by
  intro w hw
  have hx' : x (fun a => w (τ a)) ≠ 0 := by
    intro h; apply hw; simp [permVec, h]
  have e := hx _ hx'
  funext i
  have := congrFun e (τ⁻¹ i)
  simp only [Perm.inv_def, Equiv.apply_symm_apply] at this
  rw [this]
  have := (mem_classPerms.mp hτ) (τ.symm i)
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

/-- **The embedding factors through the isotypic projection.** -/
theorem embed_isoProj {n : ℕ} {col : Fin n → C} (hmono : Monotone col) {x : (Fin n → W) → ℂ}
    (hx : Supported cls col x) : embed cls p ε n (isoProj p ε col x) = embed cls p ε n x := by
  rw [isoProj_apply, map_smul, map_sum]
  have : ∀ σ ∈ classPerms col, embed cls p ε n (classSign ε col σ • permVec p σ x) =
      embed cls p ε n x := by
    intro σ hσ
    rw [map_smul, embed_permVec col hmono σ (mem_classPerms.mp hσ) x hx, smul_smul,
      classSign_mul_self, one_smul]
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (card_classPerms_ne_zero col), one_smul]

/-! ### Injectivity -/

/-- The embedding of a basis tensor is a signed tuple monomial. -/
theorem embed_single {n : ℕ} (v : Fin n → W) :
    embed cls p ε n (Pi.single v 1) = bitSign (twistExp cls p ε v) • tupleMono cls p ε v := by
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [hw]) (by simp)]
  simp

/-- Permuting a basis tensor gives a signed basis tensor of the permuted tuple. -/
theorem permVec_single {n : ℕ} (τ : Perm (Fin n)) (v : Fin n → W) :
    permVec p τ (Pi.single v 1) =
      bitSign (invSum τ fun a => p (v a)) • Pi.single (tuplePerm τ v) 1 := by
  funext w
  simp only [permVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  by_cases h : (fun a => w (τ a)) = v
  · have hw : w = tuplePerm τ v := by
      funext i; rw [tuplePerm_apply, ← h]; simp [Perm.inv_def]
    have hp : (fun a => p (w (τ a))) = fun a => p (v a) := funext fun a => congrArg p (congrFun h a)
    rw [hp, h, Pi.single_eq_same, ← hw, Pi.single_eq_same]
  · have hw : w ≠ tuplePerm τ v := by
      rintro rfl; apply h; funext a; simp [tuplePerm_apply]
    simp [h, hw]

/-- The basis tensor of a tuple is supported on its own class sequence. -/
theorem supported_single {n : ℕ} (v : Fin n → W) :
    Supported cls (fun i => cls (v i)) (Pi.single v (1 : ℂ)) := by
  intro w hw
  by_contra hne
  apply hw
  have : w ≠ v := fun h => hne (by rw [h])
  exact Pi.single_eq_of_ne this 1

/-- The tuple monomial is the ordered product of the generators. -/
theorem tupleMono_eq_prodGen {n : ℕ} (v : Fin n → W) :
    tupleMono cls p ε v = prodGen (tupleVars cls p ε) v := rfl

/-- A coordinate of an isotypic tensor at a tuple repeating an odd variable vanishes. -/
theorem iso_apply_eq_zero_of_not_oddNodup {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ}
    (hx : x ∈ IsoTensor cls p ε col) (v : Fin n → W) (hsupp : (fun i => cls (v i)) = col)
    (hodd : ¬ OddNodup (tupleVars cls p ε) v) : x v = 0 := by
  simp only [OddNodup, not_forall, not_le, exists_prop] at hodd
  obtain ⟨w, hw, hcnt⟩ := hodd
  rw [varCount, count_ofFn_eq_sum, ← Finset.card_filter] at hcnt
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcnt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hcol : ∀ k, col k = cls (v k) := fun k => (congrFun hsupp k).symm
  have hcij : col i = col j := by rw [hcol, hcol, hi, hj]
  have hτ : swap i j ∈ classPerms col := by
    rw [mem_classPerms]
    intro k
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hcij]
    · rw [h2, hcij]
    · rfl
  have hfix : (fun a => v (swap i j a)) = v := by
    funext a
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hi, hj]
    · rw [h2, hi, hj]
    · rfl
  have hfixp : (fun a => p (v (swap i j a))) = fun a => p (v a) := by
    funext a; exact congrArg p (congrFun hfix a)
  have h := congrFun (permVec_of_mem hx hτ) v
  simp only [permVec, LinearMap.coe_mk, AddHom.coe_mk, hfix, hfixp, Pi.smul_apply, smul_eq_mul,
    classSign] at h
  rw [invSum_swap_of_eq hij (fun a => p (v a)) (by show p (v i) = p (v j); rw [hi, hj]),
    invSum_swap_of_eq hij (fun a => ε (col a)) (by show ε (col i) = ε (col j); rw [hcij])] at h
  have hdeg : p (v i) + ε (col i) = 1 := by rw [hcol, hi]; exact hw
  have h2 : (2 : ℂ) * x v = 0 := by
    rcases zmod2_cases (p (v i)) with hp | hp <;> rcases zmod2_cases (ε (col i)) with he | he <;>
      rw [hp, he] at h hdeg
    · exact absurd hdeg (by decide)
    · simp only [bitSign_zero, bitSign_one] at h; linear_combination h
    · simp only [bitSign_zero, bitSign_one] at h; linear_combination -h
    · exact absurd hdeg (by decide)
  simpa using h2

/-- **The embedding is injective on the isotypic tensors of a monotone class sequence.** -/
theorem eq_zero_of_embed_eq_zero {n : ℕ} {col : Fin n → C} (hmono : Monotone col)
    {x : (Fin n → W) → ℂ} (hx : x ∈ IsoTensor cls p ε col) (h0 : embed cls p ε n x = 0) : x = 0 := by
  classical
  funext v
  by_cases hsupp : (fun i => cls (v i)) = col
  swap
  · by_contra hne; exact hsupp (hx.1 v hne)
  by_cases hodd : OddNodup (tupleVars cls p ε) v
  swap
  · exact iso_apply_eq_zero_of_not_oddNodup hx v hsupp hodd
  obtain ⟨u, hu⟩ := (prodGen_eq (X := tupleVars cls p ε) v).1 hodd
  set b := monoIdx (tupleVars cls p ε) v
  set r : (Fin n → W) → ℂ := fun w => (freeBasis (tupleVars cls p ε)).repr (tupleMono cls p ε w) b
  set c : (Fin n → W) → ℂ := fun w => x w * bitSign (twistExp cls p ε w) * r w
  have hrepr : (freeBasis (tupleVars cls p ε)).repr (embed cls p ε n x) b = ∑ w, c w := by
    simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, c, r]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [h0, map_zero, Finsupp.zero_apply] at hrepr
  have hrv : r v = ((u : ℤ) : ℂ) := by
    simp only [r, tupleMono_eq_prodGen, hu, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have hclaim : ∀ w, c w = if ((fun i => cls (w i)) = col ∧ OddNodup (tupleVars cls p ε) w ∧ monoIdx (tupleVars cls p ε) w = b)
      then c v else 0 := by
    intro w
    split_ifs with hP
    · obtain ⟨hcw, hodw, hidx⟩ := hP
      obtain ⟨τ, hτw⟩ := exists_perm_of_varCount v w
        (fun z => varCount_eq_of_monoIdx hodd hodw hidx.symm z)
      have hwτ : w = tuplePerm τ v := funext fun i => by rw [hτw, tuplePerm_apply]
      have hτ : τ ∈ classPerms col := by
        rw [mem_classPerms]
        intro i
        have e1 : cls (w (τ i)) = col (τ i) := congrFun hcw (τ i)
        have e2 : cls (v i) = col i := congrFun hsupp i
        rw [← e1, ← e2, hτw]
        simp [Perm.inv_def]
      have heq := embed_permVec (p := p) (ε := ε) col hmono τ (mem_classPerms.mp hτ)
        (Pi.single v 1) (hsupp ▸ supported_single v)
      rw [permVec_single, map_smul, embed_single, embed_single, ← hwτ] at heq
      have hr := congrArg (fun z => (freeBasis (tupleVars cls p ε)).repr z b) heq
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hr
      have hiso := congrFun (permVec_of_mem hx hτ) w
      have hback : (fun a => w (τ a)) = v := by
        funext a; rw [hwτ, tuplePerm_apply]; simp [Perm.inv_def]
      have hbackp : (fun a => p (w (τ a))) = fun a => p (v a) :=
        funext fun a => congrArg p (congrFun hback a)
      simp only [permVec, LinearMap.coe_mk, AddHom.coe_mk, hback, hbackp, Pi.smul_apply,
        smul_eq_mul] at hiso
      have hcs := classSign_mul_self (ε := ε) col τ
      simp only [c, r]
      linear_combination (-(classSign ε col τ) * (bitSign (twistExp cls p ε w) *
          (freeBasis (tupleVars cls p ε)).repr (tupleMono cls p ε w) b)) * hiso +
        (classSign ε col τ * x v) * hr +
        (x v * (bitSign (twistExp cls p ε v) *
          (freeBasis (tupleVars cls p ε)).repr (tupleMono cls p ε v) b) -
          x w * (bitSign (twistExp cls p ε w) *
          (freeBasis (tupleVars cls p ε)).repr (tupleMono cls p ε w) b)) * hcs
    · by_cases hxw : x w = 0
      · show x w * _ * _ = 0
        rw [hxw, zero_mul, zero_mul]
      have hcw := hx.1 w hxw
      simp only [c, r]
      by_cases hodw : OddNodup (tupleVars cls p ε) w
      · have hidx : monoIdx (tupleVars cls p ε) w ≠ b := fun h => hP ⟨hcw, hodw, h⟩
        obtain ⟨u', hu'⟩ := (prodGen_eq (X := tupleVars cls p ε) w).1 hodw
        rw [tupleMono_eq_prodGen, hu', Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, map_smul,
          Module.Basis.repr_self, Finsupp.smul_apply]
        simp [hidx]
      · rw [tupleMono_eq_prodGen, (prodGen_eq (X := tupleVars cls p ε) w).2 hodw]
        simp
  rw [Finset.sum_congr rfl fun w _ => hclaim w] at hrepr
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const] at hrepr
  have hcard : (Finset.univ.filter fun w : Fin n → W =>
      (fun i => cls (w i)) = col ∧ OddNodup (tupleVars cls p ε) w ∧ monoIdx (tupleVars cls p ε) w = b).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨v, by simp [hsupp, hodd, b]⟩
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul] at hrepr
  have hcv : c v = 0 := by
    rcases mul_eq_zero.mp hrepr.symm with h | h
    · exact absurd (by exact_mod_cast h) hcard
    · exact h
  simp only [c, hrv] at hcv
  have hu0 : ((u : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  have hb0 : bitSign (twistExp cls p ε v) ≠ 0 := by
    intro h; have := bitSign_mul_self (twistExp cls p ε v); rw [h, zero_mul] at this
    exact zero_ne_one this
  simpa [hu0, hb0] using hcv

/-! ### The multidegree and surjectivity -/

/-- The class counts of a class sequence. -/
def classCountN {n : ℕ} (col : Fin n → C) : C → ℕ := fun c => ∑ i, if col i = c then 1 else 0

/-- The class counts of a class sequence of length `n` sum to `n`. -/
theorem sum_classCountN {n : ℕ} (col : Fin n → C) : ∑ c, classCountN col c = n := by
  unfold classCountN
  rw [Finset.sum_comm]
  simp

variable (cls) in
/-- The tensors supported on the tuples of a class sequence, as a submodule. -/
def supportedSub {n : ℕ} (col : Fin n → C) : Submodule ℂ ((Fin n → W) → ℂ) where
  carrier := {x | Supported cls col x}
  add_mem' {x y} hx hy v hv := by
    by_cases h : x v = 0
    · exact hy v (by simpa [h] using hv)
    · exact hx v h
  zero_mem' v hv := absurd rfl hv
  smul_mem' c x hx v hv := hx v fun h => hv (by simp [h])

/-- The isotypic projection keeps a tensor supported. -/
theorem supported_isoProj {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ}
    (hx : Supported cls col x) : Supported cls col (isoProj p ε col x) := by
  rw [isoProj_apply]
  refine (supportedSub cls col).smul_mem _ ((supportedSub cls col).sum_mem fun σ hσ => ?_)
  exact (supportedSub cls col).smul_mem _ (supported_permVec hx hσ)

/-- The isotypic projection is idempotent. -/
theorem isoProj_idem {n : ℕ} (col : Fin n → C) (x : (Fin n → W) → ℂ) :
    isoProj p ε col (isoProj p ε col x) = isoProj p ε col x := by
  conv_lhs => rw [isoProj_apply]
  have : ∀ σ ∈ classPerms col, classSign ε col σ • permVec p σ (isoProj p ε col x) =
      isoProj p ε col x := by
    intro σ hσ
    rw [permVec_isoProj hσ, smul_smul, classSign_mul_self, one_smul]
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (card_classPerms_ne_zero col), one_smul]

/-- The isotypic projection of a supported tensor lies in the isotypic tensors. -/
theorem isoProj_mem {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ} (hx : Supported cls col x) :
    isoProj p ε col x ∈ IsoTensor cls p ε col :=
  ⟨supported_isoProj hx, isoProj_idem col x⟩

/-- **The embedding of a supported tensor has the multidegree of the class counts.** -/
theorem embed_mem_freeGrading {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ}
    (hx : Supported cls col x) :
    embed cls p ε n x ∈ freeGrading (tupleVars cls p ε) (classCountN col) := by
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases hxv : x v = 0
  · rw [hxv, zero_smul]; exact Submodule.zero_mem _
  have hcol := hx v hxv
  subst hcol
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  by_cases hodd : OddNodup (tupleVars cls p ε) v
  · obtain ⟨u, hu⟩ := (prodGen_eq (X := tupleVars cls p ε) v).1 hodd
    rw [tupleMono_eq_prodGen, hu, Units.smul_def]
    refine zsmul_mem ?_ _
    have h := basis_mem_basisGrading (freeBasis (tupleVars cls p ε)) (basisDeg (tupleVars cls p ε))
      (monoIdx (tupleVars cls p ε) v)
    rwa [basisDeg_monoIdx (X := tupleVars cls p ε) v hodd] at h
  · rw [tupleMono_eq_prodGen, (prodGen_eq (X := tupleVars cls p ε) v).2 hodd]
    exact Submodule.zero_mem _

/-- **The embedding reaches the whole multidegree of the class counts.** -/
theorem exists_iso_of_mem_freeGrading {n : ℕ} {col : Fin n → C} (hmono : Monotone col)
    {a : FreeSuper (tupleVars cls p ε)}
    (ha : a ∈ freeGrading (tupleVars cls p ε) (classCountN col)) :
    ∃ x ∈ IsoTensor cls p ε col, embed cls p ε n x = a := by
  suffices h : freeGrading (tupleVars cls p ε) (classCountN col) ≤
      (IsoTensor cls p ε col).map (embed cls p ε n) by
    obtain ⟨x, hx, rfl⟩ := h ha
    exact ⟨x, hx, rfl⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b, hb, rfl⟩
  simp only [Set.mem_ofPred_eq] at hb
  obtain ⟨n', v, hodd, hidx, hmono'⟩ := exists_tuple_of_index (X := tupleVars cls p ε) b
  have hdeg := basisDeg_monoIdx (X := tupleVars cls p ε) v hodd
  rw [hidx, hb] at hdeg
  have hn : n' = n := by
    have h1 : ∑ c, (fun c => ∑ i, if cls (v i) = c then 1 else 0) c = n' :=
      sum_classCountN (fun i => cls (v i))
    have h2 : ∑ c, classCountN col c = n' := by
      rw [← h1]; exact Finset.sum_congr rfl fun c _ => congrFun hdeg c
    exact h2.symm.trans (sum_classCountN col)
  subst hn
  have hcol : (fun i => cls (v i)) = col := by
    refine monotone_eq_of_count hmono' hmono fun c => ?_
    rw [count_ofFn_eq_sum, count_ofFn_eq_sum]
    exact (congrFun hdeg c).symm
  obtain ⟨u, hu⟩ := (prodGen_eq (X := tupleVars cls p ε) v).1 hodd
  set k : ℂ := bitSign (twistExp cls p ε v) * ((u : ℤ) : ℂ)
  have hk : k * k = 1 := by
    have h1 := bitSign_mul_self (twistExp cls p ε v)
    have h2 : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or u with h | h <;> simp [h]
    simp only [k]
    linear_combination (((u : ℤ) : ℂ) * ((u : ℤ) : ℂ)) * h1 + h2
  have hsupp : Supported cls col (k • Pi.single v (1 : ℂ)) :=
    (supportedSub cls col).smul_mem k (hcol ▸ supported_single v)
  refine ⟨isoProj p ε col (k • Pi.single v 1), isoProj_mem hsupp, ?_⟩
  rw [embed_isoProj hmono hsupp, map_smul, embed_single, tupleMono_eq_prodGen, hu, hidx,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul]
  rw [show k * bitSign (twistExp cls p ε v) * ((u : ℤ) : ℂ) = 1 by rw [mul_assoc]; exact hk,
    one_smul]

/-- **The embedding as a linear isomorphism** from the isotypic tensors of a monotone class sequence
onto the part of the free graded-commutative algebra of multidegree its class counts. -/
def embedIso {n : ℕ} (col : Fin n → C) (hmono : Monotone col) :
    IsoTensor cls p ε col ≃ₗ[ℂ] freeGrading (tupleVars cls p ε) (classCountN col) :=
  LinearEquiv.ofBijective ((embed cls p ε n).restrict (p := IsoTensor cls p ε col)
      (q := freeGrading (tupleVars cls p ε) (classCountN col)) fun x hx => embed_mem_freeGrading hx.1)
    ⟨by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      apply Subtype.ext
      exact eq_zero_of_embed_eq_zero hmono x.2 (congrArg Subtype.val hx),
    by
      rintro ⟨a, ha⟩
      obtain ⟨x, hx, hxa⟩ := exists_iso_of_mem_freeGrading hmono ha
      exact ⟨⟨x, hx⟩, Subtype.ext hxa⟩⟩

/-- For a monotone colouring, the embedding isomorphism sends an isotypic tensor to its embedding
    into the free superalgebra. -/
theorem embedIso_apply {n : ℕ} (col : Fin n → C) (hmono : Monotone col)
    (x : IsoTensor cls p ε col) : (embedIso col hmono x : FreeSuper (tupleVars cls p ε)) =
      embed cls p ε n x := rfl

end SymPlGH.Algebra.SuperPoly
