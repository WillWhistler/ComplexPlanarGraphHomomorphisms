module

public import SymPlGH.Evaluation.Odd.Codes.WireCutPassage
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Core.SuccessiveCarrierPassage
public import SymPlGH.Core.RestrictedProbePassageUnitary

/-!
# Passages of the matching cut through a pair of letters and through a range in a letter

For a graded matching cut `C = Matrix ι ι` with its parity (`SuperCutAlgebra`) and a passage `X` of `C` through a
letter `W`, natural for the product, the unit, the grades and the super flip of `C` (`CutPassage`):

* `cutPassagePair X`: **the passage of `C` through the pair `W ⊗ W`**, first through one copy and then through the
  other (`successiveCarrierPassage`). Its blocks are `Σ_h X_(h,b) ⊗ X_(a,h)`. Every naturality of `X` for a map of
  `C` carries over to the pair (`matrixPassNatural_successiveCarrier`), and the passage of `C ⊗ C` through the pair
  is the pair of the passages of `C ⊗ C` (`successiveCable_successiveCarrier`), so the product and the super flip
  carry over too.
* `cutPassageRestrict X J`: **the passage of `C` through the range of an isometry `J : W' → W`** whose range
  projection commutes with the blocks of `X`: the blocks are `Jᴴ X_(a,b) J` (`restrictProbePassage`).

Together they give the passage of `C` through a code line placed in the pair of a strand by the isometry of its atoms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

section Generic

variable {X Y U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V]

/-- Two passages with equal blocks are equal. -/
theorem passage_ext_block {P Q : Matrix (X × U) (U × X) ℂ} (h : ∀ a b, passageBlock P a b = passageBlock Q a b) :
    P = Q := by
  ext ⟨x, a⟩ ⟨b, y⟩
  exact congrFun (congrFun (h a b) x) y

/-- A sum in the first factor of a Kronecker product. -/
theorem sum_kron {κ : Type} [Fintype κ] (F : κ → Matrix X X ℂ) (G : Matrix Y Y ℂ) :
    (∑ k, F k) ⊗ₖ G = ∑ k, F k ⊗ₖ G := by
  ext a b
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- A sum in the second factor of a Kronecker product. -/
theorem kron_sum {κ : Type} [Fintype κ] (F : Matrix X X ℂ) (G : κ → Matrix Y Y ℂ) :
    F ⊗ₖ (∑ k, G k) = ∑ k, F ⊗ₖ G k := by
  ext a b
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- **Naturality passes to the successive passage through two letters.** -/
theorem matrixPassNatural_successiveCarrier {s₁ : Matrix (X × U) (U × X) ℂ} {s₂ : Matrix (Y × U) (U × Y) ℂ}
    {t₁ : Matrix (X × V) (V × X) ℂ} {t₂ : Matrix (Y × V) (V × Y) ℂ} {M : Matrix V U ℂ}
    (h₁ : MatrixPassNatural s₁ t₁ M) (h₂ : MatrixPassNatural s₂ t₂ M) :
    MatrixPassNatural (successiveCarrierPassage s₁ s₂) (successiveCarrierPassage t₁ t₂) M := by
  rw [matrixPassNatural_iff_block] at h₁ h₂ ⊢
  intro v u
  simp only [passageBlock_successiveCarrierPassage, Finset.smul_sum]
  calc ∑ w, ∑ h, M w u • (passageBlock t₁ h w ⊗ₖ passageBlock t₂ v h)
      = ∑ h, (∑ w, M w u • passageBlock t₁ h w) ⊗ₖ passageBlock t₂ v h := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [sum_kron]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Matrix.smul_kronecker]
    _ = ∑ h, (∑ w, M h w • passageBlock s₁ w u) ⊗ₖ passageBlock t₂ v h := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [h₁ h u]
    _ = ∑ w, passageBlock s₁ w u ⊗ₖ (∑ h, M h w • passageBlock t₂ v h) := by
        simp only [sum_kron, kron_sum, Matrix.smul_kronecker, Matrix.kronecker_smul]
        rw [Finset.sum_comm]
    _ = ∑ w, passageBlock s₁ w u ⊗ₖ (∑ h, M v h • passageBlock s₂ h w) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [h₂ v w]
    _ = ∑ w, ∑ h, M v w • (passageBlock s₁ h u ⊗ₖ passageBlock s₂ w h) := by
        simp only [kron_sum, Matrix.kronecker_smul]
        rw [Finset.sum_comm]

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **The passage of two objects through a pair of letters is the pair of their passages** (interchange of the
two successive passages). -/
theorem successiveCable_successiveCarrier (a : Matrix (X × U) (U × X) ℂ) (b : Matrix (Y × U) (U × Y) ℂ)
    (c : Matrix (X × S) (S × X) ℂ) (e : Matrix (Y × S) (S × Y) ℂ) :
    successiveCablePassage (successiveCarrierPassage a b) (successiveCarrierPassage c e) =
      successiveCarrierPassage (successiveCablePassage a c) (successiveCablePassage b e) := by
  refine passage_ext_block fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ => ?_
  rw [passageBlock_successiveCablePassage, passageBlock_successiveCarrierPassage,
    passageBlock_successiveCarrierPassage, passageBlock_successiveCarrierPassage, Matrix.sum_mul]
  simp only [Matrix.mul_sum, ← Matrix.mul_kronecker_mul, Fintype.sum_prod_type,
    passageBlock_successiveCablePassage]

/-- The blocks of the unit passage. -/
theorem passageBlock_unitSwap (W : Type) [Fintype W] [DecidableEq W] (a b : Unit) :
    passageBlock (unitSwap W) a b = 1 := by
  ext x y
  simp [passageBlock, unitCarrierPassage, Matrix.one_apply]

/-- The unit passage through a pair of letters is the pair of the unit passages. -/
theorem unitSwap_pair (W : Type) [Fintype W] [DecidableEq W] :
    unitSwap (W × W) = successiveCarrierPassage (unitSwap W) (unitSwap W) := by
  refine passage_ext_block fun a b => ?_
  rw [passageBlock_successiveCarrierPassage, passageBlock_unitSwap]
  simp [passageBlock_unitSwap]

end Generic

variable {A : SuperCutAlgebra} {W : Type} [Fintype W] [DecidableEq W]

/-- **The passage of the matching cut through a pair of letters**: through one copy of `W`, then the other. -/
def cutPassagePair (X : CutPassage A W) : CutPassage A (W × W) where
  ρ := successiveCarrierPassage X.ρ X.ρ
  iso := (successiveCarrierPassage_unitary X.ρ X.ρ X.iso X.coiso X.iso X.coiso).1
  coiso := (successiveCarrierPassage_unitary X.ρ X.ρ X.iso X.coiso X.iso X.coiso).2
  mul := by
    rw [successiveCable_successiveCarrier]
    exact matrixPassNatural_successiveCarrier X.mul X.mul
  unit := by
    rw [unitSwap_pair]
    exact matrixPassNatural_successiveCarrier X.unit X.unit
  grade g := matrixPassNatural_successiveCarrier (X.grade g) (X.grade g)
  symm := by
    rw [successiveCable_successiveCarrier]
    exact matrixPassNatural_successiveCarrier X.symm X.symm

theorem cutPassagePair_ρ (X : CutPassage A W) : (cutPassagePair X).ρ = successiveCarrierPassage X.ρ X.ρ := rfl

section Restrict

variable {W' : Type} [Fintype W'] [DecidableEq W'] (J : Matrix W W' ℂ) (hJ : Jᴴ * J = 1)

include hJ in
/-- Restricted blocks multiply as the restriction of the product, when the first commutes with the range. -/
theorem restrict_mul_of_commute {P Q : Matrix W W ℂ} (hP : Commute P (J * Jᴴ)) :
    (Jᴴ * P * J) * (Jᴴ * Q * J) = Jᴴ * (P * Q) * J := by
  calc (Jᴴ * P * J) * (Jᴴ * Q * J) = Jᴴ * (P * (J * Jᴴ)) * Q * J := by simp only [Matrix.mul_assoc]
    _ = Jᴴ * ((J * Jᴴ) * P) * Q * J := by rw [hP.eq]
    _ = (Jᴴ * J) * Jᴴ * P * Q * J := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJ, Matrix.one_mul]; simp only [Matrix.mul_assoc]

include hJ in
theorem keeps_of_commute' {P : Matrix W W ℂ} (hP : Commute P (J * Jᴴ)) (v : W' → ℂ) :
    ∃ w : W' → ℂ, P *ᵥ (J *ᵥ v) = J *ᵥ w := by
  refine ⟨(Jᴴ * P * J) *ᵥ v, ?_⟩
  have e : J = J * Jᴴ * J := by rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
  calc P *ᵥ (J *ᵥ v) = (P * (J * Jᴴ) * J) *ᵥ v := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc P, ← e]
    _ = J *ᵥ ((Jᴴ * P * J) *ᵥ v) := by
        rw [hP.eq, Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc]

/-- A sum of scaled restricted blocks is the restriction of the sum. -/
theorem sum_smul_restrict {κ : Type} [Fintype κ] (F : κ → Matrix W W ℂ) (c : κ → ℂ) :
    ∑ w, c w • (Jᴴ * F w * J) = Jᴴ * (∑ w, c w • F w) * J := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- **Naturality for a map passes to the restriction**, linearly in the blocks. -/
theorem matrixPassNatural_restrict {s : Matrix (W × U) (U × W) ℂ} {t : Matrix (W × V) (V × W) ℂ}
    {M : Matrix V U ℂ} (h : MatrixPassNatural s t M) :
    MatrixPassNatural (restrictProbePassage J s) (restrictProbePassage J t) M := by
  rw [matrixPassNatural_iff_block] at h ⊢
  intro v u
  simp only [restrictProbePassage_block, sum_smul_restrict]
  rw [h v u]

variable (X : CutPassage A W) (hkeep : ∀ a b, Commute (passageBlock X.ρ a b) (J * Jᴴ))

include hJ hkeep in
/-- The restriction of the passage of `C ⊗ C` is the passage of `C ⊗ C` of the restriction. -/
theorem successiveCable_restrict :
    successiveCablePassage (restrictProbePassage J X.ρ) (restrictProbePassage J X.ρ) =
      restrictProbePassage J (successiveCablePassage X.ρ X.ρ) := by
  refine passage_ext_block fun p q => ?_
  rw [passageBlock_successiveCablePassage, restrictProbePassage_block, restrictProbePassage_block,
    restrictProbePassage_block, passageBlock_successiveCablePassage, restrict_mul_of_commute J hJ (hkeep _ _)]

include hJ hkeep in
/-- **The passage of the matching cut through the range of an isometry in a letter**, when the range projection
commutes with the blocks of the passage. -/
def cutPassageRestrict : CutPassage A W' where
  ρ := restrictProbePassage J X.ρ
  iso := (restrictProbePassage_unitary J hJ X.ρ X.iso fun a b v => keeps_of_commute' J hJ (hkeep a b) v).1
  coiso := (restrictProbePassage_unitary J hJ X.ρ X.iso fun a b v => keeps_of_commute' J hJ (hkeep a b) v).2
  mul := by
    rw [successiveCable_restrict J hJ X hkeep]
    exact matrixPassNatural_restrict J X.mul
  unit := by
    have h := matrixPassNatural_restrict J (s := unitSwap W) X.unit
    have e : restrictProbePassage J (unitSwap W) = unitSwap W' := by
      refine passage_ext_block fun a b => ?_
      rw [restrictProbePassage_block, passageBlock_unitSwap, passageBlock_unitSwap, Matrix.mul_one, hJ]
    rwa [e] at h
  grade g := matrixPassNatural_restrict J (X.grade g)
  symm := by
    rw [successiveCable_restrict J hJ X hkeep]
    have h := matrixPassNatural_restrict J (s := successiveCablePassage X.ρ X.ρ)
      (t := successiveCablePassage X.ρ X.ρ) X.symm
    exact h

theorem cutPassageRestrict_ρ : (cutPassageRestrict J hJ X hkeep).ρ = restrictProbePassage J X.ρ := rfl

end Restrict

end SymPlGH.Paper.Section15
