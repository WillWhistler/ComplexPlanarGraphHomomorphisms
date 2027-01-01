module

public import SymPlGH.Paper.Section15StepsBundlesLiftMaps
public import SymPlGH.Paper.Section15StepsBundlesLiftTauAction

/-!
# Section 15.11, Lemma 15.56 (vi): the lifted maps over the longer lists are those over `𝒩` beside `ℛ`

The embedding `J` of the lift beside the further lists is natural for a map `f` of objects whose inverse passage
`q_{XM}` of `ℛ` is natural for `f` (`longEmbed_natural`); hence the compression `i₂'^* (f ⊗ 1) i₁'` over
`𝒩' = 𝒩 ⊗ ℛ`, `i' = J (i ⊗ 1)`, is the compression over `𝒩` beside the identity of `ℛ` (`longLift_compress_map`),
and the lift of `f` over `𝒩'` is the lift over `𝒩` beside the identity of `ℛ` (`longLift_isLiftOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {R X₁ X₂ Mm : Type} [Fintype R] [DecidableEq R] [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
  [DecidableEq X₂] [Fintype Mm] [DecidableEq Mm]

/-- **Successive inverse passages through `X ⊗ M` are natural for a map of the first factor** that the first passage
is natural for. -/
theorem successiveCable_natural (A₁ : Matrix (R × X₁) (X₁ × R) ℂ) (A₂ : Matrix (R × X₂) (X₂ × R) ℂ)
    (B : Matrix (R × Mm) (Mm × R) ℂ) (f : Matrix X₂ X₁ ℂ)
    (hA : A₂ * (f ⊗ₖ (1 : Matrix R R ℂ)) = ((1 : Matrix R R ℂ) ⊗ₖ f) * A₁) :
    successiveCablePassage A₂ B * ((f ⊗ₖ (1 : Matrix Mm Mm ℂ)) ⊗ₖ (1 : Matrix R R ℂ)) =
      ((1 : Matrix R R ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Mm Mm ℂ))) * successiveCablePassage A₁ B := by
  ext ⟨r, x, m⟩ ⟨⟨x', m'⟩, r'⟩
  have hAe : ∀ r₂ : R, ∑ x₂, A₂ (r, x) (x₂, r₂) * f x₂ x' = ∑ x₀, f x x₀ * A₁ (r, x₀) (x', r₂) := by
    intro r₂
    have e := congrFun (congrFun hA (r, x)) (x', r₂)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at e
    exact e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, successiveCablePassage,
    passageBlock]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  calc ∑ x₁, ∑ i, A₂ (r, x) (x₁, i) * B (i, m) (m', r') * f x₁ x'
      = ∑ i, (∑ x₁, A₂ (r, x) (x₁, i) * f x₁ x') * B (i, m) (m', r') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, (∑ x₀, f x x₀ * A₁ (r, x₀) (x', i)) * B (i, m) (m', r') := by simp only [hAe]
    _ = _ := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Generic

section Embed

variable (F : CodeFamily Bool) {P : ℕ} (t : Fin P → Bool)
  {X₁ X₂ Hh Mm Hh' Mm' : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype Hh]
  [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm] [Fintype Hh'] [DecidableEq Hh'] [Fintype Mm'] [DecidableEq Mm']

/-- **The embedding beside the further lists is natural for a map `f` of the objects** whose inverse passage
`q_{XM}` of `ℛ` through `X ⊗ M` is natural for `f`: `(f ⊗ 1) J₁ = J₂ ((f ⊗ 1) ⊗ 1)`. -/
theorem longEmbed_natural (q₁ : Matrix (F.Tup t × (X₁ × Mm)) ((X₁ × Mm) × F.Tup t) ℂ)
    (q₂ : Matrix (F.Tup t × (X₂ × Mm)) ((X₂ × Mm) × F.Tup t) ℂ) (Γh : Matrix (Hh × F.Tup t) Hh' ℂ)
    (Γm : Matrix (Mm × F.Tup t) Mm' ℂ) (f : Matrix X₂ X₁ ℂ)
    (hq : q₂ * ((f ⊗ₖ (1 : Matrix Mm Mm ℂ)) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) =
      ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Mm Mm ℂ))) * q₁) :
    (f ⊗ₖ (1 : Matrix (Hh' × Mm') (Hh' × Mm') ℂ)) * longEmbed F t q₁ Γh Γm =
      longEmbed F t q₂ Γh Γm * ((f ⊗ₖ (1 : Matrix (Hh × Mm) (Hh × Mm) ℂ)) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) := by
  have hA : (f ⊗ₖ (1 : Matrix (Hh' × Mm') (Hh' × Mm') ℂ)) * ((1 : Matrix X₁ X₁ ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ)) =
      ((1 : Matrix X₂ X₂ ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ)) * (f ⊗ₖ (1 : Matrix ((Hh × F.Tup t) × (Mm × F.Tup t)) _ ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hC : ((f ⊗ₖ (1 : Matrix (Hh × Mm) (Hh × Mm) ℂ)) ⊗ₖ (1 : Matrix (F.Tup t × F.Tup t) (F.Tup t × F.Tup t) ℂ)) *
      ((1 : Matrix (X₁ × (Hh × Mm)) (X₁ × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ) =
      ((1 : Matrix (X₂ × (Hh × Mm)) (X₂ × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ) *
        ((f ⊗ₖ (1 : Matrix (Hh × Mm) (Hh × Mm) ℂ)) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hB : (f ⊗ₖ (1 : Matrix ((Hh × F.Tup t) × (Mm × F.Tup t)) _ ℂ)) *
      ((1 : Matrix Hh Hh ℂ) ⊗ₖ (q₁ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
        (longEmbedEquivOut X₁ Hh Mm (F.Tup t)) (longEmbedEquivIn X₁ Hh Mm (F.Tup t)) =
      ((1 : Matrix Hh Hh ℂ) ⊗ₖ (q₂ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
        (longEmbedEquivOut X₂ Hh Mm (F.Tup t)) (longEmbedEquivIn X₂ Hh Mm (F.Tup t)) *
      ((f ⊗ₖ (1 : Matrix (Hh × Mm) (Hh × Mm) ℂ)) ⊗ₖ (1 : Matrix (F.Tup t × F.Tup t) (F.Tup t × F.Tup t) ℂ)) := by
    ext ⟨x, ⟨h, r₁⟩, ⟨m, r₂⟩⟩ ⟨⟨x', h', m'⟩, ra, rb⟩
    have e := congrFun (congrFun hq (r₁, (x, m))) ((x', m'), ra)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul] at e
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, longEmbedEquivOut,
      longEmbedEquivIn, Equiv.coe_fn_mk, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    simp only [Prod.mk.injEq, ite_and]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [← e]
    by_cases hh : h = h' <;> by_cases hr : r₂ = rb <;> simp [hh, hr]
  unfold longEmbed
  set A₁ := (1 : Matrix X₁ X₁ ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ)
  set A₂ := (1 : Matrix X₂ X₂ ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ)
  set B₁ := ((1 : Matrix Hh Hh ℂ) ⊗ₖ (q₁ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
    (longEmbedEquivOut X₁ Hh Mm (F.Tup t)) (longEmbedEquivIn X₁ Hh Mm (F.Tup t))
  set B₂ := ((1 : Matrix Hh Hh ℂ) ⊗ₖ (q₂ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
    (longEmbedEquivOut X₂ Hh Mm (F.Tup t)) (longEmbedEquivIn X₂ Hh Mm (F.Tup t))
  set C₁ := (1 : Matrix (X₁ × (Hh × Mm)) (X₁ × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ
  set C₂ := (1 : Matrix (X₂ × (Hh × Mm)) (X₂ × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ
  calc (f ⊗ₖ (1 : Matrix (Hh' × Mm') (Hh' × Mm') ℂ)) * (A₁ * B₁ * C₁)
      = (f ⊗ₖ (1 : Matrix (Hh' × Mm') (Hh' × Mm') ℂ)) * A₁ * B₁ * C₁ := by simp only [Matrix.mul_assoc]
    _ = A₂ * ((f ⊗ₖ (1 : Matrix ((Hh × F.Tup t) × (Mm × F.Tup t)) _ ℂ)) * B₁) * C₁ := by
        rw [hA]; simp only [Matrix.mul_assoc]
    _ = A₂ * B₂ * (((f ⊗ₖ (1 : Matrix (Hh × Mm) (Hh × Mm) ℂ)) ⊗ₖ
          (1 : Matrix (F.Tup t × F.Tup t) (F.Tup t × F.Tup t) ℂ)) * C₁) := by
        rw [hB]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hC]; simp only [Matrix.mul_assoc]

end Embed

section LiftMap

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n P : ℕ} {s : Fin (n + 2) → Bool} {t : Fin P → Bool}
  {pc : (shoreFamily M).Tup s → ℂ} {c : ℝ} {X₁ X₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]

local notation "Gh" => CodeFamily.Tup (shoreFamily M) s × strType q [false]
local notation "Gm" => CodeFamily.Tup (shoreFamily M) s × strType q [true]
local notation "Gh'" => CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q [false]
local notation "Gm'" => CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q [true]
local notation "Rt" => CodeFamily.Tup (shoreFamily M) t

/-- **The compression of a map over the longer lists is the compression over `𝒩` beside `ℛ`**:
`(J₂ (i₂ ⊗ 1))^* (f ⊗ 1) J₁ (i₁ ⊗ 1) = (i₂^* (f ⊗ 1) i₁) ⊗ 1`, when `q_{XM}` is natural for `f`. -/
theorem longLift_compress_map
    (ΦN₁ : Matrix ((X₁ × Gm) × Rt) (Rt × (X₁ × Gm)) ℂ) (ΦN₂ : Matrix ((X₂ × Gm) × Rt) (Rt × (X₂ × Gm)) ℂ)
    (hN₂ : ΦN₂ * ΦN₂ᴴ = 1) (f : Matrix X₂ X₁ ℂ)
    (hq : ΦN₂ᴴ * ((f ⊗ₖ (1 : Matrix Gm Gm ℂ)) ⊗ₖ (1 : Matrix Rt Rt ℂ)) =
      ((1 : Matrix Rt Rt ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) * ΦN₁ᴴ)
    (i₁ : Matrix (X₁ × (Gh × Gm)) L₁ ℂ) (i₂ : Matrix (X₂ × (Gh × Gm)) L₂ ℂ) :
    (longLiftIso (besideEmbed M s t ΦN₂) i₂)ᴴ * (f ⊗ₖ (1 : Matrix (Gh' × Gm') (Gh' × Gm') ℂ)) *
        longLiftIso (besideEmbed M s t ΦN₁) i₁ =
      (i₂ᴴ * (f ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) * i₁) ⊗ₖ (1 : Matrix Rt Rt ℂ) := by
  have hJ₂ := besideEmbed_isometry (M := M) (s := s) (t := t) ΦN₂ hN₂
  have hn := longEmbed_natural (shoreFamily M) t ΦN₁ᴴ ΦN₂ᴴ
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) f hq
  change (f ⊗ₖ (1 : Matrix (Gh' × Gm') (Gh' × Gm') ℂ)) * besideEmbed M s t ΦN₁ =
    besideEmbed M s t ΦN₂ * ((f ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) ⊗ₖ (1 : Matrix Rt Rt ℂ)) at hn
  unfold longLiftIso
  calc (besideEmbed M s t ΦN₂ * (i₂ ⊗ₖ (1 : Matrix Rt Rt ℂ)))ᴴ * (f ⊗ₖ (1 : Matrix (Gh' × Gm') (Gh' × Gm') ℂ)) *
        (besideEmbed M s t ΦN₁ * (i₁ ⊗ₖ (1 : Matrix Rt Rt ℂ)))
      = (i₂ ⊗ₖ (1 : Matrix Rt Rt ℂ))ᴴ * (besideEmbed M s t ΦN₂)ᴴ *
          ((f ⊗ₖ (1 : Matrix (Gh' × Gm') (Gh' × Gm') ℂ)) * besideEmbed M s t ΦN₁) * (i₁ ⊗ₖ (1 : Matrix Rt Rt ℂ)) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (i₂ ⊗ₖ (1 : Matrix Rt Rt ℂ))ᴴ * ((besideEmbed M s t ΦN₂)ᴴ * besideEmbed M s t ΦN₂) *
          ((f ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) ⊗ₖ (1 : Matrix Rt Rt ℂ)) * (i₁ ⊗ₖ (1 : Matrix Rt Rt ℂ)) := by
        rw [hn]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hJ₂, Matrix.mul_one, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
          ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

/-- **Lemma 15.56 (vi): the lift of a map over the longer lists is its lift over `𝒩` beside the identity of `ℛ`.**
For objects whose passages through the host over `𝒩'` are natural for `f` and whose inverse passages `q_{XM}` of `ℛ`
are natural for `f`, the lift over `𝒩'` of `f` (on the ranges of `i' = J (i ⊗ 1)`) is `(i₂^* (f ⊗ 1) i₁) ⊗ 1`. -/
theorem longLift_isLiftOf
    {sX₁ : Matrix ((CodeFamily.Tup (shoreFamily M) s × strType q (padded [])) × X₁)
      (X₁ × (CodeFamily.Tup (shoreFamily M) s × strType q (padded []))) ℂ}
    {sX₂ : Matrix ((CodeFamily.Tup (shoreFamily M) s × strType q (padded [])) × X₂)
      (X₂ × (CodeFamily.Tup (shoreFamily M) s × strType q (padded []))) ℂ}
    {sX₁' : Matrix ((CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q (padded [])) × X₁)
      (X₁ × (CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q (padded []))) ℂ}
    {sX₂' : Matrix ((CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q (padded [])) × X₂)
      (X₂ × (CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q (padded []))) ℂ}
    (H₁' : HostHyps (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX₁')
    (H₂' : HostHyps (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX₂')
    (ΦN₁ : Matrix ((X₁ × Gm) × Rt) (Rt × (X₁ × Gm)) ℂ) (ΦN₂ : Matrix ((X₂ × Gm) × Rt) (Rt × (X₂ × Gm)) ℂ)
    (hN₁ : ΦN₁ * ΦN₁ᴴ = 1) (hN₂ : ΦN₂ * ΦN₂ᴴ = 1)
    (i₁ : Matrix (X₁ × (Gh × Gm)) L₁ ℂ) (hi₁ : i₁ᴴ * i₁ = 1) (hii₁ : i₁ * i₁ᴴ = hostPiFull pc c sX₁)
    (i₂ : Matrix (X₂ × (Gh × Gm)) L₂ ℂ) (hi₂ : i₂ᴴ * i₂ = 1) (hii₂ : i₂ * i₂ᴴ = hostPiFull pc c sX₂)
    (hcore₁ : besideEmbed M s t ΦN₁ * (hostPiFull pc c sX₁ ⊗ₖ (1 : Matrix Rt Rt ℂ)) * (besideEmbed M s t ΦN₁)ᴴ =
      hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX₁')
    (hcore₂ : besideEmbed M s t ΦN₂ * (hostPiFull pc c sX₂ ⊗ₖ (1 : Matrix Rt Rt ℂ)) * (besideEmbed M s t ΦN₂)ᴴ =
      hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX₂')
    (cX₁' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q (padded T)) × X₁)
      (X₁ × (CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q (padded T))) ℂ) (hcX₁ : cX₁' [] = sX₁')
    (cX₂' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q (padded T)) × X₂)
      (X₂ × (CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q (padded T))) ℂ) (hcX₂ : cX₂' [] = sX₂')
    (R₁ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q T) × (L₁ × Rt))
      ((L₁ × Rt) × (CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q T)) ℂ)
    (hR₁ : ∀ T, IsLiftPassage (longLift H₁' (besideEmbed_isometry ΦN₁ hN₁) hi₁ hii₁ hcore₁ cX₁' hcX₁) T (R₁ T))
    (R₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q T) × (L₂ × Rt))
      ((L₂ × Rt) × (CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q T)) ℂ)
    (hR₂ : ∀ T, IsLiftPassage (longLift H₂' (besideEmbed_isometry ΦN₂ hN₂) hi₂ hii₂ hcore₂ cX₂' hcX₂) T (R₂ T))
    (f : Matrix X₂ X₁ ℂ)
    (hf' : sX₂' * (f ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q (padded []))
      (CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q (padded [])) ℂ)) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q (padded []))
        (CodeFamily.Tup (shoreFamily M) (CodeFamily.appendSort t s) × strType q (padded [])) ℂ) ⊗ₖ f) * sX₁')
    (hq : ΦN₂ᴴ * ((f ⊗ₖ (1 : Matrix Gm Gm ℂ)) ⊗ₖ (1 : Matrix Rt Rt ℂ)) =
      ((1 : Matrix Rt Rt ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) * ΦN₁ᴴ) :
    IsLiftOf (⟨longLift H₁' (besideEmbed_isometry ΦN₁ hN₁) hi₁ hii₁ hcore₁ cX₁' hcX₁, R₁, hR₁⟩ :
        PlaceLift (M := M) (sort := CodeFamily.appendSort t s) (pc := (shoreFamily M).appendedConst t s pc) X₁ cX₁')
      (⟨longLift H₂' (besideEmbed_isometry ΦN₂ hN₂) hi₂ hii₂ hcore₂ cX₂' hcX₂, R₂, hR₂⟩ :
        PlaceLift (M := M) (sort := CodeFamily.appendSort t s) (pc := (shoreFamily M).appendedConst t s pc) X₂ cX₂')
      f ((i₂ᴴ * (f ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) * i₁) ⊗ₖ (1 : Matrix Rt Rt ℂ)) := by
  have h := liftAtOfIso_isLiftOf (n := P + n) H₁' H₂' (longLiftIso (besideEmbed M s t ΦN₁) i₁)
    (longLiftIso_iso (besideEmbed_isometry ΦN₁ hN₁) hi₁) (longLiftIso_range hii₁ hcore₁)
    (longLiftIso (besideEmbed M s t ΦN₂) i₂)
    (longLiftIso_iso (besideEmbed_isometry ΦN₂ hN₂) hi₂) (longLiftIso_range hii₂ hcore₂)
    cX₁' hcX₁ cX₂' hcX₂ R₁ hR₁ R₂ hR₂ hf'
  rw [longLift_compress_map ΦN₁ ΦN₂ hN₂ f hq i₁ i₂] at h
  exact h

end LiftMap

end SymPlGH.Paper.Section15Steps
