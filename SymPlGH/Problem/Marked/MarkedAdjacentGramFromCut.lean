module

public import SymPlGH.Problem.Marked.MarkedChannelMarginal
public import SymPlGH.Problem.Marked.MarkedChannelObjects
public import SymPlGH.Problem.Ordinary.OrdinaryRosterTypedFiniteType

/-!
# The two placed marginals of one adjacent Gram

A real chart is preserved by turning a neutral cut. Applying
the input COPY closure to the two directions of the Gram channel
recovers both one-site marginals. The same native joint placement
therefore certifies the normalized adjacent Gram.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix SymPlGH
open scoped Classical ComplexOrder BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)

local notation "Colour" => Fin l ⊕ Fin r
local notation "site[" q "]" => (fun _ : Fin 1 => q)
local notation "double[" q "]" => MarkedRectangularOperator.neutralChannelWord q
local notation "pair[" q "," p "]" => MarkedRectangularOperator.mixedChannelWord q p
/-- Turning a neutral rectangle gives the transposed operator
on the same real supported coordinate charts. -/
theorem neutralCodeMapBank_transpose_real
    {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
    {I J : Type} [Fintype I] [Fintype J]
    (source : Matrix (Fin a → Colour) I ℂ) (target : Matrix (Fin b → Colour) J ℂ)
    (realSource : ∀ p i, star (source p i) = source p i)
    (realTarget : ∀ p j, star (target p j) = target p j)
    {A : Matrix J I ℂ} (actual : A ∈ D.neutralCodeMapBank u v source target) :
    Aᵀ ∈ D.neutralCodeMapBank v u target source := by
  obtain ⟨G,scale,live,entry⟩ := actual
  let H : MarkedRectangularOperator D.residuePalette v u (fun _ => 0) (fun _ => 0) :=
    ⟨G.gadget.turnOperatorCut,by
      intro j
      rw [G.gadget.turnOperatorCut_entryCurrent]
      simpa only [add_zero,sub_zero] using G.exit j,by
      intro i
      rw [G.gadget.turnOperatorCut_exitCurrent]
      simpa only [add_zero,sub_zero] using G.entry i⟩
  refine ⟨H,scale,live,?_⟩
  have read : H.table.map D.presentation.field.complexEmbedding =
      (G.table.map D.presentation.field.complexEmbedding)ᵀ := by
    ext x y
    exact congrArg D.presentation.field.complexEmbedding (G.gadget.turnOperatorCut_tensor x y)
  have conjSource : source.map star = source := by
    ext p i
    exact realSource p i
  have targetAdj : targetᵀ = targetᴴ := by
    ext j p
    exact (realTarget p j).symm
  rw [read,entry,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.conjTranspose_transpose,conjSource,targetAdj,Matrix.mul_assoc]


variable {S : Type} {Code : S → Type} [∀ s, Fintype (Code s)]
  (shore : S → Bool) (chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ)
/-- Both marginals follow by closing the appropriate same-code
interval of the placed Choi operator. No exchange of sorts is used. -/
theorem neutralAdjacentGram_marginals_of_joint
    (real : ∀ s pins j, star (chart s pins j) = chart s pins j)
    (unit : ∀ s, (chart s)ᴴ * chart s = 1)
    (period : ℕ) (positive : 0 < period) (periodic : ∀ x y, D.presentation.block x y ^ period = 1)
    (s t : S) {Z : Type} [Fintype Z]
    (U : Matrix (Code s × Code t) Z ℂ)
    (joint : U * Uᴴ ∈ D.neutralCodeMapBank pair[shore s,shore t] pair[shore s,shore t]
      (adjacentCodeInclusion (chart s) (chart t)) (adjacentCodeInclusion (chart s) (chart t))) :
    (adjacentLeftFactor U * (adjacentLeftFactor U)ᴴ) ∈
      D.neutralCodeMapBank site[shore s] site[shore s] (chart s) (chart s) ∧
    (adjacentRightFactor U * (adjacentRightFactor U)ᴴ) ∈
      D.neutralCodeMapBank site[shore t] site[shore t] (chart t) (chart t) := by
  have forward := D.adjacentChoiOperator_mem_neutralCodeMapBank (chart s) (chart t) (real s) (real t) joint
  obtain ⟨mirror,edges,left,right⟩ := D.exists_markedConjugatePlacement period positive periodic
  have backward := D.neutralCodeMapBank_adjoint mirror edges left right forward
  have rightMarginal := D.channelTargetMarginal_mem_neutralCodeMapBank (chart s) (chart t) (unit s) forward
  rw [channelTargetMarginal_adjacentChoi U] at rightMarginal
  have leftTranspose := D.channelTargetMarginal_mem_neutralCodeMapBank (chart t) (chart s) (unit t) backward
  rw [channelTargetMarginal_conjTranspose_adjacentChoi U] at leftTranspose
  have leftMarginal := D.neutralCodeMapBank_transpose_real (chart s) (chart s) (real s) (real s) leftTranspose
  rw [Matrix.transpose_transpose] at leftMarginal
  exact ⟨leftMarginal,rightMarginal⟩

/-- A joint Gram from one supported cut determines its normalized
entry in the actual mixed Gram bank. The null Gram is included. -/
theorem traceNormalize_neutralAdjacentGram_mem
    (real : ∀ s pins j, star (chart s pins j) = chart s pins j)
    (unit : ∀ s, (chart s)ᴴ * chart s = 1)
    (period : ℕ) (positive : 0 < period) (periodic : ∀ x y, D.presentation.block x y ^ period = 1)
    (s t : S) {Z : Type} [Fintype Z]
    (U : Matrix (Code s × Code t) Z ℂ)
    (joint : U * Uᴴ ∈ D.neutralCodeMapBank pair[shore s,shore t] pair[shore s,shore t]
      (adjacentCodeInclusion (chart s) (chart t)) (adjacentCodeInclusion (chart s) (chart t))) :
    ordinaryTraceNormalize (U * Uᴴ) ∈ insert 0 (D.normalizedNeutralMixedAdjacentGrams shore chart s t) := by
  let G := U * Uᴴ
  by_cases zero : G.trace = 0
  · have h : ordinaryTraceNormalize G = 0 := by
      simp [ordinaryTraceNormalize,zero]
    exact h.symm ▸ Set.mem_insert _ _
  have nonneg := Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose U).trace_nonneg
  let c : ℂ := (Real.sqrt G.trace.re : ℂ)
  have cReal : star c = c := Complex.conj_ofReal _
  have square : c * c = G.trace := by
    change (Real.sqrt G.trace.re : ℂ) * (Real.sqrt G.trace.re : ℂ) = G.trace
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt nonneg.1]
    exact Complex.ext rfl nonneg.2
  let V := c⁻¹ • U
  have factored : V * Vᴴ = ordinaryTraceNormalize G := by
    simp only [V,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      star_inv₀,cReal,← mul_inv,square,ordinaryTraceNormalize,G]
  have actual := D.neutralCodeMapBank_smul joint G.trace⁻¹ (inv_ne_zero zero)
  change ordinaryTraceNormalize G ∈ _ at actual
  have V_actual : V * Vᴴ ∈ _ := factored.symm ▸ actual
  obtain ⟨left,right⟩ := D.neutralAdjacentGram_marginals_of_joint shore chart real unit period positive periodic s t V V_actual
  refine Set.mem_insert_of_mem 0 ⟨?_,Z,inferInstance,V,factored.symm,actual,left,right⟩
  unfold ordinaryTraceNormalize
  rw [Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ zero]


end SymPlGH.TwoSorted.FramedProductData
