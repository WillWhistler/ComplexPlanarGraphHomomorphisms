module

public import SymPlGH.Problem.Marked.MarkedMixedChannelChoi
public import SymPlGH.Problem.Marked.MarkedInputCopy
public import SymPlGH.Problem.Marked.MarkedNeutralTensorCut

/-!
# Ordinary marginals from the placed channel

Closing the two neutral input ports with the physical COPY sums
the diagonal of the supported input chart. An isometric chart
makes that sum the identity on its code. The output remains in
the original one-site chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH
open scoped Classical BigOperators

variable {C I J : Type} [Fintype C] [Fintype I] [Fintype J]
/-- Read the channel on the identity and restore its output indices. -/
def channelTargetMarginal (A : Matrix (J × J) (I × I) ℂ) : Matrix J J ℂ :=
  Matrix.of fun j j' => ∑ i, A (j,j') (i,i)


omit [Fintype C] [Fintype J] in
/-- The target marginal of the adjacent Choi operator of `U * Uᴴ` is `R * Rᴴ`, where `R` is the
    adjacent right factor of `U`. -/
theorem channelTargetMarginal_adjacentChoi {Z : Type} [Fintype Z] (U : Matrix (I × J) Z ℂ) :
    channelTargetMarginal (adjacentChoiOperator (U * Uᴴ)) =
      adjacentRightFactor U * (adjacentRightFactor U)ᴴ := by
  ext j k
  simp only [channelTargetMarginal,adjacentChoiOperator,adjacentRightFactor,
    Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]

omit [Fintype C] [Fintype I] in
/-- The target marginal of the adjoint of the adjacent Choi operator of `U * Uᴴ` is the transpose
    of `L * Lᴴ`, where `L` is the adjacent left factor of `U`. -/
theorem channelTargetMarginal_conjTranspose_adjacentChoi {Z : Type} [Fintype Z] (U : Matrix (I × J) Z ℂ) :
    channelTargetMarginal (adjacentChoiOperator (U * Uᴴ))ᴴ =
      (adjacentLeftFactor U * (adjacentLeftFactor U)ᴴ)ᵀ := by
  ext i k
  simp only [channelTargetMarginal,adjacentChoiOperator,adjacentLeftFactor,
    Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply,
    Fintype.sum_prod_type,star_sum,star_mul,star_star]
omit [Fintype C] [Fintype I] [Fintype J] in
theorem bentCup_at_two {X : Type}
    (chart : Matrix (Fin 1 → C) X ℂ) (a b : C) (x y : X) :
    bentCupInclusion chart ![a,b] (x,y) =
      chart (fun _ => a) x * star (chart (fun _ => b) y) := by
  have pins : ![a,b] = Fin.append (fun _ : Fin 1 => a) ((fun _ : Fin 1 => b) ∘ Fin.rev) := by
    funext k
    fin_cases k <;> rfl
  rw [pins,bentCupInclusion_apply]

omit [Fintype I] [Fintype J] in
theorem bentCup_sum_input {X : Type} (chart : Matrix (Fin 1 → C) X ℂ)
    (unit : chartᴴ * chart = 1) (x y : X) :
    (∑ c : C, star (bentCupInclusion chart (fun _ => c) (x,y))) = (1 : Matrix X X ℂ) x y := by
  rw [← unit,Matrix.mul_apply]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) C).symm
  intro c
  change star (bentCupInclusion chart (fun _ => c) (x,y)) =
    star (chart (fun _ => c) x) * chart (fun _ => c) y
  have pins : (fun _ : Fin 2 => c) = ![c,c] := by
    funext i
    fin_cases i <;> rfl
  rw [pins,bentCup_at_two,star_mul,star_star,mul_comm]

theorem bendSandwich_closeInputs
    (source : Matrix (Fin 1 → C) I ℂ) (target : Matrix (Fin 1 → C) J ℂ)
    (unit : sourceᴴ * source = 1) (A : Matrix (J × J) (I × I) ℂ) (a b : C) :
    (∑ c : C, (bentCupInclusion target * A * (bentCupInclusion source)ᴴ) ![a,b] (fun _ => c)) =
      (target * channelTargetMarginal A * targetᴴ) (fun _ => a) (fun _ => b) := by
  let B := bentCupInclusion target * A
  change (∑ c : C, (B * (bentCupInclusion source)ᴴ) ![a,b] (fun _ => c)) = _
  have closed :
      (∑ c : C, (B * (bentCupInclusion source)ᴴ) ![a,b] (fun _ => c)) =
        ∑ i : I, B ![a,b] (i,i) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    have trace (p : I × I) :
        (∑ c : C, B ![a,b] p * star (bentCupInclusion source (fun _ => c) p)) =
          B ![a,b] p * (1 : Matrix I I ℂ) p.1 p.2 := by
      rw [← Finset.mul_sum,bentCup_sum_input source unit p.1 p.2]
    simp_rw [trace,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp [Matrix.one_apply,mul_ite]
  rw [closed]
  calc
    _ = ∑ p : J × J, bentCupInclusion target ![a,b] p * ∑ i : I, A p (i,i) := by
      simp only [B,Matrix.mul_apply,Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type,channelTargetMarginal,Matrix.mul_apply,Matrix.of_apply,
        Finset.sum_mul,Matrix.conjTranspose_apply,bentCup_at_two]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring


namespace FramedProductData

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {s t : Bool}

local notation "site[" q "]" => (fun _ : Fin 1 => q)
local notation "double[" q "]" => MarkedRectangularOperator.neutralChannelWord q

/-- A neutral channel can be evaluated on the identity using the
actual input COPY closure. This gives a placed one-site read on
the same output support, with the same placement scale. -/
theorem channelTargetMarginal_mem_neutralCodeMapBank
    (source : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)
    (target : Matrix (Fin 1 → Fin l ⊕ Fin r) J ℂ) (unit : sourceᴴ * source = 1)
    {A : Matrix (J × J) (I × I) ℂ}
    (actual : A ∈ D.neutralCodeMapBank double[s] double[t]
      (bentCupInclusion source) (bentCupInclusion target)) :
    channelTargetMarginal A ∈ D.neutralCodeMapBank site[t] site[t] target target := by
  obtain ⟨G,scale,live,entry⟩ := actual
  have isSite (q : Bool) (i : Fin 2) : double[q] i = q := by
    fin_cases i <;> rfl
  have neutralInput : D.residuePalette.CurrentNeutral s
      (∑ _ : Fin 2, (0 : D.residuePalette.PortCurrent)) := by
    cases s <;> simp [ResiduePalette.CurrentNeutral]
  let cut := G.copyInputs s (isSite s) neutralInput
  have neutralOutput : cut.HasNeutralPorts := by
    intro i
    change D.residuePalette.CurrentNeutral (double[t] i) ((G.copyInputs s (isSite s) neutralInput).portCurrent i)
    rw [G.copyInputs_current]
    simpa only [sub_zero] using G.exit i
  refine ⟨cut.openNeutralTensor neutralOutput,scale,live,?_⟩
  ext x y
  have reverse : y ∘ Fin.rev = y := by
    funext i
    exact congrArg y (Subsingleton.elim _ _)
  have pair : Fin.append x y = ![x 0,y 0] := by
    funext i
    fin_cases i <;> rfl
  have left : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim i 0)
  have right : y = fun _ => y 0 := funext fun i => congrArg y (Subsingleton.elim i 0)
  have read := cut.table_openNeutralTensor neutralOutput x y
  rw [reverse,pair] at read
  change D.presentation.field.complexEmbedding ((cut.openNeutralTensor neutralOutput).table x y) =
    (scale • (target * channelTargetMarginal A * targetᴴ)) x y
  rw [read]
  change D.presentation.field.complexEmbedding ((G.copyInputs s (isSite s) neutralInput).tensor ![x 0,y 0]) = _
  rw [G.copyInputs_tensor,map_sum]
  have entryAt (c : Fin l ⊕ Fin r) :
      D.presentation.field.complexEmbedding (G.table ![x 0,y 0] (fun _ => c)) =
        scale * (bentCupInclusion target * A * (bentCupInclusion source)ᴴ) ![x 0,y 0] (fun _ => c) :=
    congrFun (congrFun entry ![x 0,y 0]) (fun _ => c)
  simp_rw [entryAt]
  rw [← Finset.mul_sum,bendSandwich_closeInputs source target unit]
  exact congrArg (fun h => scale * h)
    (congrArg₂ (target * channelTargetMarginal A * targetᴴ) left.symm right.symm)

end FramedProductData
end SymPlGH.TwoSorted
