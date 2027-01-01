module

public import SymPlGH.Paper.Section15StepsPieces
public import SymPlGH.Paper.Section15EndCutFlat
public import SymPlGH.Evaluation.Odd.Record.FineCutGrades

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.64 (Step 4): the frame law with `g_L = 1/(|Γ| b)` and the end cut `D = b |Γ| m (P_B ⊗ Λ) m^*`

At a component of the fine opening, with the numbering of the centre adjoined (the cut refined by the
numbered centre): `b` is the residual dimension, the block dimension of the vacuum of the fine cut
(`residualDimension` at the cells), and `|Γ| = s_R s_L` is the number of grades.

* `loops_frameLaw`: **the frame law of Lemma 15.64 with the one number `g_L = 1/(|Γ| b)`**: for every summand
  `i`, every grade with a nonzero loop at `i` and every orthonormal basis `(x_k)` of `L_{iγ}`,
  `Σ x_k x_k^† = g_L p_i = Σ x_k^† x_k`.
* `pairsOfLoops_gram`: **Lemma 15.65 ((5a) pairs of loops), the Gram**: the product of pairs of loops has the Gram
  `g_L² |Γ_i ∩ Γ_j|` on the part over the summands `i` and `j` (`pairCount_eq_inter`).
* `loops_endCut_projection`: `Λ` is a diagram, a self-adjoint idempotent; the end cut `D` is a self-adjoint
  idempotent with `D Λ = Λ = Λ D`, fixing `B` and every product `m (P_B ⊗ Λ)` of `B` and `L`.
* `loops_endCut`: **the end cut is `D = b |Γ| m (P_B ⊗ Λ) m^*`**, read flat in the coordinates of the
  matching-cut algebra, with `P_B` the projection onto the grade-zero algebra and `Λ` the loop projection.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Paper.Section15 SymPlGH.Assembly.Final


open SymPlGH.Evaluation.Odd.Selection in
open Classical in
/-- **The count of the pairs of loops is `|Γ_a ∩ Γ_b|`**: the grades `g` with a nonzero loop of grade `g` at `a`
and of grade `-g` at `b` are the grades with a nonzero loop at both summands. -/
theorem pairCount_eq_inter {A : MatchingCutAlgebra} (Z : CentralBlocks A) (L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ))
    (a b : Fin Z.r) :
    LoopSystem.pairCount Z L a b = (Finset.univ.filter fun g : A.G =>
      LoopSystem.loopSpace Z L a g ≠ ⊥ ∧ LoopSystem.loopSpace Z L b g ≠ ⊥).card := by
  unfold LoopSystem.pairCount
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, LoopSystem.loopSpace_neg_ne_bot]

theorem pairCount_scalar (N : ℕ) (w : ℝ) : ((N : ℂ) / ((w : ℂ) ^ 2)) = (((w⁻¹ : ℝ) : ℂ)) ^ 2 * (N : ℂ) := by
  push_cast
  ring

section Loops

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

set_option quotPrecheck false

set_option hygiene false in
local notation "AC" => (FineCut.centreCornerAt c).centreRefinedCut
  ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c)

set_option hygiene false in
local notation "ZC" => centreCutBlocks (FineCut.centreCutCopiesAt c)

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains.BimCat in
open scoped Kronecker in
/-- The square of the scale of the vacuum of the refined cut is the number of grades `|Γ| = s_R s_L`. -/
theorem refined_k_sq : (AC).W.k ^ 2 = (Fintype.card (c.strands.KR.ι × c.strands.KL.ι) : ℝ) := by
  have h := FineCut.vacuum_k_sq_card c
  have h' : (((AC).W.k ^ 2 : ℝ) : ℂ) = ((Fintype.card (c.strands.KR.ι × c.strands.KL.ι) : ℝ) : ℂ) := by
    push_cast
    exact h
  exact_mod_cast h'

/-- **The frame law of Lemma 15.64 with `g_L = 1/(|Γ| b)`**: `b` the residual dimension (the block dimension of
the vacuum of the fine cut) and `|Γ|` the number of grades; the frame sums over every orthonormal basis of a
nonzero space of loops `L_{iγ}` are `g_L p_i`, with `g_L > 0`. -/
theorem loops_frameLaw :
    0 < c.vacuum.V.dB * (Fintype.card (c.strands.KR.ι × c.strands.KL.ι) : ℝ) ∧
    FrameLoops (ZC) (AC).loopAlg (c.vacuum.V.dB * (Fintype.card (c.strands.KR.ι × c.strands.KL.ι) : ℝ)) := by
  have h := loops_summands c
  have e : (AC).W.V.dB * (AC).W.k ^ 2 = c.vacuum.V.dB * (Fintype.card (c.strands.KR.ι × c.strands.KL.ι) : ℝ) := by
    rw [refined_k_sq c]
    rfl
  exact ⟨e ▸ h.2.2.2.2.2.2.2.2.2.2.2.1, e ▸ h.2.2.2.2.2.2.2.2.2.2.2.2⟩

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Paper.Section15 in
open scoped Kronecker in
/-- **The end cut `D = b |Γ| m (P_B ⊗ Λ) m^*`** (Lemma 15.64), read flat: the end cut through the passage at
the scale `k² b`, with `k² = |Γ|`, is `b |Γ|` times `m (P_B ⊗ Λ) m^*`. -/
theorem loops_endCut :
    mat (BalObj.hom (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) =
      ((c.vacuum.V.dB : ℂ) * (Fintype.card (c.strands.KR.ι × c.strands.KL.ι) : ℂ)) •
        (hostFlatMul c.strands.host * (hostFlatProj c.strands.host 0 ⊗ₖ c.vacuum.hostLoopProj.flat) *
          (hostFlatMul c.strands.host)ᴴ) := by
  refine (fineCut_endCutPassW_flat c).trans ?_
  congr 1
  rw [FineCut.vacuum_k_sq_card c]

set_option maxHeartbeats 4000000 in
open SymPlGH.Evaluation.Odd.Selection in
/-- **Lemma 15.65 ((5a) pairs of loops), the Gram**: on the object `J` of the pairs of loops of opposite grades,
the product of pairs has the Gram `g_L² |Γ_i ∩ Γ_j|` on the part over the summands `i` and `j`: for every
trace-orthonormal basis `e` of the range of all the pairs and every `z` in the range over `(i, j)`,
`Σ_{k,l} ⟨e_k e_l, z⟩ e_k e_l = g_L² |Γ_i ∩ Γ_j| z`, with `g_L = 1/(|Γ| b)`; the count `|Γ_i ∩ Γ_j|` of the grades
with a nonzero loop at both summands is `LoopSystem.pairCount` (`pairCount_eq_inter`). -/
theorem pairsOfLoops_gram (n : ℕ) (e : Fin n → Matrix ((AC).cutAlg.ι × (AC).cutAlg.ι) ((AC).cutAlg.ι × (AC).cutAlg.ι) ℂ)
    (he : ∀ k l, ((e k)ᴴ * e l).trace = if k = l then 1 else 0)
    (hspan : Submodule.span ℂ (Set.range e) = pairRangeAll (ZC) (AC).loopAlg) (i j : Fin (ZC).r)
    (z : Matrix ((AC).cutAlg.ι × (AC).cutAlg.ι) ((AC).cutAlg.ι × (AC).cutAlg.ι) ℂ)
    (hz : z ∈ pairRange (ZC) (AC).loopAlg i j) :
    ∑ k, ∑ l, (((e k * e l)ᴴ * z).trace) • (e k * e l) =
      ((((c.vacuum.V.dB * (Fintype.card (c.strands.KR.ι × c.strands.KL.ι) : ℝ))⁻¹ : ℝ) : ℂ) ^ 2 *
        (LoopSystem.pairCount (ZC) (AC).loopAlg i j : ℂ)) • z := by
  obtain ⟨hw, hF⟩ := loops_frameLaw c
  rw [pairRange_gram hw hF n e he hspan i j z hz, pairCount_scalar]

open CategoryTheory MonoidalCategory in
/-- **Lemma 15.64: `Λ` and the end cut `D`**: the loop projection `Λ` (the range `L` of the loops) is the
diagram `y ↦ w₁ · ρ(c(w₂ ⊗ y))`, `w = m^* η` (`loopProjH_eq`), a self-adjoint idempotent fixing the unit, with its
range closed under the product; the end cut `D` (at the scale `k² b`) is a self-adjoint idempotent with
`D Λ = Λ = Λ D`, fixing the grade-zero algebra `B` (the vacuum), and fixing every product of `B` and `L`:
`D (m (P_B ⊗ Λ)) = m (P_B ⊗ Λ)`; read flat it is `b |Γ| m (P_B ⊗ Λ) m^*` (`loops_endCut`), so its range is the
range of `m (P_B ⊗ Λ)`, the product of `B` and `L`. -/
theorem loops_endCut_projection :
    type_of% c.vacuum.whole.loopProjH_eq ∧
    c.vacuum.whole.loopProjH ≫ c.vacuum.whole.loopProjH = c.vacuum.whole.loopProjH ∧
    type_of% c.vacuum.whole.adjoint_loopProjH ∧
    type_of% c.vacuum.hostLoopProj.unit ∧ type_of% c.vacuum.hostLoopProj.mul ∧
    c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)) ≫
        c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)) =
      c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)) ∧
    type_of% c.vacuum.endCutPass_adjoint ∧
    c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)) ≫ c.vacuum.whole.loopProjH = c.vacuum.whole.loopProjH ∧
    c.vacuum.whole.loopProjH ≫ c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)) = c.vacuum.whole.loopProjH ∧
    c.vacuum.V.e ≫ c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)) = c.vacuum.V.e ∧
    ((c.vacuum.V.e ⊗ₘ c.vacuum.whole.loopProjH) ≫ c.strands.hostMul) ≫
        c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)) =
      (c.vacuum.V.e ⊗ₘ c.vacuum.whole.loopProjH) ≫ c.strands.hostMul := by
  have hZ : c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)) = c.vacuum.whole.zMatchH :=
    c.vacuum.endCutPass_eq_zMatchH
  refine ⟨c.vacuum.whole.loopProjH_eq, c.vacuum.whole.loopProjH_idem, c.vacuum.whole.adjoint_loopProjH,
    c.vacuum.hostLoopProj.unit, c.vacuum.hostLoopProj.mul, c.vacuum.endCutPass_idem, c.vacuum.endCutPass_adjoint,
    ?_, ?_, c.vacuum.vac_endCutPass, ?_⟩
  · rw [hZ]; exact c.vacuum.whole.zMatchH_loopProjH
  · rw [hZ]; exact c.vacuum.whole.loopProjH_zMatchH
  · have hvac : c.vacuum.V.e ≫ c.vacuum.whole.zMatchH = c.vacuum.V.e := hZ ▸ c.vacuum.vac_endCutPass
    have h := c.vacuum.zMatchH_mul_right c.vacuum.whole.loopProjH_zMatchH
    rw [hZ, MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, ← Category.assoc _ c.strands.hostMul, h,
      ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hvac, Category.assoc]

end Loops

end SymPlGH.Paper.Section15Steps
