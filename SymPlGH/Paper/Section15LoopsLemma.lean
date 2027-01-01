module

public import SymPlGH.Paper.Section15StepsPairsOfLoops
public import SymPlGH.Paper.Section15StepsLoopProduct

/-!
# Lemma 15.64 (Step 4): loops; the grades permute the summands

At a component of the fine opening, with the numbering of the grade labels and of the centre adjoined (the cut
refined by the numbered centre), for every fine cut:

* `centreCutAt_copy_ne`, `centreCutAt_centre`, `centreCutAt_norm`: the copies of the centre are nonzero, the centre
  projection is `Z = Σ_i d_B⁻¹ p_i^* p_i` and `p_i η_B^* = d_B` for the block units `p_i = k⁻¹ c_i`;
* `loops_gradesWithLoop_eq_stabilizer`: **the grades with a nonzero loop at a summand are the grades fixing it**;
* `loop_eq_sum_diag`, `loop_offDiag_zero`: **every loop has one summand at its two ends**: `x = Σ_i 𝔭_i x 𝔭_i`
  and `𝔭_i x 𝔭_j = 0` for `i ≠ j`;
* `endCut_range`: **the end cut is the orthogonal projection onto the product of `B` and `L`**, read flat: its
  range is the range of `m (P_B ⊗ Λ)`;
* `lemma_15_64`: **Lemma 15.64**, all its clauses together.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Paper.Section15 SymPlGH.Assembly.Final

section Loops

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric

open scoped Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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

/-- The copies of the centre at the refined cut are nonzero: the corner acts faithfully on them. -/
theorem centreCutAt_copy_ne (j : Fin (AC).nc) :
    hostStateVec (AC).Ks.host ((AC).copy j) ≠ 0 :=
  hostStateVec_ne_of_faithful (AC).hk fun t ht =>
    (FineCut.centreCornerAt c).summand_faithful (FineCut.readersRealizable _) (FineCut.summandBalanced c) j t ht

/-- **The centre projection at the refined cut**: `Z = Σ_i d_B⁻¹ p_i^* p_i` for the block units `p_i = k⁻¹ c_i`. -/
theorem centreCutAt_centre : CopyUnitsCentre (AC).W (AC).copy :=
  copyUnits_centre (AC).hostLaws (AC).hostStd (FineCut.centreCutCopiesAt c).hnat
    (FineCut.centreCutCopiesAt c).hvac (FineCut.centreCutCopiesAt c).hloop
    (FineCut.centreCutCopiesAt c).hvv (FineCut.centreCutCopiesAt c).hv1 (AC).hk
    (centreCut_closedScalar (FineCut.centreCornerAt c)
      ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c))
    ((FineCut.centreCornerAt c).summand_traceCount (FineCut.readersRealizable _) (FineCut.summandBalanced c))
    (centreCutAt_copy_ne c)

/-- **The norm of the block units at the refined cut**: `p_i η_B^* = d_B` for `p_i = k⁻¹ c_i`. -/
theorem centreCutAt_norm : CopyUnitsNorm (AC).W (AC).copy :=
  copyUnits_norm (AC).hostLaws (AC).hostStd (FineCut.centreCutCopiesAt c).hnat
    (FineCut.centreCutCopiesAt c).hvac (FineCut.centreCutCopiesAt c).hloop
    (FineCut.centreCutCopiesAt c).hvv (FineCut.centreCutCopiesAt c).hv1 (AC).hk
    (centreCut_closedScalar (FineCut.centreCornerAt c)
      ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c))
    ((FineCut.centreCornerAt c).summand_traceCount (FineCut.readersRealizable _) (FineCut.summandBalanced c))
    (centreCutAt_copy_ne c)

/-- **The grades with a nonzero loop at a summand are the grades fixing it** (Lemma 15.64), at the refined cut of
every fine cut. -/
theorem loops_gradesWithLoop_eq_stabilizer (a : Fin (ZC).r) :
    gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt c)) a = summandStabilizer (ZC) a :=
  summandBlocks_gradesWithLoop_eq_stabilizer (AC).hostLaws (AC).hostStd
    (FineCut.centreCutCopiesAt c).hnat (FineCut.centreCutCopiesAt c).hvac
    (FineCut.centreCutCopiesAt c).hloop (FineCut.centreCutCopiesAt c).hvv
    (FineCut.centreCutCopiesAt c).hv1 (centreCut_closedScalar _ _ _)
    (FineCut.centreCutCopiesAt c).hlines (FineCut.centreCutCopiesAt c).hpass
    (centreCutAt_norm c) (centreCutAt_centre c)
    (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
    (centreCut_fullLoops (FineCut.centreCutCopiesAt c)) a

set_option maxHeartbeats 4000000 in
/-- **Every loop has one summand at its two ends** (Lemma 15.64): a loop is the sum of its diagonal parts,
`x = Σ_i 𝔭_i x 𝔭_i`, each a loop. -/
theorem loop_eq_sum_diag (x : Matrix (AC).cutAlg.ι (AC).cutAlg.ι ℂ) (hx : x ∈ (AC).loopAlg) :
    x = ∑ a, (ZC).p a * x * (ZC).p a ∧ ∀ a, (ZC).p a * x * (ZC).p a ∈ (AC).loopAlg := by
  refine ⟨?_, fun a => ?_⟩
  · calc x = (∑ a, (ZC).p a) * x := by rw [(ZC).sum, Matrix.one_mul]
      _ = ∑ a, (ZC).p a * x * (ZC).p a := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_assoc, ← loops_one_summand c x hx a, ← Matrix.mul_assoc, (ZC).idem]
  · exact mul_mem (mul_mem (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c) a) hx)
      (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c) a)

set_option maxHeartbeats 4000000 in
/-- **A loop has no part between two different summands** (Lemma 15.64): `𝔭_i x 𝔭_j = 0` for `i ≠ j`. -/
theorem loop_offDiag_zero (x : Matrix (AC).cutAlg.ι (AC).cutAlg.ι ℂ) (hx : x ∈ (AC).loopAlg)
    {a b : Fin (ZC).r} (hab : a ≠ b) : (ZC).p a * x * (ZC).p b = 0 := by
  rw [loops_one_summand c x hx a, Matrix.mul_assoc, (ZC).orth hab, Matrix.mul_zero]

/-- The range of `A Aᴴ` is the range of `A`. -/
theorem range_mul_conjTranspose_self {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    LinearMap.range (A * Aᴴ).mulVecLin = LinearMap.range A.mulVecLin := by
  have hle : LinearMap.range (A * Aᴴ).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h := Matrix.rank_self_mul_conjTranspose A
  rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
  exact h

/-- The range of `κ A Aᴴ` is the range of `A`, for `κ ≠ 0`. -/
theorem range_smul_mul_conjTranspose_self {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {κ : ℂ} (hκ : κ ≠ 0) (A : Matrix m n ℂ) :
    LinearMap.range (κ • (A * Aᴴ)).mulVecLin = LinearMap.range A.mulVecLin := by
  have hs : (κ • (A * Aᴴ)).mulVecLin = κ • (A * Aᴴ).mulVecLin := by
    ext v i
    simp
  rw [hs, LinearMap.range_smul _ _ hκ, range_mul_conjTranspose_self A]

set_option maxHeartbeats 4000000 in
/-- **The end cut is the orthogonal projection onto the product of `B` and `L`** (Lemma 15.64), read flat: the
range of `D = b |Γ| m (P_B ⊗ Λ) m^*` is the range of `m (P_B ⊗ Λ)`. -/
theorem endCut_range :
    LinearMap.range (mat (BalObj.hom (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))))).mulVecLin =
      LinearMap.range (hostFlatMul c.strands.host *
        (hostFlatProj c.strands.host 0 ⊗ₖ c.vacuum.hostLoopProj.flat)).mulVecLin := by
  set Y := hostFlatMul c.strands.host * (hostFlatProj c.strands.host 0 ⊗ₖ c.vacuum.hostLoopProj.flat)
  set κ : ℂ := (c.vacuum.V.dB : ℂ) * (Fintype.card (c.strands.KR.ι × c.strands.KL.ι) : ℂ)
  have hP : hostFlatProj c.strands.host 0 * hostFlatProj c.strands.host 0 = hostFlatProj c.strands.host 0 := by
    rw [hostFlatProj_mul, ite_eq_left rfl]
  have hΛ : c.vacuum.hostLoopProj.flat * c.vacuum.hostLoopProj.flat = c.vacuum.hostLoopProj.flat := by
    have e := bal_mat_comp c.vacuum.whole.loopProjH c.vacuum.whole.loopProjH
    rw [c.vacuum.whole.loopProjH_idem] at e
    exact e.symm
  have hPΛ : (hostFlatProj c.strands.host 0 ⊗ₖ c.vacuum.hostLoopProj.flat) =
      (hostFlatProj c.strands.host 0 ⊗ₖ c.vacuum.hostLoopProj.flat) *
        (hostFlatProj c.strands.host 0 ⊗ₖ c.vacuum.hostLoopProj.flat)ᴴ := by
    rw [conjTranspose_kronecker, hostFlatProj_herm, hostFlat_loop_herm, ← mul_kronecker_mul, hP, hΛ]
  have hD : mat (BalObj.hom (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) = κ • (Y * Yᴴ) := by
    rw [loops_endCut c]
    congr 1
    conv_lhs => rw [hPΛ]
    simp only [Y, conjTranspose_mul, Matrix.mul_assoc]
  have hκ : κ ≠ 0 := by
    have h := (loops_frameLaw c).1
    have h' : ((c.vacuum.V.dB * (Fintype.card (c.strands.KR.ι × c.strands.KL.ι) : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr h.ne'
    simpa [κ] using h'
  rw [hD]
  exact range_smul_mul_conjTranspose_self hκ Y

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.64** (Step 4: loops; the grades permute the summands), at a component of the fine opening with the
numbering of the grade labels and of the centre adjoined:
(1) the summands `𝔭_i` of the grade-zero algebra are central idempotents, permuted by the grades,
`x 𝔭_i = 𝔭_(γ ⋅ i) x` for `x` of the grade `γ`; the loops form a subalgebra `𝖫` closed under adjoints containing the
summands, with `𝓛_(i,-γ) 𝓛_(iγ) = 𝓛_(i0)` at every grade with a loop (`loops_summands`);
(2) every loop has one summand at its two ends: it commutes with the summands, is the sum of its diagonal parts,
each a loop, and has no part between two different summands;
(3) for each `i` the grades with a nonzero loop at `i` are the grades that fix `i`;
(4) the frame law holds with the one number `g_𝖫 = 1/(|Γ| b)`: `Σ x_k x_k^† = g_𝖫 𝔭_i = Σ x_k^† x_k` over every
orthonormal basis of every nonzero `𝓛_(iγ)`;
(5) the loop projection `Λ` is a diagram, a self-adjoint idempotent; the end cut is
`D = b |Γ| m (P_B ⊗ Λ) m^*`, a self-adjoint idempotent with `D Λ = Λ = Λ D`, fixing `B` and the product of `B` and
`𝖫`, and its range is the range of `m (P_B ⊗ Λ)`;
(6) for `γ` with a loop at `i` and every `γ'`, the product `𝓛_(iγ) ⊗_(𝓛_(i0)) 𝓛_(iγ') → 𝓛_(i,γ+γ')` is a bijection
with the Gram `g_𝖫`, and `𝓛_(i,-γ) 𝓛_(iγ) = 𝓛_(i0)`. -/
theorem lemma_15_64 :
    type_of% (loops_summands c) ∧
    (∀ x : Matrix (AC).cutAlg.ι (AC).cutAlg.ι ℂ, x ∈ (AC).loopAlg → (∀ a, (ZC).p a * x = x * (ZC).p a) ∧
      x = ∑ a, (ZC).p a * x * (ZC).p a ∧ (∀ a, (ZC).p a * x * (ZC).p a ∈ (AC).loopAlg) ∧
      ∀ a b, a ≠ b → (ZC).p a * x * (ZC).p b = 0) ∧
    (∀ a, gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt c)) a = summandStabilizer (ZC) a) ∧
    type_of% (loops_frameLaw c) ∧
    (type_of% (loops_endCut c) ∧ type_of% (loops_endCut_projection c) ∧ type_of% (endCut_range c)) ∧
    (∀ (i : Fin (ZC).r) (γ γ' : (AC).cutAlg.G), type_of% (loopProduct_at_cut c i γ γ')) := by
  refine ⟨loops_summands c, fun x hx => ⟨fun a => loops_one_summand c x hx a, (loop_eq_sum_diag c x hx).1,
    (loop_eq_sum_diag c x hx).2, fun a b hab => loop_offDiag_zero c x hx hab⟩,
    loops_gradesWithLoop_eq_stabilizer c, loops_frameLaw c,
    ⟨loops_endCut c, loops_endCut_projection c, endCut_range c⟩, fun i γ γ' hγ => loopProduct_at_cut c i γ γ' hγ⟩

end Loops

end SymPlGH.Paper.Section15Steps
