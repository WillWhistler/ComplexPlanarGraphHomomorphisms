module

public import SymPlGH.Paper.Section15PiecesCentreUnit
public import SymPlGH.Paper.ComponentGrades.Host

/-!
# Lemmas 15.63, 15.64, 15.68 and 15.69: the grade-zero algebra, loops, the labels, the counts

At every cell of every support pair of a two-power cyclic presentation of finite type (with
conjugation roots), with the codes of the cell at the four sorts: the grades, the centre of the
grade-zero algebra and the two comparison sorts, whose labels are the labels of the pairs of loops
`J` and `J'` (the piece labels).

* `labels_act_doubledWire`: **Lemma 15.68** ((5d) the labels act on the doubled wire): with the
  numbering adjoined (at every resolution of the frame), the labels of each of the two bundles of
  `J` and `J'` act on the doubled wire, in its two orders, by orthogonal projections `Θ_j` that
  commute with the two actions and add up to the identity (`pieces_a_labels`), and the slices of
  the action are realisable (`cellsJLegs_actualAdj`). Their ranges are the pieces.
* `pieces_counts`: **Lemma 15.69** (Step 6: the counts): for the slices `A_a` of the labels of the
  centre, the centre acting through its own product, `Σ_a |tr A_a|² = d ct` with
  `ct = |Γ₀| |S| |T| / (d |Γ|)` (`RNatCell.pieces_b_ownProduct`); the Gram matrix of the slices of
  the piece labels is `d` times a projection (`cellsJLegs_gram`); both partial traces of a piece
  are `d` times central projections, its two end projections (`cellsJFrameCounts`); and a further
  cut by a summand agrees with the piece on every summand that it meets (`pieces_b_furtherCut`).
* `loops_summands`: of **Lemma 15.64** (Step 4), at a component of the unit with the numbering adjoined:
  the summands are central idempotents permuted by the grades, the loops form a subalgebra closed under
  adjoints, the grades with a loop at a summand form a group with `𝓛_(i,-γ) 𝓛_(iγ) = 𝓛_(i0)`, and the
  frame law holds with one positive number.
* `gradeZero_gram`: of **Lemma 15.63** (Step 3), the grade-zero algebra is the range of `Π₀ ⊗ Π₀`, with
  `m m^* = 1 / (s_R s_L)` on it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Paper.Section15 SymPlGH.Assembly.Final

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.68** ((5d) The labels act on the doubled wire): at every cell, with the numbering
adjoined, the labels of the bundles of `J` and of `J'` act on the doubled wire by orthogonal
projections that commute with the two actions, are realisable and add up to the identity. -/
theorem labels_act_doubledWire_core :
    type_of% @pieces_a_labels ∧ type_of% @SymPlGH.Assembly.OuterJoin.cellsJLegs_actualAdj :=
  ⟨@pieces_a_labels, @SymPlGH.Assembly.OuterJoin.cellsJLegs_actualAdj⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.69** (Step 6: the counts): at every cell, the first count `Σ_a |tr A_a|² = d ct`
with the centre acting through its own product; the Gram matrix of the slices of the piece labels
is `d` times a projection; both partial traces of a piece are `d` times central projections, its
end projections; and a further cut by a summand agrees with the piece on every summand that it
meets. -/
theorem pieces_counts :
    type_of% @RNatCell.pieces_b_ownProduct ∧ type_of% @cellsJLegs_gram ∧ type_of% @cellsJFrameCounts ∧
      type_of% @pieces_b_furtherCut :=
  ⟨@RNatCell.pieces_b_ownProduct, @cellsJLegs_gram, @cellsJFrameCounts, @pieces_b_furtherCut⟩

/-! ### Lemma 15.64 at a component and at the cell -/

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

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.64** (Step 4), at a component of the unit, with the numbering of the grade labels and of
the centre adjoined (the cut refined by the numbered centre): the summands `𝔭_i` of the grade-zero algebra
are central idempotents, self-adjoint, orthogonal, nonzero and with the sum `1`; the grades permute them,
`x 𝔭_i = 𝔭_(γ ⋅ i) x` for `x` of the grade `γ`, the move of every grade being a permutation that
composes as the grades add; the loops form a subalgebra `𝖫` closed under adjoints that contains the
summands; for each `i` the grades with a nonzero loop at `i` form a group `Γ_i` with
`𝓛_(i,-γ) 𝓛_(iγ) = 𝓛_(i0)` (`FullLoops`); and the frame law holds: over every orthonormal basis `(x_k)`
of a nonzero `𝓛_(iγ)`, `Σ_k x_k x_k^† = Σ_k x_k^† x_k = g_𝖫 𝔭_i` with one number `g_𝖫 > 0`. -/
theorem loops_summands :
    (∀ a, ((ZC).p a)ᴴ = (ZC).p a ∧ (AC).cutAlg.grading.Central ((ZC).p a) ∧ (ZC).p a ≠ 0) ∧
    (∀ a b, (ZC).p a * (ZC).p b = if a = b then (ZC).p a else 0) ∧ ∑ a, (ZC).p a = 1 ∧
    (∀ (g : (AC).cutAlg.G) (x : Matrix (AC).cutAlg.ι (AC).cutAlg.ι ℂ), x ∈ (AC).cutAlg.part g →
      ∀ a, x * (ZC).p a = (ZC).p ((ZC).move g a) * x) ∧
    (∀ g, Function.Bijective ((ZC).move g)) ∧ (∀ a, (ZC).move 0 a = a) ∧
    (∀ g h a, (ZC).move g ((ZC).move h a) = (ZC).move (g + h) a) ∧
    (∀ x ∈ (AC).loopAlg, xᴴ ∈ (AC).loopAlg) ∧ (∀ a, (ZC).p a ∈ (AC).loopAlg) ∧
    FullLoops (ZC) (AC).loopAlg ∧
    (∀ a, ∀ g, g ∈ gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
      (centreCut_fullLoops (FineCut.centreCutCopiesAt c)) a ↔
        LoopSystem.loopSpace (ZC) (AC).loopAlg a g ≠ ⊥) ∧
    0 < (AC).W.V.dB * (AC).W.k ^ 2 ∧
    FrameLoops (ZC) (AC).loopAlg ((AC).W.V.dB * (AC).W.k ^ 2) := by
  have E := FineCut.centreCutCopiesAt c
  have hP := CentralBlocks.grades_permute (ZC)
  have hk : (AC).W.k ≠ 0 := fun h => by
    have e := (AC).W.k_mul
    rw [h, Complex.ofReal_zero, zero_mul] at e
    exact zero_ne_one e
  exact ⟨fun a => ⟨(ZC).herm a, (ZC).central a, (ZC).ne_zero a⟩, (ZC).mul, (ZC).sum, hP.1, hP.2.2.1,
    hP.2.2.2.1, hP.2.2.2.2, fun x hx => star_mem hx, centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c),
    centreCut_fullLoops (FineCut.centreCutCopiesAt c), fun a g => Iff.rfl,
    mul_pos (AC).W.V.dB_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))),
    refinedBlocks_frameLoops (AC) E.hnat E.hvac E.hloop E.hvv E.hv1 (centreCut_closedScalar _ _ _) E.hlines⟩

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.64** (Step 4), every loop has one summand at its two ends: at a component of the unit with
the numbering adjoined, every loop commutes with every summand, `𝔭_i x = x 𝔭_i`, so that a loop cut by
`𝔭_i` on one side is cut by `𝔭_i` on the other. -/
theorem loops_one_summand (x : Matrix (AC).cutAlg.ι (AC).cutAlg.ι ℂ) (hx : x ∈ (AC).loopAlg)
    (a : Fin (ZC).r) : (ZC).p a * x = x * (ZC).p a := by
  have E := FineCut.centreCutCopiesAt c
  obtain ⟨i, hi, -⟩ := refinedBlocks_p (AC) E.hnat E.hvac E.hloop E.hvv E.hv1 (centreCut_closedScalar _ _ _)
    E.hlines a
  rw [show (ZC).p a = _ from hi]
  exact leftAction_comm_loop (AC).W (AC).hostLaws (AC).hostStd (copy_vac (AC).W E.hvac i) (E.hpass i) hx

/-- **Lemma 15.63** (Step 3), the grade-zero algebra and its product: at a component of the unit the
grade-zero algebra `B = P₀ F_R ⊗ P₀ F_L` is the range of the projection `Π₀ ⊗ Π₀` of grade zero of the
doubled wire (the vacuum of the cut), and the product `m` of the doubled wire satisfies
`m (Π₀ ⊗ Π₀) m^* = (s_R s_L)⁻¹ Π₀`, so that on `B`, `m m^* = 1 / (s_R s_L)`. -/
theorem gradeZero_gram :
    c.vacuum.V.e = c.strands.hostProj 0 ∧ c.strands.hostProj 0 = c.strands.KR.proj c.strands.KR.vac ⊗ₘ
      c.strands.KL.proj c.strands.KL.vac ∧
    type_of% (SymPlGH.Paper.ComponentGrades.CutStrands.host_gram c.strands 0 0) :=
  ⟨c.vacuum.e_proj_zero, SymPlGH.Evaluation.Odd.Fine.CutStrands.hostProj_zero c.strands, SymPlGH.Paper.ComponentGrades.CutStrands.host_gram c.strands 0 0⟩

end Loops

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.63** (Step 3), the summands: at every cell, on every component of the unit acting on the
host, the grade-zero algebra is read in signed coordinates as a sum of graded-simple standard summands,
all of one dimension, the residual dimension `d` (the block dimension of the host), which is also the
block dimension of the vacuum of the fine cut. -/
theorem gradeZero_summands : type_of% @residualDimension :=
  @residualDimension

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.65** ((5a) pairs of loops), the groups: at the cut of every cell refined by the numbered
centre, the groups `Γ_i` of the grades with a loop at the summands are one group `Γ₀`, the set of the grades
fixing each summand, whose order is the number of the comparison code (the labels of the pairs of loops
over a pair of summands). -/
theorem loopGroups_one : type_of% @RNatCell.centreCut_gradesWithLoop_group :=
  @RNatCell.centreCut_gradesWithLoop_group

end SymPlGH.Paper.Section15Steps
