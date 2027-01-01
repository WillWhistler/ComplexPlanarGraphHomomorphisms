module

public import SymPlGH.Paper.ProcedureRelabel

@[expose] public section

attribute [local simp] Function.swap

/-!
# The steps decide the normal form of a bipartite block, and return one

The explicit steps on the block itself, with quotients modulo roots of unity
in place of absolute values:

1. the classes of proportional rows and columns;
2. aligned magnitudes `ρ`, `ρ'` (`AlignedMagnitudes`);
3. the table `K = A/(ρ ρ')`;
4. to 7. words, cube, matching of the axes and indices read from `K` by the
   rigidity tests `SameWordRows`, `AdjacentRows`, `SameRatioClass`,
   `SameCoreRows` (`Labelling.QuotientSpec`);
8. the scalar, couplings, Hadamard factor and phases by quotients, with their
   tests (`Labelling.Step8Pass`);
9. the profile law and the sign law (`Labelling.Step9Pass`).

**Soundness** (`hasBipartiteNormalForm_of_steps`): if the tests of Steps 1, 2
and 7 (`ClassPass`) and of Steps 8 and 9 pass, the computed data are a
bipartite normal form of the block (`Labelling.toBipartiteNormalForm`).

**Completeness** (`steps_pass_of_form`): if the block has a bipartite normal
form, then for every labelling found by Steps 1 to 7 and every choice of the
square roots of the couplings, Steps 8 and 9 pass; and such a labelling
exists (`exists_labelling_of_form`).

So the steps succeed exactly when the block has a bipartite normal form
(`hasBipartiteNormalForm_iff_steps`).
-/

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices BipartiteData
open scoped BigOperators ComplexConjugate Matrix

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

/-! ### The labelling of a form -/

section OfForm

variable (F : BipartiteNormalForm A)

/-- The labelling read off a bipartite normal form: its words, indices and
magnitudes, the rows and columns of twin number `0` fixed, and its couplings. -/
def labellingOfForm : Labelling A where
  bits := F.bits
  order := F.order
  rowWord := rw F
  rowIndex := ri F
  colWord := cw F
  colIndex := ci F
  rowMag := rm F
  colMag := cm F
  rowRep a s := rowOf F s a ⟨0, F.rowTwins_pos⟩
  colRep a s := colOf F s a ⟨0, F.colTwins_pos⟩
  rowRep_word _ _ := rw_rowOf F _ _ _
  rowRep_index _ _ := ri_rowOf F _ _ _
  colRep_word _ _ := cw_colOf F _ _ _
  colRep_index _ _ := ci_colOf F _ _ _
  rowBase := ⟨0, F.order_pos⟩
  colBase := ⟨0, F.order_pos⟩
  coupling := F.coupling

theorem classPass_ofForm : (labellingOfForm F).ClassPass where
  rows x x' := by
    rw [rowsProportional_iff_form F]; exact and_comm
  cols y y' := by
    rw [rowsProportional_iff_form F.transposeForm]; exact and_comm
  rowAligned := alignedMagnitudes_form F
  colAligned := alignedMagnitudes_form F.transposeForm

/-- The presentation of `K` given by the form itself. -/
def presentedOfForm : (labellingOfForm F).PresentedBy where
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four := F.coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  rowPhase := rp F
  colPhase := cp F
  rowPhase_torsion := rp_torsion F
  colPhase_torsion := cp_torsion F
  entry x y := by
    have e := (quotientPresentation F (MagScale.refl (rm F)) (MagScale.refl (cm F))).entry x y
    change (labellingOfForm F).K x y = _ at e
    rw [e]
    change F.scale / (1 * 1) * (rp F x / 1) * (cp F y / 1) * F.hadamard (ri F x) (ci F y) *
      wordFactor F.coupling (rw F x) (cw F y) = F.scale * wordFactor F.coupling (rw F x) (cw F y) *
        F.hadamard (ri F x) (ci F y) * rp F x * cp F y
    simp only [mul_one, div_one]
    ring

/-- Rows whose words differ in the bit `j` and columns whose words differ in
the bit `k` change the class of the pair of quotients exactly when `j = k`. -/
theorem matching_of_presentation {G : GridPresentation A} (red : G.Reduced) (hU : UniformClasses A)
    {x x' : Fin l} {y y' : Fin r} {j k : G.Axis}
    (hx : G.leftWord x' = flipBit (G.leftWord x) j)
    (hy : G.rightWord y' = flipBit (G.rightWord y) k) :
    ¬ SameRatioClass A x x' y y' ↔ j = k := by
  rw [G.sameRatioClass_iff_of_flip red hU hx, hy]
  by_cases h : j = k
  · subst h; rw [flipBit_self]; simp
  · rw [flipBit_of_ne _ h]; simp [h]

theorem quotientSpec_ofForm : (labellingOfForm F).QuotientSpec := by
  set R := MagScale.refl (rm F)
  set R' := MagScale.refl (cm F)
  set G := quotientPresentation F R R'
  have red := quotientPresentation_reduced F R R'
  have hU := uniformClasses_quotient F R R'
  exact
  { rowWord_iff := fun x x' => (sameWordRows_quotient_iff F R R' x x').symm
    rowAdj_iff := fun x x' => (adjacentRows_quotient_iff F R R' x x').symm
    colWord_iff := fun y y' => (sameWordCols_quotient_iff F R R' y y').symm
    colAdj_iff := fun y y' => (adjacentCols_quotient_iff F R R' y y').symm
    matching := fun x x' y y' j k hx hy => matching_of_presentation (G := G) red hU hx hy
    rowIndex_iff := fun x x' => (sameCoreRows_quotient_iff F R R' _ x x').symm
    colIndex_iff := fun y y' => (sameCoreCols_quotient_iff F R R' _ y y').symm }

theorem coupling_sq_ofForm (ν : Fin F.bits) :
    (labellingOfForm F).coupling ν ^ 2 = (labellingOfForm F).crossRatioAt ν :=
  ((presentedOfForm F).crossRatioAt_eq ν).symm

end OfForm

/-! ### The theorem -/

/-- **Soundness.** If the class tests and Steps 8 and 9 pass, the block has a
bipartite normal form: the one computed by the steps. -/
theorem hasBipartiteNormalForm_of_steps [NeZero l] (L : Labelling A) (hC : L.ClassPass)
    (h8 : L.Step8Pass) (h9 : L.Step9Pass) : HasBipartiteNormalForm A :=
  ⟨L.toBipartiteNormalForm hC h8 h9⟩

/-- **Completeness.** If the block has a bipartite normal form, then for every
labelling found by Steps 1 to 7 and every choice of the square roots of the
cross ratios, Steps 8 and 9 pass. -/
theorem steps_pass_of_form (F : BipartiteNormalForm A) (L : Labelling A) (hC : L.ClassPass)
    (hQ : L.QuotientSpec) (hsq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) :
    L.Step8Pass ∧ L.Step9Pass := by
  obtain ⟨ρel⟩ := exists_relabel (F := F) hC hQ
  set P := presentedByOfRelabel F L hC ρel
  obtain ⟨⟨r1, r2⟩, ⟨c1, c2⟩⟩ := colourLaws_of_relabel F L hC ρel
  exact ⟨Labelling.step8Pass_of_presented P hsq, Labelling.step9Pass_of_presented P hsq r1 r2 c1 c2⟩

/-- **A labelling exists**: Steps 1 to 7 succeed on a block with a bipartite
normal form. -/
theorem exists_labelling_of_form (F : BipartiteNormalForm A) :
    ∃ L : Labelling A, L.ClassPass ∧ L.QuotientSpec ∧ ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν :=
  ⟨labellingOfForm F, classPass_ofForm F, quotientSpec_ofForm F, coupling_sq_ofForm F⟩

/-- **The steps decide the bipartite normal form** (Form (QR), on the block
itself): a block has a bipartite normal form exactly when Steps 1 to 9
succeed for some, equivalently for every, choice. -/
theorem hasBipartiteNormalForm_iff_steps [NeZero l] :
    HasBipartiteNormalForm A ↔ ∃ L : Labelling A, L.ClassPass ∧ L.QuotientSpec ∧
      (∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) ∧ L.Step8Pass ∧ L.Step9Pass := by
  constructor
  · rintro ⟨F⟩
    obtain ⟨L, hC, hQ, hsq⟩ := exists_labelling_of_form F
    exact ⟨L, hC, hQ, hsq, steps_pass_of_form F L hC hQ hsq⟩
  · rintro ⟨L, hC, -, -, h8, h9⟩
    exact hasBipartiteNormalForm_of_steps L hC h8 h9

end SymPlGH.Paper.Procedure
