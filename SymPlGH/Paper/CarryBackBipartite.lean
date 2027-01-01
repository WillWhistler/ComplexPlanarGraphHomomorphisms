module

public import SymPlGH.Paper.CarryBack
public import SymPlGH.Paper.NormalForm.HardnessBipartite
public import SymPlGH.Paper.ProcedureForwardBipartite

/-!
# Carrying a bipartite normal form through purification: the correspondences

The bipartite case of `SymPlGH.Paper.CarryBack`.

*Back to the block.* For a passing two-shore run of the structural reduction
(a purification of the block `A`, a lift and a reduced presentation `G` of the
lift), the bipartite normal form `sortedComplexForm` of `A` has, on each side,
the bit vectors, indices and phases of the chosen copies in the lift, the
core of the presentation as Hadamard factor, the images under the map back of
the scalar and the couplings of the presentation, and as magnitude of a colour
the image under the map back of the inverse of its endpoint factor
(`sortedComplexForm_correspondence`). Over the algebraic numbers
(`sortedRunForm`) the same holds through the embedding, with the magnitudes of
each side divided by the first one and the scalar multiplied by the first
magnitude of each side (`sortedRunForm_correspondence`). Both hold for every reduced
presentation of a lift of a purification by admissible multiplicities, in particular of the
block without magnitudes (Lemma 25.6(i): `sortedComplexForm_correspondenceWith`,
`sortedRunForm_correspondenceWith`), of which the statements for runs are instances.

*Forward to the purification.* A bipartite normal form of `A` and a
purification `B` of `A` give a bipartite normal form of `B` with the same
colours, bit vectors, indices, twin numbers and Hadamard factor, positive
rational magnitudes and phases changed by roots of unity depending only on the
magnitude of the twin; and the matrix obtained from `B` by dividing each entry
by the magnitudes of its row and its column has a bipartite normal form of the
same shape in which every magnitude is one
(`BipartiteNormalForm.forwardForm_correspondence`,
`BipartiteNormalForm.carryForward`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Formula
  SymPlGH.Paper.Choices
open scoped BigOperators

/-- **Two bipartite normal forms with the same shape**: the same numbers of
bits, indices and twins on each side, every row and every column with the same
bit vector, index and twin number, and the same Hadamard factor. -/
def BipartiteNormalForm.SameShape {K L R : Type} [Field K] {A B : L → R → K}
    (F : BipartiteNormalForm A) (F' : BipartiteNormalForm B) : Prop :=
  ∃ (hb : F'.bits = F.bits) (ho : F'.order = F.order) (ht : F'.rowTwins = F.rowTwins)
    (ht' : F'.colTwins = F.colTwins),
    (∀ x, F.rowColour x = tripleCongr hb ho ht (F'.rowColour x)) ∧
      (∀ y, F.colColour y = tripleCongr hb ho ht' (F'.colColour y)) ∧
      ∀ a b, F'.hadamard a b = F.hadamard (finCongr ho a) (finCongr ho b)

/-! ### Back to the block: the form of a passing two-shore run -/

section BackWith

variable {l r : ℕ} {A B : Fin l → Fin r → ℂ} (hA : ∀ x y, A x y ≠ 0) (hP : IsPurification A B)
  (pass : ProfileLaws B) (L : CopyLift B) (hl : 0 < l) (hr : 0 < r) (G : GridPresentation L.table)
  (red : G.Reduced)
  (SL : ShoreForm (sortedRowRunWith hA hP pass L hl hr G).word (sortedRowRunWith hA hP pass L hl hr G).index
    (sortedRowRunWith hA hP pass L hl hr G).μ (sortedRowRunWith hA hP pass L hl hr G).θ)
  (SR : ShoreForm (sortedColRunWith hA hP pass L hl hr G).word (sortedColRunWith hA hP pass L hl hr G).index
    (sortedColRunWith hA hP pass L hl hr G).μ (sortedColRunWith hA hP pass L hl hr G).θ)

/-- **The bipartite normal form of a reduced presentation of a lift by admissible
multiplicities has the data of the presentation** (Lemma 25.6(i), for every admissible pair of
copy maps). On each side the bit vector, the index, the magnitude and the
phase of a colour are those of its side of the run (the word, core label and
phase of its chosen copy, and the image under the map back of the inverse of
its endpoint factor); the Hadamard factor is the core of the presentation; the
scalar and the couplings are the images under the map back of those of the
presentation. -/
theorem sortedComplexForm_correspondenceWith :
    (∀ x, ((sortedComplexFormWith hA hP pass L hl hr G red SL SR).rowColour x).1 =
          (sortedRowRunWith hA hP pass L hl hr G).word x ∧
        ((sortedComplexFormWith hA hP pass L hl hr G red SL SR).rowColour x).2.1 =
          (sortedRowRunWith hA hP pass L hl hr G).index x ∧
        (sortedComplexFormWith hA hP pass L hl hr G red SL SR).rowMagnitude
            ((sortedComplexFormWith hA hP pass L hl hr G red SL SR).rowColour x).2.2 =
          (sortedRowRunWith hA hP pass L hl hr G).μ x ∧
        (sortedComplexFormWith hA hP pass L hl hr G red SL SR).rowPhase
            ((sortedComplexFormWith hA hP pass L hl hr G red SL SR).rowColour x).1
            ((sortedComplexFormWith hA hP pass L hl hr G red SL SR).rowColour x).2.1
            ((sortedComplexFormWith hA hP pass L hl hr G red SL SR).rowColour x).2.2 =
          (sortedRowRunWith hA hP pass L hl hr G).θ x) ∧
      (∀ y, ((sortedComplexFormWith hA hP pass L hl hr G red SL SR).colColour y).1 =
          (sortedColRunWith hA hP pass L hl hr G).word y ∧
        ((sortedComplexFormWith hA hP pass L hl hr G red SL SR).colColour y).2.1 =
          (sortedColRunWith hA hP pass L hl hr G).index y ∧
        (sortedComplexFormWith hA hP pass L hl hr G red SL SR).colMagnitude
            ((sortedComplexFormWith hA hP pass L hl hr G red SL SR).colColour y).2.2 =
          (sortedColRunWith hA hP pass L hl hr G).μ y ∧
        (sortedComplexFormWith hA hP pass L hl hr G red SL SR).colPhase
            ((sortedComplexFormWith hA hP pass L hl hr G red SL SR).colColour y).1
            ((sortedComplexFormWith hA hP pass L hl hr G red SL SR).colColour y).2.1
            ((sortedComplexFormWith hA hP pass L hl hr G red SL SR).colColour y).2.2 =
          (sortedColRunWith hA hP pass L hl hr G).θ y) ∧
      (∀ a b, (sortedComplexFormWith hA hP pass L hl hr G red SL SR).hadamard a b =
        (sortedRowRunWith hA hP pass L hl hr G).G.core ((sortedRowRunWith hA hP pass L hl hr G).eC.symm a)
          ((sortedRowRunWith hA hP pass L hl hr G).eC.symm b)) ∧
      (sortedComplexFormWith hA hP pass L hl hr G red SL SR).scale =
        transport (sortedRowRunWith hA hP pass L hl hr G).T.π (sortedRowRunWith hA hP pass L hl hr G).T.γ
          (sortedRowRunWith hA hP pass L hl hr G).G.scale ∧
      ∀ j, (sortedComplexFormWith hA hP pass L hl hr G red SL SR).coupling j =
        transport (sortedRowRunWith hA hP pass L hl hr G).T.π (sortedRowRunWith hA hP pass L hl hr G).T.γ
          ((sortedRowRunWith hA hP pass L hl hr G).G.axis ((sortedRowRunWith hA hP pass L hl hr G).eA.symm j)) :=
  ⟨fun x => ⟨SL.colour_word x, SL.colour_index x, SL.magnitude_colour x, SL.phase_colour x⟩,
    fun y => ⟨SR.colour_word y, SR.colour_index y, SR.magnitude_colour y, SR.phase_colour y⟩,
    fun _ _ => rfl, rfl, fun _ => rfl⟩

end BackWith

section Back

variable {l r : ℕ} {A : Fin l → Fin r → ℂ} (hA : ∀ x y, A x y ≠ 0) (R : Run A)
  (pass : ProfileLaws R.B) (hl : 0 < l) (hr : 0 < r) (G : GridPresentation R.lift.table)
  (red : G.Reduced)
  (SL : ShoreForm (sortedRowRun hA R pass hl hr G).word (sortedRowRun hA R pass hl hr G).index
    (sortedRowRun hA R pass hl hr G).μ (sortedRowRun hA R pass hl hr G).θ)
  (SR : ShoreForm (sortedColRun hA R pass hl hr G).word (sortedColRun hA R pass hl hr G).index
    (sortedColRun hA R pass hl hr G).μ (sortedColRun hA R pass hl hr G).θ)

/-- **The bipartite normal form of a passing two-shore run has the data of the
presentation.** On each side the bit vector, the index, the magnitude and the
phase of a colour are those of its side of the run (the word, core label and
phase of its chosen copy, and the image under the map back of the inverse of
its endpoint factor); the Hadamard factor is the core of the presentation; the
scalar and the couplings are the images under the map back of those of the
presentation. -/
theorem sortedComplexForm_correspondence :
    (∀ x, ((sortedComplexForm hA R pass hl hr G red SL SR).rowColour x).1 =
          (sortedRowRun hA R pass hl hr G).word x ∧
        ((sortedComplexForm hA R pass hl hr G red SL SR).rowColour x).2.1 =
          (sortedRowRun hA R pass hl hr G).index x ∧
        (sortedComplexForm hA R pass hl hr G red SL SR).rowMagnitude
            ((sortedComplexForm hA R pass hl hr G red SL SR).rowColour x).2.2 =
          (sortedRowRun hA R pass hl hr G).μ x ∧
        (sortedComplexForm hA R pass hl hr G red SL SR).rowPhase
            ((sortedComplexForm hA R pass hl hr G red SL SR).rowColour x).1
            ((sortedComplexForm hA R pass hl hr G red SL SR).rowColour x).2.1
            ((sortedComplexForm hA R pass hl hr G red SL SR).rowColour x).2.2 =
          (sortedRowRun hA R pass hl hr G).θ x) ∧
      (∀ y, ((sortedComplexForm hA R pass hl hr G red SL SR).colColour y).1 =
          (sortedColRun hA R pass hl hr G).word y ∧
        ((sortedComplexForm hA R pass hl hr G red SL SR).colColour y).2.1 =
          (sortedColRun hA R pass hl hr G).index y ∧
        (sortedComplexForm hA R pass hl hr G red SL SR).colMagnitude
            ((sortedComplexForm hA R pass hl hr G red SL SR).colColour y).2.2 =
          (sortedColRun hA R pass hl hr G).μ y ∧
        (sortedComplexForm hA R pass hl hr G red SL SR).colPhase
            ((sortedComplexForm hA R pass hl hr G red SL SR).colColour y).1
            ((sortedComplexForm hA R pass hl hr G red SL SR).colColour y).2.1
            ((sortedComplexForm hA R pass hl hr G red SL SR).colColour y).2.2 =
          (sortedColRun hA R pass hl hr G).θ y) ∧
      (∀ a b, (sortedComplexForm hA R pass hl hr G red SL SR).hadamard a b =
        (sortedRowRun hA R pass hl hr G).G.core ((sortedRowRun hA R pass hl hr G).eC.symm a)
          ((sortedRowRun hA R pass hl hr G).eC.symm b)) ∧
      (sortedComplexForm hA R pass hl hr G red SL SR).scale =
        transport (sortedRowRun hA R pass hl hr G).T.π (sortedRowRun hA R pass hl hr G).T.γ
          (sortedRowRun hA R pass hl hr G).G.scale ∧
      ∀ j, (sortedComplexForm hA R pass hl hr G red SL SR).coupling j =
        transport (sortedRowRun hA R pass hl hr G).T.π (sortedRowRun hA R pass hl hr G).T.γ
          ((sortedRowRun hA R pass hl hr G).G.axis ((sortedRowRun hA R pass hl hr G).eA.symm j)) :=
  ⟨fun x => ⟨SL.colour_word x, SL.colour_index x, SL.magnitude_colour x, SL.phase_colour x⟩,
    fun y => ⟨SR.colour_word y, SR.colour_index y, SR.magnitude_colour y, SR.phase_colour y⟩,
    fun _ _ => rfl, rfl, fun _ => rfl⟩

end Back

section BackQbarWith

variable {l r : ℕ} {A : Fin l → Fin r → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
  {B : Fin l → Fin r → ℂ} (hP : IsPurification (fun x y => ι (A x y)) B) (pass : ProfileLaws B)
  (L : CopyLift B) (hl : 0 < l) (hr : 0 < r) (G : GridPresentation L.table) (red : G.Reduced)

/-- **Lemma 25.6(i) for every admissible pair of copy maps.** The bipartite normal form over
the algebraic numbers of a reduced presentation of a lift by admissible multiplicities of a
purification has the data of the presentation, read through the embedding `ι`: the colours,
bit vectors and indices of each side are those of `sortedComplexFormWith`; the
images of the phases are the phases of the chosen copies; the image of the
Hadamard factor is the core of the presentation; the images of the couplings
are the images under the map back of the couplings of the presentation; the
images of the magnitudes of each side are those of the complex form divided by
its first magnitude, and the image of the scalar is the scalar of the complex
form times the first magnitude of each side. -/
theorem sortedRunForm_correspondenceWith :
    let SL := Classical.choice (sortedRowRunWith hA hP pass L hl hr G).nonempty_shoreForm
    let SR := Classical.choice (sortedColRunWith hA hP pass L hl hr G).nonempty_shoreForm
    let Fc := sortedComplexFormWith hA hP pass L hl hr G red SL SR
    let F := sortedRunFormWith hA hP pass L hl hr G red
    (∀ x, (F.rowColour x).1 = (sortedRowRunWith hA hP pass L hl hr G).word x ∧
        (F.rowColour x).2.1 = (sortedRowRunWith hA hP pass L hl hr G).index x ∧
        ι (F.rowPhase (F.rowColour x).1 (F.rowColour x).2.1 (F.rowColour x).2.2) =
          (sortedRowRunWith hA hP pass L hl hr G).θ x ∧
        ι (F.rowMagnitude (F.rowColour x).2.2) =
          (sortedRowRunWith hA hP pass L hl hr G).μ x / Fc.rowMagnitude Fc.firstRowTwin) ∧
      (∀ y, (F.colColour y).1 = (sortedColRunWith hA hP pass L hl hr G).word y ∧
        (F.colColour y).2.1 = (sortedColRunWith hA hP pass L hl hr G).index y ∧
        ι (F.colPhase (F.colColour y).1 (F.colColour y).2.1 (F.colColour y).2.2) =
          (sortedColRunWith hA hP pass L hl hr G).θ y ∧
        ι (F.colMagnitude (F.colColour y).2.2) =
          (sortedColRunWith hA hP pass L hl hr G).μ y / Fc.colMagnitude Fc.firstColTwin) ∧
      (∀ a b, ι (F.hadamard a b) =
        (sortedRowRunWith hA hP pass L hl hr G).G.core ((sortedRowRunWith hA hP pass L hl hr G).eC.symm a)
          ((sortedRowRunWith hA hP pass L hl hr G).eC.symm b)) ∧
      ι F.scale =
        transport (sortedRowRunWith hA hP pass L hl hr G).T.π (sortedRowRunWith hA hP pass L hl hr G).T.γ
          (sortedRowRunWith hA hP pass L hl hr G).G.scale *
          Fc.rowMagnitude Fc.firstRowTwin * Fc.colMagnitude Fc.firstColTwin ∧
      ∀ j, ι (F.coupling j) =
        transport (sortedRowRunWith hA hP pass L hl hr G).T.π (sortedRowRunWith hA hP pass L hl hr G).T.γ
          ((sortedRowRunWith hA hP pass L hl hr G).G.axis ((sortedRowRunWith hA hP pass L hl hr G).eA.symm j)) := by
  intro SL SR Fc F
  have hroots := exists_preimage_of_isOfFinOrder ι
  have r : ∀ {z : ℂ}, IsOfFinOrder z → z ∈ ι.fieldRange := fun h =>
    NormalForm.mem_range_of_isOfFinOrder hroots h
  obtain ⟨hrow, hcol, hcore, hscale, hcoup⟩ :=
    sortedComplexForm_correspondenceWith hA hP pass L hl hr G red SL SR
  refine ⟨fun x => ?_, fun y => ?_, fun a b => ?_, ?_, fun j => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hrow x
    refine ⟨h1, h2, (map_pre (r (Fc.rowPhase_root _ _ _))).trans h4, ?_⟩
    refine (map_pre (Fc.mem_range_rowMagnitude hroots _)).trans ?_
    rw [← h3]
    rfl
  · obtain ⟨h1, h2, h3, h4⟩ := hcol y
    refine ⟨h1, h2, (map_pre (r (Fc.colPhase_root _ _ _))).trans h4, ?_⟩
    refine (map_pre (Fc.mem_range_colMagnitude hroots _)).trans ?_
    rw [← h3]
    rfl
  · exact (map_pre (r (Fc.hadamard_isRootHadamard.1 a b))).trans (hcore a b)
  · refine (map_pre (Fc.mem_range_scale hroots)).trans ?_
    rw [hscale]
  · exact (map_pre (Fc.mem_range_coupling hroots j)).trans (hcoup j)

/-- **Lemma 25.6(i) with the magnitudes of `B`, bipartite.** With a row `x₀` and a column `y₀`
of least level first, the images of the magnitudes of the bipartite normal form are the images
under the map back of the magnitudes `ρ(x)` and `ρ'(y)` of `B`. -/
theorem sortedRunFormAt_magnitude (x₀ : Fin l) (hmin : rowLevel B x₀ = Magnitudes.minRowLevel B)
    (y₀ : Fin r) (hmin' : rowLevel (transposeTable B) y₀ = Magnitudes.minRowLevel (transposeTable B)) :
    (∀ x, ι ((sortedRunFormAt hA hP pass L hl hr G red x₀ y₀).rowMagnitude
        ((sortedRunFormAt hA hP pass L hl hr G red x₀ y₀).rowColour x).2.2) =
      transport (hP.backTransport hA).π (hP.backTransport hA).γ
        ((Magnitudes.magnitude B x : ℝ) : ℂ)) ∧
    ∀ y, ι ((sortedRunFormAt hA hP pass L hl hr G red x₀ y₀).colMagnitude
        ((sortedRunFormAt hA hP pass L hl hr G red x₀ y₀).colColour y).2.2) =
      transport (hP.backTransport hA).π (hP.backTransport hA).γ
        ((Magnitudes.magnitude (transposeTable B) y : ℝ) : ℂ) := by
  have hroots := exists_preimage_of_isOfFinOrder ι
  set SR := sortedRowRunWith hA hP pass L hl hr G
  set SC := sortedColRunWith hA hP pass L hl hr G
  set Fc := sortedComplexFormWith hA hP pass L hl hr G red (SR.shoreFormAt x₀) (SC.shoreFormAt y₀)
  refine ⟨fun x => ?_, fun y => ?_⟩
  · refine (map_pre (Fc.mem_range_rowMagnitude hroots _)).trans
      (Eq.trans ?_ (SR.μ_div_μ_min (sortedRowRunWith_norm hA hP pass L hl hr G) x₀ hmin x))
    exact congrArg₂ (· / ·) ((SR.shoreFormAt x₀).magnitude_colour x) (SR.shoreFormAt_magnitude x₀)
  · refine (map_pre (Fc.mem_range_colMagnitude hroots _)).trans
      (Eq.trans ?_ (SC.μ_div_μ_min (sortedColRunWith_norm hA hP pass L hl hr G) y₀ hmin' y))
    exact congrArg₂ (· / ·) ((SC.shoreFormAt y₀).magnitude_colour y) (SC.shoreFormAt_magnitude y₀)

end BackQbarWith

section BackQbar

variable {l r : ℕ} {A : Fin l → Fin r → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
  (R : Run fun x y => ι (A x y)) (pass : ProfileLaws R.B) (hl : 0 < l) (hr : 0 < r)
  (G : GridPresentation R.lift.table) (red : G.Reduced)

/-- **The bipartite normal form of a passing run over the algebraic numbers has
the data of the presentation**, read through the embedding `ι`: the colours,
bit vectors and indices of each side are those of `sortedComplexForm`; the
images of the phases are the phases of the chosen copies; the image of the
Hadamard factor is the core of the presentation; the images of the couplings
are the images under the map back of the couplings of the presentation; the
images of the magnitudes of each side are those of the complex form divided by
its first magnitude, and the image of the scalar is the scalar of the complex
form times the first magnitude of each side. -/
theorem sortedRunForm_correspondence :
    let SL := Classical.choice (sortedRowRun hA R pass hl hr G).nonempty_shoreForm
    let SR := Classical.choice (sortedColRun hA R pass hl hr G).nonempty_shoreForm
    let Fc := sortedComplexForm hA R pass hl hr G red SL SR
    let F := sortedRunForm hA R pass hl hr G red
    (∀ x, (F.rowColour x).1 = (sortedRowRun hA R pass hl hr G).word x ∧
        (F.rowColour x).2.1 = (sortedRowRun hA R pass hl hr G).index x ∧
        ι (F.rowPhase (F.rowColour x).1 (F.rowColour x).2.1 (F.rowColour x).2.2) =
          (sortedRowRun hA R pass hl hr G).θ x ∧
        ι (F.rowMagnitude (F.rowColour x).2.2) =
          (sortedRowRun hA R pass hl hr G).μ x / Fc.rowMagnitude Fc.firstRowTwin) ∧
      (∀ y, (F.colColour y).1 = (sortedColRun hA R pass hl hr G).word y ∧
        (F.colColour y).2.1 = (sortedColRun hA R pass hl hr G).index y ∧
        ι (F.colPhase (F.colColour y).1 (F.colColour y).2.1 (F.colColour y).2.2) =
          (sortedColRun hA R pass hl hr G).θ y ∧
        ι (F.colMagnitude (F.colColour y).2.2) =
          (sortedColRun hA R pass hl hr G).μ y / Fc.colMagnitude Fc.firstColTwin) ∧
      (∀ a b, ι (F.hadamard a b) =
        (sortedRowRun hA R pass hl hr G).G.core ((sortedRowRun hA R pass hl hr G).eC.symm a)
          ((sortedRowRun hA R pass hl hr G).eC.symm b)) ∧
      ι F.scale =
        transport (sortedRowRun hA R pass hl hr G).T.π (sortedRowRun hA R pass hl hr G).T.γ
          (sortedRowRun hA R pass hl hr G).G.scale *
          Fc.rowMagnitude Fc.firstRowTwin * Fc.colMagnitude Fc.firstColTwin ∧
      ∀ j, ι (F.coupling j) =
        transport (sortedRowRun hA R pass hl hr G).T.π (sortedRowRun hA R pass hl hr G).T.γ
          ((sortedRowRun hA R pass hl hr G).G.axis ((sortedRowRun hA R pass hl hr G).eA.symm j)) :=
  sortedRunForm_correspondenceWith hA R.purification pass R.lift.toCopyLift hl hr G red

end BackQbar

section WithoutMagnitudesQbar

open SymPlGH.Paper.Magnitudes

variable {l r : ℕ} {A : Fin l → Fin r → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
  {B : Fin l → Fin r → ℂ} (hP : IsPurification (fun x y => ι (A x y)) B) (pass : ProfileLaws B)
  (hl : 0 < l) (hr : 0 < r) (ν ν' : ℝ → ℕ) (adm : Admissible B ν)
  (adm' : Admissible (transposeTable B) ν') (G : GridPresentation (withoutMagnitudes B ν ν'))
  (red : G.Reduced)

/-- **Lemma 25.6(i), the magnitudes and the scalar, bipartite.** For admissible multiplicities
`n_ρ`, `n'_ρ'` and a reduced presentation of the block without magnitudes
`withoutMagnitudes B n n'`, the bipartite normal form `sortedRunFormWithoutMagnitudes` of `A`
has as magnitudes the images under the map back of the magnitudes `ρ(x)`, `ρ'(y)` of `B`, and
as scalar the image of the scalar of the presentation. Its colours, bit vectors, indices,
phases, Hadamard factor and couplings are those of the presentation
(`sortedComplexForm_correspondenceWith`). -/
theorem sortedRunFormWithoutMagnitudes_correspondence :
    (∀ x, ι ((sortedRunFormWithoutMagnitudes hA hP pass hl hr ν ν' adm adm' G red).rowMagnitude
        ((sortedRunFormWithoutMagnitudes hA hP pass hl hr ν ν' adm adm' G red).rowColour x).2.2) =
      transport (hP.backTransport hA).π (hP.backTransport hA).γ ((magnitude B x : ℝ) : ℂ)) ∧
    (∀ y, ι ((sortedRunFormWithoutMagnitudes hA hP pass hl hr ν ν' adm adm' G red).colMagnitude
        ((sortedRunFormWithoutMagnitudes hA hP pass hl hr ν ν' adm adm' G red).colColour y).2.2) =
      transport (hP.backTransport hA).π (hP.backTransport hA).γ
        ((magnitude (transposeTable B) y : ℝ) : ℂ)) ∧
      ι (sortedRunFormWithoutMagnitudes hA hP pass hl hr ν ν' adm adm' G red).scale =
        transport (hP.backTransport hA).π (hP.backTransport hA).γ G.scale := by
  have live' : ∀ y x, transposeTable B y x ≠ 0 := fun y x => hP.1 x y
  obtain ⟨hm, hm'⟩ := sortedRunFormAt_magnitude hA hP pass _ hl hr _ _ (minRow B hl)
    (rowLevel_minRow hl) (minRow (transposeTable B) hr) (rowLevel_minRow hr)
  refine ⟨hm, hm', ?_⟩
  have hroots := exists_preimage_of_isOfFinOrder ι
  set L := CopyLift.withoutMagnitudes hl hr hP.1 ν ν' adm adm'
  set G' := presentationOfEq (CopyLift.withoutMagnitudes_table hl hr hP.1 ν ν' adm adm').symm G
  set SR := sortedRowRunWith hA hP pass L hl hr G'
  set SC := sortedColRunWith hA hP pass L hl hr G'
  set x₀ := minRow B hl
  set y₀ := minRow (transposeTable B) hr
  set Fc := sortedComplexFormWith hA hP pass L hl hr G' (presentationOfEq_reduced _ red)
    (SR.shoreFormAt x₀) (SC.shoreFormAt y₀)
  change ι (Fc.pull hroots ι.injective).scale = transport SR.T.π SR.T.γ G.scale
  have e1 : ι (Fc.pull hroots ι.injective).scale =
      Fc.scale * Fc.rowMagnitude Fc.firstRowTwin * Fc.colMagnitude Fc.firstColTwin :=
    map_pre (Fc.mem_range_scale hroots)
  have e2 : Fc.rowMagnitude Fc.firstRowTwin = SR.μ x₀ := SR.shoreFormAt_magnitude x₀
  have e2' : Fc.colMagnitude Fc.firstColTwin = SC.μ y₀ := SC.shoreFormAt_magnitude y₀
  have e3 : Fc.scale = transport SR.T.π SR.T.γ SR.G.scale := rfl
  have ht0 : L.t x₀ = 1 := by
    change (magnitude B x₀)⁻¹ = 1
    rw [magnitude_minRow hl hr hP.1, inv_one]
  have ht0' : L.t' y₀ = 1 := by
    change (magnitude (transposeTable B) y₀)⁻¹ = 1
    rw [magnitude_minRow hr hl live', inv_one]
  have hw0 : SR.w x₀ = (((L.t (refColour hl))⁻¹ : ℝ) : ℂ) := by
    change ((L.t x₀ / L.t (refColour hl) : ℝ) : ℂ) = _
    rw [ht0, one_div]
  have hw0' : SC.w y₀ = (((L.t' (refColumn hr))⁻¹ : ℝ) : ℂ) := by
    change ((L.t' y₀ / L.t' (refColumn hr) : ℝ) : ℂ) = _
    rw [ht0', one_div]
  have hG' : G'.scale = G.scale := presentationOfEq_scale _ _
  have hsc : SR.G.scale = SR.w x₀ * SC.w y₀ * G.scale := by
    change ((((L.t (refColour hl) * L.t' (refColumn hr) : ℝ) : ℂ))⁻¹) * G'.scale = _
    rw [hw0, hw0', hG']
    push_cast
    ring
  have hP0 := SR.w_purified x₀
  have hP0' : IsPurified SR.T.π (SC.w y₀) := SC.w_purified y₀
  have hS : IsPurified SR.T.π SR.G.scale := SR.isPurified_scale' (fun y => SC.w_purified y)
  have hne0 : SR.w x₀ * SC.w y₀ ≠ 0 := mul_ne_zero (SR.w_ne_zero x₀) (SC.w_ne_zero y₀)
  have hg : IsPurified SR.T.π G.scale := by
    have h := isPurified_div SR.T.π hS (isPurified_mul SR.T.π hP0 hP0')
    rwa [hsc, mul_div_cancel_left₀ _ hne0] at h
  have hne := transport_ne_zero (γ := SR.T.γ) SR.T.injective SR.T.positive hP0
  have hne' := transport_ne_zero (γ := SR.T.γ) SR.T.injective SR.T.positive hP0'
  rw [e1, e2, e2', e3, hsc, transport_mul SR.T.injective SR.T.positive
    (isPurified_mul SR.T.π hP0 hP0') hg, transport_mul SR.T.injective SR.T.positive hP0 hP0']
  change _ * (transport SR.T.π SR.T.γ (SR.w x₀))⁻¹ * (transport SR.T.π SR.T.γ (SC.w y₀))⁻¹ = _
  field_simp

end WithoutMagnitudesQbar

/-! ### Forward to the purification -/

namespace BipartiteNormalForm

open SymPlGH.Paper.Procedure

variable {l r : ℕ} {A B : Fin l → Fin r → ℂ} (F : BipartiteNormalForm A) (hA : ∀ x y, A x y ≠ 0)
  (hP : IsPurification A B)

/-- **The bipartite form carried forward to the purification, field by
field.** It has the colours of both sides (hence the bit vectors, indices and
twin numbers) and the Hadamard factor of `F`; its magnitudes are positive
rationals, two of them on one side equal exactly when the corresponding
magnitudes of `F` are; its phases are those of `F` times roots of unity that
depend only on the magnitude of the twin. The block without magnitudes of the
purification has a bipartite normal form with the same colours and Hadamard
factor in which every magnitude is one. -/
theorem forwardForm_correspondence :
    (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowColour = F.rowColour ∧
      (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colColour = F.colColour ∧
      (F.forwardForm hA hP.1 hP.2.1 hP.2.2).hadamard = F.hadamard ∧
      (∀ k, ∃ c : ℚ, 0 < c ∧ (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowMagnitude k = c) ∧
      (∀ k, ∃ c : ℚ, 0 < c ∧ (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colMagnitude k = c) ∧
      (∀ k l, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowMagnitude k =
          (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowMagnitude l ↔
        F.rowMagnitude k = F.rowMagnitude l) ∧
      (∀ k l, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colMagnitude k =
          (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colMagnitude l ↔
        F.colMagnitude k = F.colMagnitude l) ∧
      (∃ τ : Fin F.rowTwins → ℂ, (∀ k, IsOfFinOrder (τ k)) ∧
        (∀ k l, F.rowMagnitude k = F.rowMagnitude l → τ k = τ l) ∧
        ∀ s a k, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowPhase s a k = τ k * F.rowPhase s a k) ∧
      (∃ τ : Fin F.colTwins → ℂ, (∀ k, IsOfFinOrder (τ k)) ∧
        (∀ k l, F.colMagnitude k = F.colMagnitude l → τ k = τ l) ∧
        ∀ s a k, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colPhase s a k = τ k * F.colPhase s a k) ∧
      (F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitForm.rowColour = F.rowColour ∧
      (F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitForm.colColour = F.colColour ∧
      (F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitForm.hadamard = F.hadamard ∧
      (∀ k, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitForm.rowMagnitude k = 1) ∧
      ∀ k, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitForm.colMagnitude k = 1 :=
  ⟨rfl, rfl, rfl, fun k => ⟨_, (F.forwardForm_rowMagnitude hA hP.1 hP.2.1 hP.2.2 k).1, rfl⟩,
    fun k => ⟨_, (F.forwardForm_colMagnitude hA hP.1 hP.2.1 hP.2.2 k).1, rfl⟩,
    fun k l => (purRat_eq_iff _ (F.transferForm hA hP.1 hP.2.2).rowMagnitude_reduced k l).trans
      (F.purRowTransfer_pattern hA hP.1 hP.2.2 k l),
    fun k l => (purRat_eq_iff _ (F.transferForm hA hP.1 hP.2.2).colMagnitude_reduced k l).trans
      (F.purColTransfer_pattern hA hP.1 hP.2.2 k l),
    ⟨_, F.fwdRowRoot_torsion hA hP.1 hP.2.1 hP.2.2,
      fun _ _ e => F.fwdRowRoot_eq_of_rowMagnitude_eq hA hP.1 hP.2.1 hP.2.2 e, fun _ _ _ => rfl⟩,
    ⟨_, F.fwdColRoot_torsion hA hP.1 hP.2.1 hP.2.2,
      fun _ _ e => F.fwdColRoot_eq_of_colMagnitude_eq hA hP.1 hP.2.1 hP.2.2 e, fun _ _ _ => rfl⟩,
    rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

include hA hP in
/-- **Carrying a bipartite normal form forward to the purification.** If a
rectangular block `A` has a bipartite normal form `F` and `B` is a
purification of `A`, then `B` has a bipartite normal form with positive
rational magnitudes and the same colours, bit vectors, indices, twin numbers
and Hadamard factor as `F`; and the matrix obtained from `B` by dividing each
entry by the magnitudes of its row and its column has a bipartite normal form
of the same shape in which every magnitude is one. -/
theorem carryForward :
    ∃ F' : BipartiteNormalForm B, F.SameShape F' ∧
      (∀ k, ∃ c : ℚ, 0 < c ∧ F'.rowMagnitude k = c) ∧
      (∀ k, ∃ c : ℚ, 0 < c ∧ F'.colMagnitude k = c) ∧
      ∃ F'' : BipartiteNormalForm F'.unitTable, F.SameShape F'' ∧
        (∀ k, F''.rowMagnitude k = 1) ∧ ∀ k, F''.colMagnitude k = 1 :=
  ⟨F.forwardForm hA hP.1 hP.2.1 hP.2.2, ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
    fun k => ⟨_, (F.forwardForm_rowMagnitude hA hP.1 hP.2.1 hP.2.2 k).1, rfl⟩,
    fun k => ⟨_, (F.forwardForm_colMagnitude hA hP.1 hP.2.1 hP.2.2 k).1, rfl⟩,
    (F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitForm,
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

end BipartiteNormalForm

end SymPlGH.Paper
