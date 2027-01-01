module

public import SymPlGH.Paper.NormalForm.HardnessSorted
public import SymPlGH.Paper.NormalForm.HardnessMapBipartite
public import SymPlGH.Paper.Formula.Peel
public import SymPlGH.Paper.Choices.Producers
public import SymPlGH.Paper.Statement.Lettered

/-!
# A complete bipartite block with no bipartite normal form is `#P`-hard

Theorem B, in sorted mode. Let `B` be a
zero-free rectangular block. If its problem is not `#P`-hard, the structural
reduction passes: the prime purification passes the class tests, the lift at
an admissible power is not hard, and the Grid theorem gives a presentation of
the lift, reduced by absorption. This passing run gives a bipartite normal
form of `B` over `ℂ` (`sortedComplexForm`), and pulled back along the fixed
embedding a bipartite normal form over the algebraic numbers
(`sortedRunForm`; `sortedRunFormWith` for every lift by admissible multiplicities,
`sortedRunFormWithoutMagnitudes` for the block without magnitudes). So a complete bipartite
block with no bipartite normal form
is `#P`-hard (`sorted_hard_of_not_hasBipartiteNormalForm`), also read through its
bipartite double (`bipartiteDouble_hard_of_not_hasBipartiteNormalForm`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Paper.Formula SymPlGH.Paper.Choices
open scoped BigOperators

variable {l r : ℕ}

/-- A presentation of a table carries over to an equal table, with its
reduction. -/
theorem exists_reduced_of_eq {m n : ℕ} {D D' : Fin m → Fin n → ℂ} (h : D = D')
    (G : GridPresentation D) (red : G.Reduced) : ∃ G' : GridPresentation D', G'.Reduced := by
  subst h
  exact ⟨G, red⟩

/-- **A complete bipartite block that is not `#P`-hard has a passing run**
(Theorem B, sorted mode). -/
theorem exists_passing_sortedRun_of_not_hard (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (hl : 0 < l) (hr : 0 < r) (zeroFree : ∀ i j, B i j ≠ 0)
    (notHard : ¬ IsTuringHard (EdgeProblem.sorted F B).member.2) :
    ∃ (R : Run (EdgeProblem.sorted F B).entry) (_ : M1Pass R.B)
      (G : GridPresentation R.lift.table), G.Reduced := by
  obtain ⟨B', zf, sp, toSpecial, hpur⟩ := exists_sortedPurification F B zeroFree
  have notHard' := toSpecial.not_hard notHard
  have pass := m1Pass_of_notHard rectangularRank SymPlGH.Structure.Rectangular.profileNecessity
    (.sorted F B') ⟨hl, hr⟩ zf sp notHard'
  obtain ⟨k, power⟩ := exists_liftPower (EdgeProblem.sorted F B').entry hl hr zf sp
  let I : SortedLift.Input l r := ⟨F, B', hl, hr, zf, sp, pass.2⟩
  obtain ⟨lifted, toLift, -⟩ := sortedLift_atPower I k power pass.1
  obtain ⟨G0, -⟩ := EdgeProblem.hasPresentation_of_hasGrid
    (gridStructure _ lifted (toLift.not_hard notHard'))
  let R : Run (EdgeProblem.sorted F B).entry :=
    ⟨(EdgeProblem.sorted F B').entry, hpur, Choices.SortedLift.liftData I k power⟩
  obtain ⟨G, red⟩ := exists_reduced_of_eq (Choices.SortedLift.liftData_table I k power).symm
    G0.absorb G0.absorb_reduced
  exact ⟨R, pass, G, red⟩

section FormWith

variable {A : Fin l → Fin r → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
  {B : Fin l → Fin r → ℂ} (hP : IsPurification (fun x y => ι (A x y)) B) (pass : ProfileLaws B)
  (L : CopyLift B) (hl : 0 < l) (hr : 0 < r) (G : GridPresentation L.table) (red : G.Reduced)

/-- **The bipartite normal form of a reduced presentation of a lift by admissible
multiplicities** (Lemma 25.6(i)), over the algebraic numbers, for every admissible pair of copy
maps. -/
def sortedRunFormWith : BipartiteNormalForm A :=
  (sortedComplexFormWith hA hP pass L hl hr G red
    (Classical.choice (sortedRowRunWith hA hP pass L hl hr G).nonempty_shoreForm)
    (Classical.choice (sortedColRunWith hA hP pass L hl hr G).nonempty_shoreForm)).pull
    (exists_preimage_of_isOfFinOrder ι) ι.injective

/-- **The bipartite normal form of a reduced presentation of a lift by admissible
multiplicities with the magnitudes of the row `x₀` and of the column `y₀` first**
(Lemma 25.6(i)); for a row and a column of least level its magnitudes are the images of the
magnitudes of `B` (`sortedRunFormAt_magnitude`). -/
def sortedRunFormAt (x₀ : Fin l) (y₀ : Fin r) : BipartiteNormalForm A :=
  (sortedComplexFormWith hA hP pass L hl hr G red
    ((sortedRowRunWith hA hP pass L hl hr G).shoreFormAt x₀)
    ((sortedColRunWith hA hP pass L hl hr G).shoreFormAt y₀)).pull
    (exists_preimage_of_isOfFinOrder ι) ι.injective

/-- **The bipartite normal form of a reduced presentation of the block without magnitudes**
(Lemma 25.6(i)): for admissible multiplicities `n_ρ`, `n'_ρ'` of a purification `B` satisfying
the profile laws, a reduced presentation of `withoutMagnitudes B n n'` gives a bipartite normal
form of `A` with its data, its first twins a row and a column of least level, so that its
magnitudes and scalar are the images of those of `B` and of the presentation
(`sortedRunFormWithoutMagnitudes_correspondence`). -/
def sortedRunFormWithoutMagnitudes {A : Fin l → Fin r → Qbar} {ι : Qbar →+* ℂ}
    (hA : ∀ x y, ι (A x y) ≠ 0) {B : Fin l → Fin r → ℂ}
    (hP : IsPurification (fun x y => ι (A x y)) B) (pass : ProfileLaws B) (hl : 0 < l)
    (hr : 0 < r) (ν ν' : ℝ → ℕ) (adm : Magnitudes.Admissible B ν)
    (adm' : Magnitudes.Admissible (transposeTable B) ν')
    (G : GridPresentation (Magnitudes.withoutMagnitudes B ν ν')) (red : G.Reduced) :
    BipartiteNormalForm A :=
  sortedRunFormAt hA hP pass (CopyLift.withoutMagnitudes hl hr hP.1 ν ν' adm adm') hl hr
    (presentationOfEq (CopyLift.withoutMagnitudes_table hl hr hP.1 ν ν' adm adm').symm G)
    (presentationOfEq_reduced _ red) (minRow B hl) (minRow (transposeTable B) hr)

end FormWith

section Form

variable {A : Fin l → Fin r → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
  (R : Run fun x y => ι (A x y)) (pass : ProfileLaws R.B) (hl : 0 < l) (hr : 0 < r)
  (G : GridPresentation R.lift.table) (red : G.Reduced)

/-- **The bipartite normal form of a passing two-shore run**, over the
algebraic numbers. -/
def sortedRunForm : BipartiteNormalForm A :=
  sortedRunFormWith hA R.purification pass R.lift.toCopyLift hl hr G red

end Form

/-- The complex table of a sorted edge is the image of its block over the
algebraic numbers under the fixed embedding. -/
theorem entry_sorted_eq (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) :
    (EdgeProblem.sorted F B).entry = fun x y => SymPlGH.Bridge.qbarComplexEmbedding
      (F.intoQbar (B x y)) := rfl

/-- **A complete bipartite block with no bipartite normal form is `#P`-hard**
(Theorem B, sorted mode): for a zero-free
rectangular block on two nonempty shores, if the block over the algebraic
numbers has no bipartite normal form, the sorted problem is `#P`-hard. -/
theorem sorted_hard_of_not_hasBipartiteNormalForm (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (hl : 0 < l) (hr : 0 < r) (zeroFree : ∀ i j, B i j ≠ 0)
    (h : ¬ HasBipartiteNormalForm fun x y => F.intoQbar (B x y)) :
    IsTuringHard (EdgeProblem.sorted F B).member.2 := by
  by_contra notHard
  obtain ⟨R, pass, G, red⟩ := exists_passing_sortedRun_of_not_hard F B hl hr zeroFree notHard
  have hA : ∀ x y, SymPlGH.Bridge.qbarComplexEmbedding (F.intoQbar (B x y)) ≠ 0 := fun x y =>
    (map_ne_zero _).mpr ((map_ne_zero _).mpr (zeroFree x y))
  exact h ⟨sortedRunForm (A := fun x y => F.intoQbar (B x y)) hA R pass.2 hl hr G red⟩

/-- The same, read through the bipartite double of the block. -/
theorem bipartiteDouble_hard_of_not_hasBipartiteNormalForm (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (hl : 0 < l) (hr : 0 < r) (zeroFree : ∀ i j, B i j ≠ 0)
    (h : ¬ HasBipartiteNormalForm fun x y => F.intoQbar (B x y)) :
    IsTuringHard (SymPlGH.Paper.bipartiteDouble F B) :=
  (SymPlGH.Paper.isTuringHard_member_sorted F B).1
    (sorted_hard_of_not_hasBipartiteNormalForm F B hl hr zeroFree h)

end SymPlGH.Paper
