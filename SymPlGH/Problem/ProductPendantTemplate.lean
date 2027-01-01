module

public import SymPlGH.Problem.PackedRootedPendants
public import SymPlGH.Problem.ProductPendantNumbered
public import SymPlGH.Problem.ProductWordMenu

/-!
# Legal single-mark templates for a product word

The exact entry period is a multiple of each degree modulus.
Each private clone uses one individual mark, and each middle
vertex uses the unit mark on its declared shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ProductPendant

open PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped BigOperators Classical

/-- Data for both shore orientations of a periodic Hadamard core,
including literal grade-zero unit labels. -/
structure Resources {q : ℕ} (P : Presentation q q) (R : ResiduePalette P) where
  period : ℕ
  positive : 0 < period
  periodic : ∀ i j, P.block i j ^ period = 1
  gradeDivides : ∀ side, R.shoreOrder side ∣ period
  unit : (side : Bool) → ShoreMark P side
  unitGrade : ∀ side, R.shoreGrade side (unit side) = 0
  unitValue : ∀ side (x : Colour q q side), shoreMarkValue P side (unit side) x = 1
  gram : ∀ side (i j : Fin q),
    (∑ u, P.field.complexEmbedding (shoreBlock P.block side i u) *
      star (P.field.complexEmbedding (shoreBlock P.block side j u))) =
      if i = j then (q : ℂ) else 0

namespace Resources

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (Z : Resources P R)

theorem grade_lt (side : Bool) (mark : ShoreMark P side) :
    R.shoreGrade side mark < R.shoreOrder side := by
  cases side
  · exact R.leftGrade_lt mark
  · exact R.rightGrade_lt mark

/-- The transfer multiplicity of a shore mark, determined by its grade and the shore order. -/
def multiplicity (side : Bool) (mark : ShoreMark P side) : ℕ :=
  transferMultiplicity (R.shoreOrder side) (R.shoreGrade side mark)

/-- The multiplicity of a shore mark is at most the period. -/
theorem multiplicity_le (side : Bool) (mark : ShoreMark P side) :
    multiplicity (R := R) side mark ≤ Z.period := by
  have bound := Nat.le_of_dvd Z.positive (Z.gradeDivides side)
  unfold multiplicity transferMultiplicity
  omega

/-- The rooted bipartite macro of a single shore mark. -/
def markCode (side : Bool) (mark : ShoreMark P side) : RootedBipartiteMacro 1 2 (2*Z.period) :=
  rooted Z.positive (Z.multiplicity_le side mark)

/-- Each mark graph vertex has the site degree of its multiplicity. -/
theorem markGraph_degree (side : Bool) (mark : ShoreMark P side) (v : PUnit ⊕ (Fin 1 ⊕ Fin 2)) :
    (VariableRootedBipartiteMacro.oriented ⟨2*Z.period,Z.markCode side mark⟩ side).degree v =
      siteDegree Z.period (multiplicity (R := R) side mark) v := by
  cases side
  · exact (rooted_degrees Z.positive (Z.multiplicity_le false mark) v).1
  · exact (rooted_degrees Z.positive (Z.multiplicity_le true mark) v).2

theorem markGraph_plane (side : Bool) (mark : ShoreMark P side) :
    (VariableRootedBipartiteMacro.oriented ⟨2*Z.period,Z.markCode side mark⟩ side).Planar := by
  cases side
  · exact macro_leftPlanar Z.positive (Z.multiplicity_le false mark)
  · exact macro_rightPlanar Z.positive (Z.multiplicity_le true mark)

variable {width : ℕ} (side : Bool) (first : ShoreMark P side)
  (tail : Fin width → ShoreMark P side)

/-- The concrete marked template with all fields already written. -/
def wordTemplate : MarkedRootedMacro R side width (width*2) where
  code := ⟨width*(2*Z.period), packed (fun i => Z.markCode side (tail i))⟩
  rootMarks := [first]
  sameMarks i := [tail i]
  oppositeMarks _ := [Z.unit (!side)]
  plane := packed_planar _ side (fun i => Z.markGraph_plane side (tail i))
  sameLegal := by
    intro i
    change EffectiveProduct.markGrade R side [tail i] % R.shoreOrder side =
      (packedGraph (fun i => Z.markCode side (tail i)) side).degree
        (.inr (privateNumbering ⟨i,.inl 0⟩)) % R.shoreOrder side
    rw [packed_degree_private]
    change _ = (VariableRootedBipartiteMacro.oriented ⟨2*Z.period,Z.markCode side (tail i)⟩ side).degree
      (.inr (.inl 0)) % R.shoreOrder side
    rw [Z.markGraph_degree]
    have laws := markedHadamardPendant_degrees (grade_lt (R := R) side (tail i)) Z.positive (Z.gradeDivides side)
    exact (Nat.mod_eq_of_lt (grade_lt (R := R) side (tail i))).trans laws.2.1.symm
  oppositeLegal := by
    intro j
    obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    change EffectiveProduct.markGrade R (!side) [Z.unit (!side)] % R.shoreOrder (!side) =
      (packedGraph (fun i => Z.markCode side (tail i)) side).degree
        (.inr (privateNumbering ⟨i,.inr k⟩)) % R.shoreOrder (!side)
    rw [packed_degree_private]
    change _ = (VariableRootedBipartiteMacro.oriented ⟨2*Z.period,Z.markCode side (tail i)⟩ side).degree
      (.inr (.inr k)) % R.shoreOrder (!side)
    rw [Z.markGraph_degree]
    simp only [EffectiveProduct.markGrade, List.map_singleton, List.sum_singleton, siteDegree,
      Z.unitGrade, Nat.zero_mod, Nat.mod_eq_zero_of_dvd (Z.gradeDivides (!side))]

/-- The root clause uses only the grade of the original product label
and the old degree. -/
theorem wordTemplate_legalAt (degree : ℕ)
    (legal : (R.shoreGrade side first + ∑ i, R.shoreGrade side (tail i)) % R.shoreOrder side =
      degree % R.shoreOrder side) : (Z.wordTemplate side first tail).LegalAt degree := by
  unfold MarkedRootedMacro.LegalAt
  change R.shoreGrade side first % R.shoreOrder side = (degree +
    (packedGraph (fun i => Z.markCode side (tail i)) side).degree (.inl PUnit.unit)) % R.shoreOrder side
  rw [packed_degree_root]
  have rootDegree (i : Fin width) :
      (localGraph (fun i => Z.markCode side (tail i)) side i).degree (.inl PUnit.unit) =
        1 + multiplicity (R := R) side (tail i) :=
    Z.markGraph_degree side (tail i) (.inl PUnit.unit)
  simp only [rootDegree]
  rw [Nat.mod_eq_of_lt (grade_lt (R := R) side first)]
  let grades := List.ofFn (fun i => R.shoreGrade side (tail i))
  symm
  simpa only [grades, List.map_ofFn, List.sum_ofFn, Function.comp_apply, multiplicity] using
    markedHadamardPendents_rootGrade (grade_lt (R := R) side first) grades (by
      intro grade mem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      exact grade_lt (R := R) side (tail i)) (by simpa only [grades, List.sum_ofFn] using legal)

end Resources
end SymPlGH.TwoSorted.ProductPendant
