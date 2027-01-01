module

public import SymPlGH.Statement.GHDefs
public import PlanarHom.PlanarGraphCode

/-!
# The public GH graph and the copied PlanarHom graph

Both codes store a unary vertex count and one occurrence for each edge. The
comparison preserves validity, topological planarity and the exact partition
sum, including loops, parallel edges and isolated vertices. It makes no
runtime claim about converting the two distinct public encodings.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarCounting.Statement

/-- A public graph code as a PlanarHom graph code. -/
def GraphCode.toPlanarHomCode (g : GraphCode) :
    PlanarHom.Complexity.GraphCode :=
  ⟨g.vertices, g.edges⟩

/-- A PlanarHom graph code as a public graph code. -/
def GraphCode.ofPlanarHomCode (g : PlanarHom.Complexity.GraphCode) :
    GraphCode :=
  ⟨g.vertices, g.edges⟩

/-- Converting a graph code to and from the comparison format returns the original code. -/
@[simp] theorem GraphCode.to_ofPlanarHomCode
    (g : PlanarHom.Complexity.GraphCode) :
    (GraphCode.ofPlanarHomCode g).toPlanarHomCode = g := by
  cases g
  rfl

/-- Converting a graph code to a planar homomorphism code and back gives it back. -/
@[simp] theorem GraphCode.of_toPlanarHomCode (g : GraphCode) :
    GraphCode.ofPlanarHomCode g.toPlanarHomCode = g := by
  cases g
  rfl

/-- A graph code is valid exactly when its PlanarHom code is. -/
theorem GraphCode.toPlanarHomCode_valid_iff (g : GraphCode) :
    g.toPlanarHomCode.Valid ↔ g.Valid := by
  constructor
  · intro h i
    exact h (g.edges.get i) (List.get_mem _ _)
  · intro h e he
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp he
    subst e
    exact h i

/-- The planar homomorphism code of a valid graph code is valid. -/
theorem GraphCode.to_planar_hom_valid (g : GraphCode) (h : g.Valid) :
    g.toPlanarHomCode.Valid :=
  (g.toPlanarHomCode_valid_iff).mpr h

private def toPlanarHomDrawing (g : GraphCode) (h : g.Valid)
    (d : PlaneDrawing (g.toGraph h)) :
    PlanarHom.MultiGraph.PlaneDrawing
      (g.toPlanarHomCode.toMultiGraph (g.to_planar_hom_valid h)) where
  point := d.point
  point_injective := d.point_injective
  curve := d.curve
  curve_zero := by
    intro e
    simpa [GraphCode.toGraph, GraphCode.toPlanarHomCode,
      PlanarHom.Complexity.GraphCode.toMultiGraph] using d.curve_zero e
  curve_one := by
    intro e
    simpa [GraphCode.toGraph, GraphCode.toPlanarHomCode,
      PlanarHom.Complexity.GraphCode.toMultiGraph] using d.curve_one e
  interior_injective := d.interior_injective
  interior_avoids := d.interior_avoids

private def fromPlanarHomDrawing (g : GraphCode) (h : g.Valid)
    (d : PlanarHom.MultiGraph.PlaneDrawing
      (g.toPlanarHomCode.toMultiGraph (g.to_planar_hom_valid h))) :
    PlaneDrawing (g.toGraph h) where
  point := d.point
  point_injective := d.point_injective
  curve := d.curve
  curve_zero := by
    intro e
    simpa [GraphCode.toGraph, GraphCode.toPlanarHomCode,
      PlanarHom.Complexity.GraphCode.toMultiGraph] using d.curve_zero e
  curve_one := by
    intro e
    simpa [GraphCode.toGraph, GraphCode.toPlanarHomCode,
      PlanarHom.Complexity.GraphCode.toMultiGraph] using d.curve_one e
  interior_injective := d.interior_injective
  interior_avoids := d.interior_avoids

/-- A valid graph code is plane exactly when its PlanarHom multigraph is planar. -/
theorem GraphCode.isPlane_iff_planarHom (g : GraphCode)
    (h : g.Valid) :
    (g.toGraph h).IsPlane ↔
      (g.toPlanarHomCode.toMultiGraph (g.to_planar_hom_valid h)).Planar := by
  constructor
  · rintro ⟨d⟩
    exact ⟨toPlanarHomDrawing g h d⟩
  · rintro ⟨d⟩
    exact ⟨fromPlanarHomDrawing g h d⟩

/-- The planar homomorphism code is planar valid exactly when the graph code is valid and planar. -/
theorem GraphCode.toPlanarHomCode_planarValid_iff (g : GraphCode) :
    g.toPlanarHomCode.PlanarValid ↔
      ∃ h : g.Valid, (g.toGraph h).IsPlane := by
  constructor
  · rintro ⟨hh, hp⟩
    let h : g.Valid := (g.toPlanarHomCode_valid_iff).mp hh
    refine ⟨h, (g.isPlane_iff_planarHom h).mpr ?_⟩
    simpa using hp
  · rintro ⟨h, hp⟩
    exact ⟨g.to_planar_hom_valid h, (g.isPlane_iff_planarHom h).mp hp⟩

/-- The planar homomorphism code of a plane graph input is planar valid. -/
theorem PlaneGraphInput.to_planar_hom_planar_valid
    (input : PlaneGraphInput) :
    input.val.toPlanarHomCode.PlanarValid := by
  exact (input.val.toPlanarHomCode_planarValid_iff).mpr input.property

/-- A planar valid PlanarHom graph code as a public plane graph input. -/
def PlaneGraphInput.ofPlanarHomPlanarValid
    (g : PlanarHom.Complexity.GraphCode) (h : g.PlanarValid) :
    PlaneGraphInput :=
  ⟨GraphCode.ofPlanarHomCode g,
    ((GraphCode.ofPlanarHomCode g).toPlanarHomCode_planarValid_iff).mp
      (by simpa using h)⟩

/-- The plane graph input built from a planar valid code has that code. -/
@[simp] theorem PlaneGraphInput.ofPlanarHomPlanarValid_code
    (g : PlanarHom.Complexity.GraphCode) (h : g.PlanarValid) :
    (PlaneGraphInput.ofPlanarHomPlanarValid g h).val.toPlanarHomCode = g :=
  GraphCode.to_ofPlanarHomCode g

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

private theorem univ_eq_univ_of_fintype {α : Type}
    (F₁ F₂ : Fintype α) :
    @Finset.univ α F₁ = @Finset.univ α F₂ := by
  apply Finset.ext
  intro x
  exact iff_of_true (@Finset.mem_univ α F₁ x) (@Finset.mem_univ α F₂ x)

/-- The new public GH oracle has exactly the copied graph-homomorphism
source's unweighted value for the same matrix and edge occurrences. -/
theorem value_eq_planarHom {q : ℕ} (P : Presentation q)
    (input : PlaneGraphInput) :
    value P input =
      PlanarHom.Complexity.GraphCode.evaluate
        input.val.toPlanarHomCode
        (input.val.to_planar_hom_valid (Classical.choose input.property))
        P.interaction.table (fun _ => 1) := by
  classical
  unfold value PlanarHom.Complexity.GraphCode.evaluate
    PlanarHom.MultiGraph.partition PlanarHom.MultiGraph.assignmentWeight
  simp only [Finset.prod_const_one, one_mul]
  apply Finset.sum_congr (univ_eq_univ_of_fintype _ _)
  intro σ _
  apply Finset.prod_congr rfl
  intro e _
  rfl

end SymPlGH.GHStatement
