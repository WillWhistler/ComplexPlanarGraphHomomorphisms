module

public import SymPlGH.Problem.Dressed.DressedRationalGridGram
public import SymPlGH.Problem.Dressed.DressedGridComponentMoments

/-!
# Common characters on the original physical shores

Use the rational dressed Grams to derive the moment laws in the
unchanged component and grid numberings of the original block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Boolean (Cube character tensor)
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarComplexPhase)
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}
variable {G : D.DressedCoreGridFrame} (T : G.PhysicalGridTensor)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- The physical fibres are uniform and the original gauge moments
on a shore have one grid character at every degree. -/
theorem PhysicalGridTensor.exists_uniformShoreGridMoments
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (side : Bool) :
    ∃ (width : ℕ) (coord : Dom (crossCapRoot side) ≃ Fin G.count × (Fin width × Cube G.dimension)),
      0 < width ∧ (∀ x, ((coord x).1,(coord x).2.2) = G.shoreCoordinate side x) ∧
      ∀ n : ℕ, ∃ h : Cube G.dimension, ∀ a s,
        gridComponentMoment coord (T.shoreMomentGauge side) n a s =
          gridComponentMoment coord (T.shoreMomentGauge side) n a (fun _ => false) *
            (character h s : ℂ) := by
  obtain ⟨N,C,σ,κ,relations,gridRelations,σLive,param,gridRead,allGrams⟩ :=
    T.exists_strictDressing reduced zeroFree notHard
  obtain ⟨width,positive,fibres⟩ := G.exists_shoreGridWidth reduced zeroFree notHard side
  let coord := G.shorePhysicalCoordinates side width fibres
  have pair (x : Dom (crossCapRoot side)) : ((coord x).1,(coord x).2.2) = G.shoreCoordinate side x :=
    G.shorePhysicalCoordinates_read side width fibres x
  have component (x : Dom (crossCapRoot side)) : (coord x).1 = (G.shoreCoordinate side x).1 :=
    congrArg Prod.fst (pair x)
  have site (x : Dom (crossCapRoot side)) : (coord x).2.2 = (G.shoreCoordinate side x).2 :=
    congrArg Prod.snd (pair x)
  let left (x : Dom 0) := (G.leftCoordinate x).2
  let right (x : Dom 1) := (G.rightCoordinate x).2
  have readSite (x : Dom (crossCapRoot side)) : (coord x).2.2 = gridShoreSite left right side x := by
    rw [site]
    cases side <;> rfl
  have twins (x y : Dom (crossCapRoot side)) : D.NativeTwins (crossCapRoot side) x y ↔
      (coord x).1 = (coord y).1 ∧ (coord x).2.2 = (coord y).2.2 := by
    rw [G.shoreCoordinate_same_class,← pair x,← pair y,Prod.mk.injEq]
  let _ : Nonempty (Fin G.count) := ⟨(G.leftCoordinate (Classical.choice (inferInstance : Nonempty (Dom 0)))).1⟩
  have leftOnto : Function.Surjective left := fun s =>
    (G.leftCoordinate_surjective reduced (Classical.choice inferInstance,s)).imp
      (fun _ eq => congrArg Prod.snd eq)
  have rightOnto : Function.Surjective right := fun s =>
    (G.rightCoordinate_surjective reduced (Classical.choice inferInstance,s)).imp
      (fun _ eq => congrArg Prod.snd eq)
  have regular (i : Fin G.dimension) : (κ i : ℂ) ^ 2 ≠ 1 := by
    apply sq_ne_one_iff.mpr
    constructor
    · intro eq
      apply (param i).2
      exact Complex.ofReal_injective (eq.trans Complex.ofReal_one.symm)
    · intro eq
      have real : κ i = -1 := Complex.ofReal_injective (eq.trans (by simp))
      linarith [(param i).1]
  obtain ⟨diagonal,diagPositive,gram⟩ := allGrams side
  let ρ (i : Fin G.dimension) := cubeGramParameter (κ i)
  have strict (i : Fin G.dimension) : 0 < ρ i ∧ ρ i < 1 :=
    cubeGramParameter_strict (param i).1 (param i).2
  refine ⟨width,coord,positive,pair,?_⟩
  apply D.exists_uniformDressedGridMoments_of_strictChart N C relations gridRelations reduced zeroFree notHard
    left right leftOnto rightOnto (fun i => (κ i : ℂ)) regular σ σLive gridRead side coord positive
    readSite twins (T.shoreMomentGauge side) (T.shoreMomentGauge_unit side)
    (fun x y => by
      rw [component x,component y]
      by_cases same : (G.shoreCoordinate side x).1 = (G.shoreCoordinate side y).1 <;>
        simpa [same] using (gram x y).2) diagonal diagPositive ρ strict
  intro x y
  rw [component x,component y,site x,site y]
  by_cases same : (G.shoreCoordinate side x).1 = (G.shoreCoordinate side y).1 <;>
    simpa [same] using (gram x y).1

end SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame
