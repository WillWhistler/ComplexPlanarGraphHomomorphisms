module

public import SymPlGH.Problem.TwoSorted.TwoSortedUnaryMacro
public import SymPlGH.Problem.Rooted.RootedIsolateExtension

/-!
# Fixed private block sizes for a finite macro table

An enlarged template has empty words at its added isolated vertices.
These sites preserve the grade law and give one known power of the
colour count on each shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.RootedGraph PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {side : Bool} {same opposite : ℕ}

namespace MarkedRootedMacro

variable (M : MarkedRootedMacro R side same opposite) (extraSame extraOpposite : ℕ)

def paddedSites :
    (Fin same ⊕ Fin opposite) ⊕ (Fin extraSame ⊕ Fin extraOpposite) ≃
      Fin (same+extraSame) ⊕ Fin (opposite+extraOpposite) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)

/-- The macro code padded with extra private vertices on both sides. -/
def paddedCode : VariableRootedBipartiteMacro (same+extraSame) (opposite+extraOpposite) :=
  ⟨M.code.1,
    ⟨fun e => (M.code.2.sameEnd e).map (Fin.castAdd extraSame),
      fun e => Fin.castAdd extraOpposite (M.code.2.oppositeEnd e)⟩⟩

def paddedIncidence :
    IncidenceEquiv ((M.code.oriented side).addIsolated (Z := Fin extraSame ⊕ Fin extraOpposite))
      ((M.paddedCode extraSame extraOpposite).oriented side) where
  vertex := (Equiv.refl _).sumCongr (paddedSites extraSame extraOpposite)
  edge := Equiv.refl _
  src_eq := by
    intro e
    change ((M.paddedCode extraSame extraOpposite).oriented side).src e = _
    cases side
    · cases h : M.code.2.sameEnd e <;>
        simp [VariableRootedBipartiteMacro.oriented,RootedBipartiteMacro.toLeftRootedGraph,
          paddedCode,RootedGraph.addIsolated,keepRootedVertex,paddedSites,Equiv.sumSumSumComm,h]
    · rfl
  dst_eq := by
    intro e
    change ((M.paddedCode extraSame extraOpposite).oriented side).dst e = _
    cases side
    · rfl
    · cases h : M.code.2.sameEnd e <;>
        simp [VariableRootedBipartiteMacro.oriented,RootedBipartiteMacro.toRightRootedGraph,
          paddedCode,RootedGraph.addIsolated,keepRootedVertex,paddedSites,Equiv.sumSumSumComm,h]

/-- Extend a private block by degree-zero sites carrying empty words. -/
def padded : MarkedRootedMacro R side (same+extraSame) (opposite+extraOpposite) where
  code := M.paddedCode extraSame extraOpposite
  rootMarks := M.rootMarks
  sameMarks := Fin.append M.sameMarks (fun _ => [])
  oppositeMarks := Fin.append M.oppositeMarks (fun _ => [])
  plane := (M.paddedIncidence extraSame extraOpposite).planar_iff.mp
    ((M.code.oriented side).addIsolated_planar M.plane)
  sameLegal := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have degree := (M.paddedIncidence extraSame extraOpposite).degree_eq (.inr (.inl (.inl i)))
      have old := (M.code.oriented side).addIsolated_degree_old
        (Z := Fin extraSame ⊕ Fin extraOpposite) (.inr (.inl i))
      change ((M.paddedCode extraSame extraOpposite).oriented side).degree
        (.inr (.inl (Fin.castAdd extraSame i))) = _ at degree
      rw [Fin.append_left,degree]
      exact (M.sameLegal i).trans (congrArg (fun n => n % R.shoreOrder side) old.symm)
    · have degree := (M.paddedIncidence extraSame extraOpposite).degree_eq (.inr (.inr (.inl i)))
      have isolated := (M.code.oriented side).addIsolated_degree_new
        (Z := Fin extraSame ⊕ Fin extraOpposite) (.inl i)
      change ((M.paddedCode extraSame extraOpposite).oriented side).degree
        (.inr (.inl (Fin.natAdd same i))) = _ at degree
      rw [Fin.append_right,degree,isolated]
      rfl
  oppositeLegal := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have degree := (M.paddedIncidence extraSame extraOpposite).degree_eq (.inr (.inl (.inr i)))
      have old := (M.code.oriented side).addIsolated_degree_old
        (Z := Fin extraSame ⊕ Fin extraOpposite) (.inr (.inr i))
      change ((M.paddedCode extraSame extraOpposite).oriented side).degree
        (.inr (.inr (Fin.castAdd extraOpposite i))) = _ at degree
      rw [Fin.append_left,degree]
      exact (M.oppositeLegal i).trans (congrArg (fun n => n % R.shoreOrder (!side)) old.symm)
    · have degree := (M.paddedIncidence extraSame extraOpposite).degree_eq (.inr (.inr (.inr i)))
      have isolated := (M.code.oriented side).addIsolated_degree_new
        (Z := Fin extraSame ⊕ Fin extraOpposite) (.inr i)
      change ((M.paddedCode extraSame extraOpposite).oriented side).degree
        (.inr (.inr (Fin.natAdd opposite i))) = _ at degree
      rw [Fin.append_right,degree,isolated]
      rfl

end MarkedRootedMacro

end SymPlGH.TwoSorted
