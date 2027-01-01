module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeededQuery
public import SymPlGH.Problem.BlackFace.BlackFacePublicCheckerboard
public import SymPlGH.Problem.BlackFace.BlackFacePublicSeed
public import SymPlGH.Problem.Finite.FiniteGraphCodeDegree

/-!
# Choose a black seed on the original marked even input

The public ordinary rotation and the two-sorted marked graph
have the same incidence degrees. The checkerboard
program therefore chooses its start from the first written edge.
The original marks and residue legality pass through unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- The original marked input, with even local degree on each shore. -/
def FieldedEvenLaw (input : FieldedInput P) : Prop :=
  R.Law input ∧ ∀ v : PublicExteriorSite input.graph,
    Even (v.elim input.graph.val.leftDegree input.graph.val.rightDegree)

/-- Fielded inputs satisfying the even law. -/
abbrev FieldedEvenInput := Subtype (FieldedEvenLaw R)
/-- The bit encoding of `FieldedEvenInput R`. -/
abbrev fieldedEvenInputBits : BitEncoding (FieldedEvenInput R) :=
  BitEncoding.restrict (fieldedInputBits P) (FieldedEvenLaw R)

/-- Fielded even inputs with at least one edge. -/
abbrev FieldedEvenEdgefulInput :=
  {input : FieldedEvenInput R // 0 < input.val.graph.val.edges.length}

/-- The bit encoding of `FieldedEvenEdgefulInput R`. -/
abbrev fieldedEvenEdgefulInputBits : BitEncoding (FieldedEvenEdgefulInput R) :=
  BitEncoding.restrict (fieldedEvenInputBits R) (fun input => 0 < input.val.graph.val.edges.length)

private theorem same_graph {V E : Type} {a b : PlanarCounting.Statement.MultiGraph V E}
    (sources : a.src = b.src) (targets : a.dst = b.dst) : a = b := by
  cases a
  cases b
  cases sources
  cases targets
  rfl

/-- The degree of a site in the ordinary graph equals its degree in the two-sorted graph. -/
theorem ordinaryDegree_eq_twoSorted (input : PlaneInput) (old : PublicExteriorSite input) :
    (input.toOrdinaryInput.val.toGraph (Classical.choose input.toOrdinaryInput.property)).degree
        (finSumFinEquiv old) =
      old.elim input.val.leftDegree input.val.rightDegree := by
  let g := input.val
  let h : g.Valid := Classical.choose input.property
  have read :
      (input.toOrdinaryInput.val.toGraph (Classical.choose input.toOrdinaryInput.property)) =
        (g.numberedGraph h).relabel (Equiv.refl _) g.edgeEquiv := by
    apply same_graph
    · funext e
      obtain ⟨e,rfl⟩ := g.edgeEquiv.surjective e
      exact (g.toOrdinaryCode_src h e).trans (congrArg (g.numberedGraph h).src (g.edgeEquiv.symm_apply_apply e).symm)
    · funext e
      obtain ⟨e,rfl⟩ := g.edgeEquiv.surjective e
      exact (g.toOrdinaryCode_dst h e).trans (congrArg (g.numberedGraph h).dst (g.edgeEquiv.symm_apply_apply e).symm)
  refine (congrArg (fun G => G.degree (finSumFinEquiv old)) read).trans ?_
  refine ((g.numberedGraph h).degree_relabel (Equiv.refl _) g.edgeEquiv (finSumFinEquiv old)).trans ?_
  change ((g.toGraph h).relabel finSumFinEquiv (Equiv.refl _)).degree (finSumFinEquiv old) = _
  refine ((g.toGraph h).degree_relabel finSumFinEquiv (Equiv.refl _) (finSumFinEquiv old)).trans ?_
  have back : finSumFinEquiv.symm (finSumFinEquiv old) = old := finSumFinEquiv.symm_apply_apply old
  refine (congrArg (g.toGraph h).degree back).trans ?_
  cases old <;>
    simp [PlanarCounting.Statement.MultiGraph.degree,GraphCode.toGraph,GraphCode.leftDegree,GraphCode.rightDegree,Fin.ext_iff,g]

theorem present (input : FieldedEvenEdgefulInput R) :
    HasEdgefulCheckerboard P input.val.val := by
  refine ⟨?_,input.property⟩
  rw [← fieldedFaceCheckerboardProgram_exact]
  apply fieldedFaceCheckerboardProgram_succeeds_of_even
  intro v
  obtain ⟨site,rfl⟩ := finSumFinEquiv.surjective v
  rw [ordinaryDegree_eq_twoSorted]
  exact input.val.property.2 site

def eraseToSeedDomain :
    Program (FieldedEvenEdgefulInput R) {x // HasEdgefulCheckerboard P x}
      (fieldedEvenEdgefulInputBits R) (BitEncoding.restrict (fieldedInputBits P) (HasEdgefulCheckerboard P)) :=
  (((Program.identity (fieldedInputBits P)).restrictInput (predicate := FieldedEvenLaw R)).restrictInput
    (predicate := fun x => 0 < x.val.graph.val.edges.length)).certifyOutput (present R)

/-- The numerical seed writer chooses the source cut
without any certificate in the input bit word. -/
def fieldedEvenCheckerboardSeedProgram :
    Program (FieldedEvenEdgefulInput R) (EvenCheckerboardInput R)
      (fieldedEvenEdgefulInputBits R) (evenCheckerboardInputBits R) :=
  ((fieldedCheckerboardSeededProgram P).comp (eraseToSeedDomain R)).certifyOutput
    (fun input => input.val.property)

/-- The source of the even checkerboard seed is the underlying input. -/
@[simp] theorem fieldedEvenCheckerboardSeedProgram_source (input : FieldedEvenEdgefulInput R) :
    ((fieldedEvenCheckerboardSeedProgram R).run input).val.source = input.val.val := rfl

end SymPlGH.Record
