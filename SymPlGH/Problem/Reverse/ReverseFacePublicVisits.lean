module

public import SymPlGH.Problem.Reverse.ReverseBlackFaceNumbering
public import SymPlGH.Problem.Reverse.ReverseFaceSelectedRows
public import SymPlGH.Problem.Reverse.ReverseBlackFaceWord
public import SymPlGH.Problem.Reverse.ReverseBlackFaceDrawing
public import SymPlGH.Problem.Public.PublicCheckerboardExterior

/-!
# The actual public rows on the original measured visits

The numbered reader and the geometry use the same original face
successor. In particular, reading a sign at the arrival dart itself
would issue a different column stencil.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.ProjectingSpider

open SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Record PlanarCounting.Statement
open PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.RadialPotts.Assembly (dartIndexEquiv_val dartIndex)
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open scoped Classical

variable (g : GraphCode) (valid : g.Valid)

abbrev mixed_reverseFacePublicVisits := g.toPlanarHomMixedCode
private abbrev G := (mixed_reverseFacePublicVisits g).toMultiGraph (g.toPlanarHomMixedCode_valid valid)
abbrev E_reverseFacePublicVisits := Fin (mixed_reverseFacePublicVisits g).edges.length
abbrev R_reverseFacePublicVisits := g.computedCheckerboardRows valid
abbrev map_reverseFacePublicVisits := g.computedMap valid
abbrev ReverseFacePublicVisits.P : Equiv.Perm (Dart (E_reverseFacePublicVisits g)) := (R_reverseFacePublicVisits g valid).rotation * reversePerm _
open ReverseFacePublicVisits
abbrev ReverseFacePublicVisits.black := g.computedTypedBlack valid
abbrev ReverseFacePublicVisits.number := g.checkerboardDartNumber valid

variable (well : (map_reverseFacePublicVisits g valid).WellFormed)

theorem faceStep_reverseFacePublicVisits (d : Dart (E_reverseFacePublicVisits g)) :
    number g valid (P g valid d) = (map_reverseFacePublicVisits g valid).facePermutation well (number g valid d) := by
  rw [MapCode.facePermutation_apply,g.checkerboardDartNumber_face valid]
  rfl

variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map_reverseFacePublicVisits g valid))).1 = true)

set_option maxHeartbeats 400000 in
/-- The source reader fixes the first physical visit at its literal
computed black root. -/
@[instance_reducible] def reverseFacePublicRoots : DisplacedBlackOrbitRoots (P g valid) (black g valid) :=
  numberedDisplacedBlackRoots (P g valid) (map_reverseFacePublicVisits g valid) well (number g valid) (faceStep_reverseFacePublicVisits g valid well) success

set_option maxHeartbeats 400000 in
/-- Position in the printed black-root row, on the actual selected disk. -/
def reverseFacePublicOrbit : Fin (blackFaceRoots (map_reverseFacePublicVisits g valid) well).length ≃
    DisplacedBlackOrbit (P g valid) (black g valid) :=
  numberedDisplacedBlackOrbit (P g valid) (map_reverseFacePublicVisits g valid) well (number g valid) (faceStep_reverseFacePublicVisits g valid well) success

/-- Old input signs at the literal edge numbers, including parallel edges. -/
def reverseFacePublicSign (signs : List Bool) (e : E_reverseFacePublicVisits g) : Bool := signs[e.val]?.getD false

private theorem addr (d : Dart (E_reverseFacePublicVisits g)) : (number g valid d).val / 2 = d.1.val := by
  change (PlanarHom.RadialPotts.Assembly.dartIndexEquiv _ d).val / 2 = _
  rw [dartIndexEquiv_val]
  rcases d with ⟨e,b⟩
  cases b <;> simp [dartIndex]
  omega

private theorem parity_at (d : Dart (E_reverseFacePublicVisits g)) : ((number g valid d).val % 2 = 1) ↔ d.2 = true := by
  change ((PlanarHom.RadialPotts.Assembly.dartIndexEquiv _ d).val % 2 = 1) ↔ _
  rw [dartIndexEquiv_val]
  rcases d with ⟨e,b⟩
  cases b <;> simp [dartIndex]

set_option maxHeartbeats 500000 in
private theorem visit_atDart (signs : List Bool) (d : Dart (E_reverseFacePublicVisits g)) :
    reverseFaceVisitAt g.edges signs (numericSuccessorTable (map_reverseFacePublicVisits g valid).faceRotation) (number g valid d).val =
      (d.1.val,((G g valid).dartPair ((reversePerm _) d)).1.val,reverseFacePublicSign g signs (P g valid d).1) := by
  have step := (g.checkerboardDartNumber_face valid d).symm
  change number g valid (P g valid d) = (map_reverseFacePublicVisits g valid).faceRotation (number g valid d) at step
  have fits : d.1.val < g.edges.length := by
    simpa [GraphCode.toPlanarHomMixedCode] using d.1.isLt
  simp only [reverseFaceVisitAt,addr,numericSuccessorTable_getD,← step,reverseFacePublicSign,
    parity_at,List.getElem?_eq_getElem fits,Option.getD_some]
  rcases d with ⟨e,b⟩
  cases b <;> simp [reversePerm,PlanarHom.MultiGraph.dartPair,PlanarHom.Complexity.MixedCode.toMultiGraph,
    GraphCode.toPlanarHomMixedCode]

set_option maxHeartbeats 800000 in
/-- On the ordinary public word, the printed rows read exactly the
original measured corner ranks, arrival vertices, and next-edge signs. -/
theorem reverseFacePublicRowsProgram_atVisits (input : PlaneGraphInput) (same : input.val = g)
    (signs : List Bool) (stable : ∀ a, black g valid (P g valid a) = black g valid a) :
    letI := reverseFacePublicRoots g valid well success
    let orbit := reverseFacePublicOrbit g valid well success
    let k := displacedBlackVisitTail (P g valid) (black g valid)
    let visit := displacedBlackVisitRead (P g valid) (black g valid) stable
    let arrive := reverseBlackFaceArrival (R := R_reverseFacePublicVisits g valid) (black g valid) stable
    let signed := reverseBlackFaceSign (R_reverseFacePublicVisits g valid) (black g valid) stable (reverseFacePublicSign g signs)
    reverseFacePublicRowsProgram.run (input,signs) =
      ((g.vertices,g.edges.length),List.ofFn (fun f =>
        List.ofFn (fun i : Fin (k (orbit f)+1) =>
          ((visit ⟨orbit f,i⟩).val.1.val,(arrive ⟨orbit f,i⟩).val,signed (orbit f) i)))) := by
  subst g
  intro orbit k visit arrive signed
  rw [reverseFacePublicRowsProgram_atMap input signs valid well]
  congr 1
  conv_lhs => rw [← List.ofFn_get (blackFaceRoots (map_reverseFacePublicVisits input.val valid) well),List.map_ofFn]
  apply congrArg List.ofFn
  funext f
  simp only [Function.comp_apply]
  rw [numberedDisplacedBlackOrbit_word (P input.val valid) (map_reverseFacePublicVisits input.val valid) well
    (number input.val valid) (faceStep_reverseFacePublicVisits input.val valid well) success f stable,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  have changeSign : signed (orbit f) i =
      reverseFacePublicSign input.val signs (P input.val valid (visit ⟨orbit f,i⟩).val).1 := by
    change reverseFacePublicSign input.val signs (visit ⟨orbit f,reverseFaceAdvance i⟩).val.1 = _
    rw [displacedBlackVisitRead_advance]
  change reverseFaceVisitAt input.val.edges signs (numericSuccessorTable (map_reverseFacePublicVisits input.val valid).faceRotation)
    (number input.val valid (visit ⟨orbit f,i⟩).val).val = _
  rw [visit_atDart input.val valid,changeSign]
  rfl

end SymPlGH.ProjectingSpider
