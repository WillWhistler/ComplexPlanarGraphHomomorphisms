module

public import SymPlGH.Problem.Balanced.BalancedTemplateSubstitution
public import SymPlGH.Problem.Mixed.MixedOpenCycleRead
public import SymPlGH.Problem.Mixed.MixedTriangleFrame
public import PlanarHom.ColoredGadgetReindex

/-!
# Fixed balanced templates for mixed cofacial gadgets

The finite edge-template writer receives the actual expanded graph
with its two named terminals. Numbering the edges preserves each
charge. The prescribed projective scalar remains separate from the
literal template value.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.EdgeSubstitution

open PlanarHom.MultiGraph PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open scoped Classical

/-- The template of a coloured two-terminal graph carries the charge of its colouring. -/
theorem ofColoredTwoTerminal_carriesCharge {p e b : ℕ}
    (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin b)
    (charge : Fin b → ℤ) (n : ℤ)
    (balance : ∀ v, chargeDivergence G (charge ∘ label) v = terminalCharge n v) :
    CarriesCharge (ofColoredTwoTerminal G label) rfl (ofColoredTwoTerminal_valid G label)
      charge n := by
  let T := ofColoredTwoTerminal G label
  let numbered := coloredEdgeTemplateIncidence (ut := 0) G label
  have read (i : Fin e) : encodedEdgeCharge charge (T.edges.get (numbered.edge i)) =
      charge (label i) := by
    have labelRead : (T.edges.get (numbered.edge i)).2.2 = (label i).val := by
      simp [T, numbered, coloredEdgeTemplateIncidence, IncidenceEquiv.trans,
        ofColoredTwoTerminal, ofColoredFinGraph, ofColoredFinGraphIncidenceEquiv,
        reindexEquiv, List.get_eq_getElem]
      rfl
    unfold encodedEdgeCharge
    rw [labelRead]
    exact dite_eq_left (label i).isLt
  intro w
  obtain ⟨v, rfl⟩ := numbered.vertex.surjective w
  change chargeDivergence (T.edgeGadget rfl (ofColoredTwoTerminal_valid G label))
    (fun i => encodedEdgeCharge charge (T.edges.get i)) (numbered.vertex v) =
      terminalCharge n (numbered.vertex v)
  rw [chargeDivergence_incidenceEquiv numbered (charge ∘ label) _ read, balance v]
  have fixed : numbered.vertex v = v := by
    change (T.terminalVertices rfl).symm ((T.terminalVertices rfl) v) = v
    exact (T.terminalVertices rfl).symm_apply_apply v
  exact congrArg (terminalCharge n) fixed.symm

end PlanarHom.EdgeSubstitution

namespace SymPlGH.MixedTriangles

open PlanarHom PlanarHom.MultiGraph PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution
open scoped Classical Matrix

variable {C K : Type} [Fintype C] [Field K] {b t : ℕ}

/-- Every actual cofacial value of the mixed palette gives a literal
balanced graph template using only the original binary labels.
Its labelled triangles are expanded into their common-charge cycles. -/
theorem exists_balancedTemplate_of_placedBinaryValue
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (sides : Fin t → Fin 3 → Fin b) (constant : ∀ l i, charge (sides l i) = charge (sides l 0))
    (A : Matrix C C K)
    (placed : PlacedBinaryValue {X | ∃ l, charge l = 0 ∧ M l = X}
      (Set.range (Code.cycleTable M sides)) A) :
    ∃ (T : Template) (ht : T.code.Valid b 0) (hb : T.boundary = 2) (c : Kˣ),
      TwoTerminal.PlanarEdgeGadget (T.edgeGadget hb ht) ∧
      CarriesCharge T hb ht charge 0 ∧ A = (c : K) • templateInteraction T M Fin.elim0 := by
  obtain ⟨a, u, B, U, binary, ternary, g, pin, valid, D, c, outer, table⟩ := placed
  choose label neutral binaryRead using binary
  choose which ternaryRead using ternary
  let word (r : Fin u) := sides (which r)
  have binaryEq : B = M ∘ label := (funext binaryRead).symm
  have ternaryEq : U = Code.cycleTable M word := (funext ternaryRead).symm
  let G := expandedTwoTerminal (g.src valid) (g.dst valid) (g.ports valid) pin
  let weight := g.expandedOccurrenceLabel valid label word
  let vertex := Fintype.equivFin {v : Fin g.vertices // v ∉ Set.range pin}
  let edge := Fintype.equivFin (IncidenceEdge (Fin g.binary.length) (Fin g.triangles.length))
  let H := G.reindexInternal vertex edge
  let colours := weight ∘ edge.symm
  let T := ofColoredTwoTerminal H colours
  have plane : TwoTerminal.PlanarEdgeGadget G := expandedTwoTerminal_planar _ _ _ _ D outer
  have balance (v : Bool ⊕ _) : chargeDivergence G (charge ∘ weight) v = 0 :=
    g.expandedTwoTerminal_zeroCharge valid label word pin charge neutral (fun r i => constant (which r) i) v
  have placedH := G.reindexInternal_planar vertex edge plane
  have balanceH (v) : chargeDivergence H (charge ∘ colours) v = terminalCharge 0 v := by
    let compare := G.reindexEquiv (Equiv.sumCongr (Equiv.refl Bool) vertex) edge
    obtain ⟨w, rfl⟩ := compare.vertex.surjective v
    change chargeDivergence (G.reindex (Equiv.sumCongr (Equiv.refl Bool) vertex) edge)
      (charge ∘ colours) (compare.vertex w) = _
    rw [chargeDivergence_incidenceEquiv compare (charge ∘ weight) (charge ∘ colours) (fun i => by
      change charge (weight (edge.symm (edge i))) = charge (weight i)
      rw [Equiv.symm_apply_apply]), balance w]
    rcases compare.vertex w with (l | v)
    · cases l <;> rfl
    · rfl
  refine ⟨T, ofColoredTwoTerminal_valid H colours, rfl, c,
    ofColoredTwoTerminal_planar H colours placedH,
    ofColoredTwoTerminal_carriesCharge H colours charge 0 balanceH, ?_⟩
  rw [table, binaryEq, ternaryEq, templateInteraction_colored]
  have same := TwoTerminal.coloredSignature_reindexInternal G vertex edge (M ∘ weight) (fun _ => 1)
  have formula :
      TwoTerminal.coloredSignature H (fun j => M (colours j)) (fun _ => 1) =
        TwoTerminal.coloredSignature G (M ∘ weight) (fun _ => 1) := same
  rw [formula]
  congr 1
  ext x y
  exact g.pinnedValue_eq_expandedSignature valid label word M pin x y

end SymPlGH.MixedTriangles
