module

public import SymPlGH.Problem.ColumnCornerValue
public import SymPlGH.Problem.ColumnCornerGraph
public import SymPlGH.Source.Permutation.PermutationInjectiveOrbitSemiconjugacy
/-!
# Sector decomposition on the computed corner word

The row successor of the actual LR writer stays in a single row
incidence cycle. On a connected input the corner constraints make the
class of every column endpoint equal. The exact value is therefore the
sum of the values obtained by restricting those endpoints to each class.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ColumnCorners

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.PlanarityLRConstraints
open SymPlGH.Source.Permutation SymPlGH.Reduction.Exact
open scoped Classical BigOperators

private abbrev computedRows (g : MixedCode) {u : ℕ} (valid : g.Valid 1 u) :=
  directRotationRows g valid (decideAligned g).2

private theorem no_mixed_endpoint (g : MixedCode) {u : ℕ} (valid : g.Valid 1 u)
    (oriented : RowOriented g) (e f : Fin g.edges.length) :
    (g.toMultiGraph valid).src e ≠ (g.toMultiGraph valid).dst f := by
  obtain ⟨cut, _, aligned⟩ := oriented
  intro eq
  have numbers := congrArg Fin.val eq
  change (g.edges.get e).1 = (g.edges.get f).2.1 at numbers
  have left := (aligned _ (List.get_mem g.edges e)).1
  have right := (aligned _ (List.get_mem g.edges f)).2
  omega

private theorem row_bits (g : MixedCode) {u : ℕ} (valid : g.Valid 1 u)
    (oriented : RowOriented g) (a : Dart (Fin g.edges.length)) :
    ((computedRows g valid).rotation a).2 = a.2 := by
  rcases a with ⟨e, b⟩
  have host := (computedRows g valid).rotation_host (e, b)
  generalize read : (computedRows g valid).rotation (e, b) = p at host ⊢
  rcases p with ⟨f, side⟩
  cases b <;> cases side
  · rfl
  · exact False.elim (no_mixed_endpoint g valid oriented f e host)
  · exact False.elim (no_mixed_endpoint g valid oriented e f host.symm)
  · rfl

set_option maxHeartbeats 700000 in
/-- Exact propagation over the column endpoints of the original
occurrences. This statement uses the same row successor as the writer. -/
theorem computedCornerClassConstraints_iff {W : Type} (g : MixedCode) {u : ℕ}
    (legal : ConnectedCornerValid u g) (label : Fin g.vertices → W)
    (root : Fin g.edges.length) :
    let G := g.toMultiGraph legal.1.1
    (∀ e, label (G.dst e) =
      label (G.dst ((SymPlGH.Medial.computedRotation g legal.1.1 (e, true)).1))) ↔
    ∀ e, label (G.dst e) = label (G.dst root) := by
  let valid := legal.1.1
  let G := g.toMultiGraph valid
  let rows := computedRows g valid
  let r := shoreTurn rows.rotation (row_bits g valid legal.2.2.2) true
  change (∀ e, label (G.dst e) = label (G.dst (r e))) ↔ _
  constructor
  · intro corners
    let onEdge := fun e => label (G.dst e)
    let embedding := fun e : Fin g.edges.length => (e, true)
    have moves (e : Fin g.edges.length) : rows.rotation (embedding e) = embedding (r e) :=
      Prod.ext rfl (row_bits g valid legal.2.2.2 (e, true))
    have sameRow (e f : Fin g.edges.length) (aligned : G.src e = G.src f) :
        r.SameCycle e f := by
      apply (sameCycle_iff_of_injective_semiconjugacy r rows.rotation embedding
        (fun _ _ h => congrArg Prod.fst h) moves e f).mp
      exact (rows.sameCycle_iff_host (embedding e) (embedding f)).mpr aligned
    have sameLabel (e f : Fin g.edges.length) (aligned : G.src e = G.src f) :
        onEdge e = onEdge f := by
      obtain ⟨n, reaches⟩ := (sameRow e f aligned).exists_nat_pow_eq
      have stable : Function.Semiconj onEdge r id := fun a => (corners a).symm
      have same := stable.iterate_right n e
      rw [Equiv.Perm.iterate_eq_pow, reaches, Function.iterate_id] at same
      exact same.symm
    let mark (v : Fin g.vertices) : W :=
      if starts : ∃ e, G.src e = v then onEdge starts.choose else label v
    have markDestination (e : Fin g.edges.length) : mark (G.dst e) = onEdge e := by
      change (if starts : ∃ f, G.src f = G.dst e then onEdge starts.choose else onEdge e) = onEdge e
      rw [dite_eq_right (fun ⟨f, eq⟩ => no_mixed_endpoint g valid legal.2.2.2 f e eq)]
    have stable : G.EdgeConstant Finset.univ mark := by
      intro e _
      rw [markDestination e]
      have starts : ∃ f, G.src f = G.src e := ⟨e, rfl⟩
      change (if found : ∃ f, G.src f = G.src e then onEdge found.choose else label (G.src e)) = _
      rw [dite_eq_left starts]
      exact sameLabel _ _ starts.choose_spec
    intro e
    have connected : G.componentSetoid Finset.univ (G.dst e) (G.dst root) :=
      (PlanarHom.GraphComponentCode.componentSetoid_univ_iff_reach g valid _ _).2
        ((PlanarHom.GraphComponentCode.support_reachable_iff g valid _ _).mp
          (legal.2.1 (G.dst e) (G.dst root)))
    exact ((markDestination e).symm.trans
      (G.edgeConstant_respects Finset.univ mark stable connected)).trans (markDestination root)
  · intro common e
    exact (common e).trans (common (r e)).symm

/-- Keep exactly the assignments in one named column sector. -/
def columnSectorValue {C K W : Type} [Fintype C] [CommSemiring K] {u : ℕ}
    (classOf : C → W) (sector : W) (A : Matrix C C K) (U : Fin u → C → K)
    (w : C → K) (g : MixedCode) : K :=
  if valid : g.Valid 1 u then
    ∑ colour, if ∀ e : Fin g.edges.length, classOf (colour ((g.toMultiGraph valid).dst e)) = sector
      then sourceAssignmentWeight g A U w colour else 0
  else 0

end SymPlGH.TwoSorted.ColumnCorners
