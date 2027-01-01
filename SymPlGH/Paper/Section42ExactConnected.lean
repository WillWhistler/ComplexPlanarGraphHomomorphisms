module

public import SymPlGH.Paper.Section42ExactConnectedJoin

/-!
# A gadget with two left terminals is made connected without leaving its line (Section 42.2)

The proof that the certificate of Theorem 42.2 is exact: "A gadget of `𝒲` with two left terminals whose degrees are
multiples of `ℓ` may be made connected without leaving the line of its value." Here the terminals may carry weights,
as long as their currents are neutral (the degree is the total grade of the weights modulo the left order), and the
result has terminals without weights.

For a matrix of `m`th roots of unity whose rows are orthogonal in the form `∑_y C(a,y) C(b,y)^{m-1} = n [a = b]`, `m`
a multiple of the two orders, and a gadget `G` with two left terminals of neutral currents:

* `exists_unmarked`: a gadget with terminals without weights, of degree `m`, and the value `n⁵` times the value of
  `G` (the terminals moved off by equality paths: the joined gadget of `G`).
* `exists_connected`: a connected gadget `G'` with terminals without weights, of degree `m`, with
  `n⁵ · val G = c · val G'` for the number `c` of the components of `G` without terminals.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section42

open SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Algorithm.Pfaffian
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- A property of gadgets is unchanged by the cast of an equal word. -/
theorem cast_word_iff {n : ℕ} {w w' : Fin n → Bool} (h : w = w') (J : ResidueBoundaryGadget R w)
    (Q : ∀ w : Fin n → Bool, ResidueBoundaryGadget R w → Prop) : Q w' (h ▸ J) ↔ Q w J := by
  subst h
  rfl

/-- The terminals of `G.dropFree` keep their currents. -/
theorem dropFree_portCurrent {n : ℕ} {word : Fin n → Bool} (G : ResidueBoundaryGadget R word) (i : Fin n) :
    G.dropFree.portCurrent i = G.portCurrent i := by
  unfold portCurrent ResiduePalette.vertexCurrent
  have hd := G.dropFree_portDegree i
  have hlift := G.dropFree_lift i
  rcases hp : G.dropFree.ports i with v | v
  · rw [hp] at hd hlift
    rw [hd, ← hlift]
    rfl
  · rw [hp] at hd hlift
    rw [hd, ← hlift]
    rfl

variable (R) (per : ℕ) (hper : 2 ≤ per) (hl : R.leftOrder ∣ per) (hr : R.rightOrder ∣ per)
  (hroot : ∀ a y, P.block a y ^ per = 1)
  (hrow : ∀ a b, ∑ y, P.block a y * P.block b y ^ (per - 1) = if a = b then (r : P.field.K) else 0)

include hper hl hr hroot hrow in
/-- **The weights are moved off the terminals**: a gadget with terminals without weights, of degree `m`, whose value
is `n⁵` times the value of `G`. -/
theorem exists_unmarked (G : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    (hcur : ∀ i, (G.portCurrent i).1 = 0) :
    ∃ G' : ResidueBoundaryGadget R (fun _ : Fin 2 => false), G'.UnmarkedTerminals ∧
      (∀ i, boundaryVertexDegree G'.input.graph.val (G'.ports i) = per) ∧
      ∀ c, G'.tensor c = (r : P.field.K) ^ 5 * G.tensor c := by
  let J := joinTwo R per hper hl hr G hcur
  refine ⟨joinWord_eq ▸ J, ?_, ?_, fun c => ?_⟩
  · exact (cast_word_iff joinWord_eq J fun _ J => J.UnmarkedTerminals).2
      (joinTwo_unmarkedTerminals R per hper hl hr G hcur)
  · exact (cast_word_iff joinWord_eq J
      fun _ J => ∀ i, boundaryVertexDegree J.input.graph.val (J.ports i) = per).2
      (joinTwo_portDegree R per hper hl hr G hcur)
  · rw [castMarkedWord_tensor]
    exact tensor_joinTwo R per hper hl hr G hcur hroot hrow c

include hper hl hr hroot hrow in
/-- **A gadget is made connected without leaving the line of its value**: a connected gadget with terminals without
weights, of degree `m`, whose value times `G.freeScalar` is `n⁵` times the value of `G`. -/
theorem exists_connected (G : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    (hcur : ∀ i, (G.portCurrent i).1 = 0) :
    ∃ G' : ResidueBoundaryGadget R (fun _ : Fin 2 => false), G'.GraphConnected ∧ G'.UnmarkedTerminals ∧
      (∀ i, boundaryVertexDegree G'.input.graph.val (G'.ports i) = per) ∧
      ∀ c, (r : P.field.K) ^ 5 * G.tensor c = G.freeScalar * G'.tensor c := by
  have hcur1 : ∀ i, (G.dropFree.portCurrent i).1 = 0 := fun i => by rw [dropFree_portCurrent]; exact hcur i
  let J := joinTwo R per hper hl hr G.dropFree hcur1
  refine ⟨joinWord_eq ▸ J, ?_, ?_, ?_, fun c => ?_⟩
  · exact (cast_word_iff joinWord_eq J fun _ J => J.GraphConnected).2
      (joinTwo_connected R per hper hl hr G.dropFree hcur1 G.dropFree_reaches)
  · exact (cast_word_iff joinWord_eq J fun _ J => J.UnmarkedTerminals).2
      (joinTwo_unmarkedTerminals R per hper hl hr G.dropFree hcur1)
  · exact (cast_word_iff joinWord_eq J
      fun _ J => ∀ i, boundaryVertexDegree J.input.graph.val (J.ports i) = per).2
      (joinTwo_portDegree R per hper hl hr G.dropFree hcur1)
  · rw [castMarkedWord_tensor, tensor_joinTwo R per hper hl hr G.dropFree hcur1 hroot hrow c,
      G.tensor_dropFree c]
    ring

end SymPlGH.Paper.Section42
