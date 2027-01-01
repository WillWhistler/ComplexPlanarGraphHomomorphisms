module

public import SymPlGH.Decision.Even.Open.MoveTransitions

/-!
# Lemma 14.8: contraction gives one diagram on the contracted graph

A diagram for a wire system with base vectors is an open state with the invariant `OpenInv`
under the laws `KitLaws` of the kit; its remaining graph is its permutation system `S` and its
value at the colours `m₁, m₂` of the open leaves is `value Kt m₁ m₂`. An unprotected vertex of
degree two with two distinct neighbours is `M2At` at either of its darts. The graph with the
vertex contracted is the degree-two contraction `(move.cut C).map`
(`= (move.degreeTwoCut C).after`), on the surviving darts.

* `contraction_at_black`: at the dart of the vertex with a shaded corner, one diagram on the
  contracted graph, with as many shaded faces and the same value.
* `contraction`: Lemma 14.8, at either dart of the vertex.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Contraction

open SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : PlaneMaps Kt.dim ℂ}

/-- Contraction at the dart of the vertex whose corner is shaded: one diagram on the contracted
graph, with as many shaded faces and the same value at all colours of the open leaves. -/
theorem contraction_at_black (laws : KitLaws Kt letters decs) {st : OState D}
    (hst : OpenInv Kt letters decs PM st) {d : D} (move : M2At st.S st.markedP d)
    (hd : st.black d = true) :
    ∃ st₁ : OState (move.cut st.C).Dart, st₁.S = (move.cut st.C).map ∧
      OpenInv Kt letters decs PM st₁ ∧ st₁.blacks.length = st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = st₁.value Kt m₁ m₂ := by
  have inv₁ := hst.inv.m2Norm move hd
  have move₁ := M2At.m2Norm hst.inv move hd
  have normal₁ := M2Normal.of_m2Norm hst.inv move hd
  have hd₁ : (st.m2Norm d).black d = true := hd
  obtain ⟨yf, ys, fresh⟩ := M2Fresh.exists_of_supply inv₁ move₁ hd₁ normal₁ hst.supply
  refine ⟨(st.m2Norm d).m2Next Kt d move₁ yf ys, rfl, ?_, ?_, fun m₁ m₂ => ?_⟩
  · exact ⟨inv₁.m2Next move₁ hd₁ normal₁ yf ys laws fresh,
      OState.MarksOnce.m2Next inv₁ move₁ hd₁ normal₁ fresh (OState.MarksOnce.m2Norm hst.inv move hd hst.marks),
      OState.RootsFirst.m2Next (OState.RootsFirst.m2Norm hst.roots d) move₁ yf ys, hst.supply⟩
  · have h₁ : (st.m2Norm d).blacks.length = st.blacks.length := by
      show (st.m2Blacks d).length = _
      rw [(hst.inv.m2_blacksPerm hd).length_eq, List.length_map]
      rfl
    have h₂ := List.length_pos_of_ne_nil normal₁.blacks_ne
    show ((st.m2Norm d).m2Data Kt d move₁ yf ys).blacks.length = st.blacks.length
    simp only [OState.m2Data, List.length_map, List.length_cons, List.length_tail]
    omega
  · exact (OState.value_m2Norm hst.inv move hd laws m₁ m₂).symm.trans
      (OState.value_m2Next inv₁ move₁ hd₁ normal₁ fresh laws m₁ m₂).symm

/-- **Lemma 14.8** (contraction): let a diagram for a wire system with base vectors have an
unprotected vertex of degree two with two distinct neighbours in its remaining graph, at the
dart `d`. Then for one of the two darts `e` of the vertex there is a diagram whose remaining
graph is the graph with the vertex contracted, `(cut).map`, with the same value at all
colours of the open leaves (and as many shaded faces). -/
theorem contraction (laws : KitLaws Kt letters decs) {st : OState D}
    (hst : OpenInv Kt letters decs PM st) {d : D} (move : M2At st.S st.markedP d) :
    ∃ (e : D) (_ : e = d ∨ e = st.S.left d) (moveₑ : M2At st.S st.markedP e)
      (st₁ : OState (moveₑ.cut st.C).Dart), st₁.S = (moveₑ.cut st.C).map ∧
      OpenInv Kt letters decs PM st₁ ∧ st₁.blacks.length = st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = st₁.value Kt m₁ m₂ := by
  rcases black_or_left st move.1 with hd | hd
  · exact ⟨d, .inl rfl, move, contraction_at_black laws hst move hd⟩
  · have other := move.other hst.inv.sel.markedVertex
    exact ⟨st.S.left d, .inr rfl, other, contraction_at_black laws hst other hd⟩

end SymPlGH.Paper.Contraction
