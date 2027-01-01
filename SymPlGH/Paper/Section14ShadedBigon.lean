module

public import SymPlGH.Decision.Even.Open.EvenMovesAt

/-!
# Lemma 14.9: a shaded bigon or a doubled leaf gives one diagram with factor `n⁻¹`

A diagram for a wire system with base vectors is an open state with the invariant `OpenInv`,
under the laws `KitLaws` and the planarity of closed trees `ClosedPlane` of the system; its
remaining graph is its permutation system and its value at the colours `m₁, m₂ < n` of the open
leaves is `value Kt m₁ m₂`. The order of the colours is `n = Kt.q`.

The graph with the two edges of a bigon deleted is the map of the cut of the move:
`BigonAt.cut` (a shaded bigon whose two edges have different faces on their other sides),
`OuterBigonAt.cut` (a separating bigon), `LeafAt.cut` (a doubled leaf, deleted with its two
edges).

* `OneDiagramQ st K`: a diagram on the map of the cut `K`, with one shaded face fewer, whose
  value is `n` times the value of `st` at all colours of the open leaves.
* `shadedBigon`: Lemma 14.9(a) for a shaded bigon with distinct opposite faces.
* `separatingBigon`: Lemma 14.9(a) for a separating bigon.
* `doubledLeaf`: Lemma 14.9(b).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.ShadedBigon

open SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even (PlaneMaps)

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- One diagram on the map of the cut `K`, with the invariant, with one shaded face fewer than
`st`, such that `Z(st) = n⁻¹ Z(st₁)` at all colours of the open leaves. -/
def OneDiagramQ (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ)
    {D : Type} [Fintype D] [DecidableEq D] (st : OState D) {D' : Type} [Fintype D'] [DecidableEq D']
    {S : SymPlGH.Source.PermutationSystem D'} {C : S.CheckerboardColouring} (K : OpenCut S C) : Prop :=
  ∃ st₁ : OState K.Dart, st₁.S = K.map ∧ OpenInv Kt letters decs PM st₁ ∧
    st₁.blacks.length + 1 = st.blacks.length ∧
    ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q → st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) * st₁.value Kt m₁ m₂

/-- A diagram one move after a diagram with the same value and as many shaded faces. -/
theorem OneDiagramQ.of_value {D : Type} [Fintype D] [DecidableEq D] {st st' : OState D}
    {D' : Type} [Fintype D'] [DecidableEq D'] {S : SymPlGH.Source.PermutationSystem D'}
    {C : S.CheckerboardColouring} {K : OpenCut S C} (h : OneDiagramQ Kt letters decs PM st' K)
    (hv : ∀ m₁ m₂, st'.value Kt m₁ m₂ = st.value Kt m₁ m₂) (hb : st'.blacks.length = st.blacks.length) :
    OneDiagramQ Kt letters decs PM st K := by
  obtain ⟨st₁, hS, hi, hbl, hval⟩ := h
  exact ⟨st₁, hS, hi, hbl.trans hb, fun m₁ m₂ h₁ h₂ => (hv m₁ m₂).symm.trans (hval m₁ m₂ h₁ h₂)⟩

section Bigon

variable {D : Type} [Fintype D] [DecidableEq D]

theorem bb_inner (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : BigonAt st.S st.OuterP e) (hb : st.C.faceColour e = true) (hs : st.C.shore e = false)
    (hout₁ : ¬ st.OuterP (st.S.right e)) (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e))) :
    ∃ (e' : D) (_ : e' = e) (moveₑ : BigonAt st.S st.OuterP e'),
      OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
  have inv₁ := hst.inv.bbNorm move hb hout₁ hout₂
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_data move hb hout₁ hout₂ hs
  obtain ⟨pl, hpl, dat, fresh⟩ := BBFresh.exists_of_supply inv₁ dat₀ hst.supply
  have move₁ : BigonAt (st.bbNorm e).S (st.bbNorm e).OuterP pl.e₁ := by
    rw [hpl, hpl₀]
    exact move
  have moveₑ : BigonAt st.S st.OuterP pl.e₁ := by
    rw [hpl, hpl₀]
    exact move
  have one : OneDiagramQ Kt letters decs PM st (move₁.cut (st.bbNorm e).C) := by
    refine ⟨(st.bbNorm e).bbNext Kt move₁, rfl, ?_, ?_, fun m₁ m₂ _ _ => ?_⟩
    · exact ⟨inv₁.bbNext dat move₁ laws fresh,
        OState.MarksOnce.bbNext inv₁ dat move₁ (OState.MarksOnce.bbNorm hst.marks),
        OState.RootsFirst.bbNext move₁ (OState.RootsFirst.bbNorm hst.roots), hst.supply⟩
    · rw [dat.bb_blacks_length, hst.inv.bbNorm_blacks_length hb]
    · rw [← OState.value_bbNorm hst.inv move hb hout₁ hout₂ laws, OState.value_bbNext inv₁ dat move₁ laws fresh]
  exact ⟨pl.e₁, hpl.trans hpl₀, moveₑ, one⟩

theorem bb_out₁ (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : BigonAt st.S st.OuterP e) (hb : st.C.faceColour e = true) (hs : st.C.shore e = false)
    (hout₁ : st.OuterP (st.S.right e)) (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e))) :
    ∃ (e' : D) (_ : e' = e) (moveₑ : BigonAt st.S st.OuterP e'),
      OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
  have inv₁ := hst.inv.bbNormO₁ hb hout₁ hout₂
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_dataO₁ move hb hout₁ hout₂ hs
  obtain ⟨pl, hple, dat, fresh⟩ : ∃ pl : BBPlan D, pl.e₁ = e ∧ BBOut₁ (st.bbNormO₁ e) pl ∧
      BBFresh Kt (st.bbNormO₁ e) pl := by
    obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := BBFresh.exists_names inv₁ dat₀.toBBCore hst.supply
    exact ⟨{ pl₀ with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }, hpl₀,
      ⟨⟨dat₀.verts, dat₀.blacks, dat₀.shoreX⟩, dat₀.whites, dat₀.piece⟩, fresh⟩
  have move₁ : BigonAt (st.bbNormO₁ e).S (st.bbNormO₁ e).OuterP pl.e₁ := by
    rw [OState.outerP_bbNormO₁, hple]
    exact move
  have moveₑ : BigonAt st.S st.OuterP pl.e₁ := by
    rw [hple]
    exact move
  obtain ⟨A, B, ho, ho'⟩ := dat.outer_split inv₁ move₁ fresh
  have one : OneDiagramQ Kt letters decs PM st (move₁.cut (st.bbNormO₁ e).C) := by
    refine ⟨(st.bbNormO₁ e).bbNextG pl Kt (move₁.cut (st.bbNormO₁ e).C) pl.restW ((st.bbNormO₁ e).bbPieces₁ pl)
      ((st.bbNormO₁ e).bbOuterMap₁ pl (itemLegs A).length), rfl, ?_, ?_, fun m₁ m₂ _ _ => ?_⟩
    · exact ⟨inv₁.bbOut₁ dat move₁ laws fresh ho (ho' _ _),
        OState.MarksOnce.bbOut₁ move₁ (OState.MarksOnce.bbNormO₁ hst.inv hb hout₁ hout₂ hst.marks) ho (ho' _ _),
        OState.RootsFirst.bbNextG (OState.RootsFirst.bbNormO₁ hst.roots) fun _ ht => mem_tree_of_replaceFace ht,
        hst.supply⟩
    · rw [dat.bb_blacks_length, hst.inv.bbNormO₁_blacks_length hb]
    · rw [← OState.value_bbNormO₁ hst.inv hb hout₁ hout₂ laws,
        dat.toBBCore.value_bbNextG inv₁ move₁.bbCut laws fresh (dat.region inv₁ move₁ fresh ho (ho' _ _))]
  exact ⟨pl.e₁, hple, moveₑ, one⟩

theorem bb_out₂ (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : BigonAt st.S st.OuterP e) (hb : st.C.faceColour e = true) (hs : st.C.shore e = false)
    (hout₁ : ¬ st.OuterP (st.S.right e)) (hout₂ : st.OuterP (st.S.right (facePerm st.S e))) :
    ∃ (e' : D) (_ : e' = e) (moveₑ : BigonAt st.S st.OuterP e'),
      OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
  have inv₁ := hst.inv.bbNormO₂ hb hout₁
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_dataO₂ move hb hout₁ hout₂ hs
  obtain ⟨pl, hple, dat, fresh⟩ : ∃ pl : BBPlan D, pl.e₁ = e ∧ BBOut₂ (st.bbNormO₂ e) pl ∧
      BBFresh Kt (st.bbNormO₂ e) pl := by
    obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := BBFresh.exists_names inv₁ dat₀.toBBCore hst.supply
    exact ⟨{ pl₀ with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }, hpl₀,
      ⟨⟨dat₀.verts, dat₀.blacks, dat₀.shoreX⟩, dat₀.whites, dat₀.piece⟩, fresh⟩
  have move₁ : BigonAt (st.bbNormO₂ e).S (st.bbNormO₂ e).OuterP pl.e₁ := by
    rw [OState.outerP_bbNormO₂, hple]
    exact move
  have moveₑ : BigonAt st.S st.OuterP pl.e₁ := by
    rw [hple]
    exact move
  obtain ⟨A, B, ho, ho'⟩ := dat.outer_split inv₁ move₁ fresh
  have one : OneDiagramQ Kt letters decs PM st (move₁.cut (st.bbNormO₂ e).C) := by
    refine ⟨(st.bbNormO₂ e).bbNextG pl Kt (move₁.cut (st.bbNormO₂ e).C) pl.restW ((st.bbNormO₂ e).bbPieces₂ pl)
      ((st.bbNormO₂ e).bbOuterMap₂ pl (itemLegs A).length), rfl, ?_, ?_, fun m₁ m₂ _ _ => ?_⟩
    · exact ⟨inv₁.bbOut₂ dat move₁ laws fresh ho (ho' _ _),
        OState.MarksOnce.bbOut₂ move₁ (OState.MarksOnce.bbNormO₂ hst.inv hb hout₁ hst.marks) ho (ho' _ _),
        OState.RootsFirst.bbNextG (OState.RootsFirst.bbNormO₂ hst.roots) fun _ ht => mem_tree_of_replaceFace ht,
        hst.supply⟩
    · rw [dat.bb_blacks_length, hst.inv.bbNormO₂_blacks_length hb]
    · rw [← OState.value_bbNormO₂ hst.inv hb hout₁ laws,
        dat.toBBCore.value_bbNextG inv₁ move₁.bbCut laws fresh (dat.region inv₁ move₁ fresh ho (ho' _ _))]
  exact ⟨pl.e₁, hple, moveₑ, one⟩

/-- **Lemma 14.9(a), a shaded bigon**: if the remaining graph of a diagram for a wire system
with base vectors has a shaded bigon (at the dart `d`) whose two edges have different faces on
their other sides, then for a dart `e` of the bigon there is a diagram on the graph with the two
edges deleted, `(BigonAt.cut).map`, with `Z(D) = n⁻¹ Z(D₁)`. -/
theorem shadedBigon (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {d : D} (move : BigonAt st.S st.OuterP d) (hb : st.C.faceColour d = true) :
    ∃ (e : D) (_ : e = d ∨ e = facePerm st.S d) (moveₑ : BigonAt st.S st.OuterP e),
      OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
  obtain ⟨e, he, move', hb', hs⟩ : ∃ e, (e = d ∨ e = facePerm st.S d) ∧ BigonAt st.S st.OuterP e ∧
      st.C.faceColour e = true ∧ st.C.shore e = false := by
    cases hsd : st.C.shore d
    · exact ⟨d, .inl rfl, move, hb, hsd⟩
    · refine ⟨facePerm st.S d, .inr rfl, move.next hst.inv.sel.outerFace,
        by rw [st.C.colourAtFace]; exact hb, ?_⟩
      show st.C.shore (st.S.left (st.S.right d)) = false
      rw [st.C.shoreAtVertex, st.C.shoreAcrossEdge, hsd, Bool.not_true]
  have fin : ∀ {e' : D} (_ : e' = e) (moveₑ : BigonAt st.S st.OuterP e'),
      OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) →
      ∃ (e : D) (_ : e = d ∨ e = facePerm st.S d) (moveₑ : BigonAt st.S st.OuterP e),
        OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
    rintro e' rfl moveₑ h
    exact ⟨e', he, moveₑ, h⟩
  by_cases h₁ : st.OuterP (st.S.right e) <;> by_cases h₂ : st.OuterP (st.S.right (facePerm st.S e))
  · exact (hst.inv.bb_not_both_outer move' h₁ h₂).elim
  · obtain ⟨e', h, m, one⟩ := bb_out₁ laws hst move' hb' hs h₁ h₂
    exact fin h m one
  · obtain ⟨e', h, m, one⟩ := bb_out₂ laws hst move' hb' hs h₁ h₂
    exact fin h m one
  · obtain ⟨e', h, m, one⟩ := bb_inner laws hst move' hb' hs h₁ h₂
    exact fin h m one

theorem bo_keep (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : OuterBigonAt st.S st.C st.OuterP st.markedP e) (hb : st.C.faceColour e = true)
    (hs : st.C.shore e = false) (deg_x : st.S.left e ≠ st.S.right (facePerm st.S e)) :
    ∃ (e' : D) (_ : e' = e) (moveₑ : OuterBigonAt st.S st.C st.OuterP st.markedP e'),
      OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
  have inv₁ := hst.inv.boNorm hb
  have marks₁ := OState.MarksOnce.boNorm hst.inv hb hst.marks
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bo_data move hb hs deg_x
  obtain ⟨pl, hple, dat, fresh⟩ : ∃ pl : BBPlan D, pl.e₁ = e ∧ BOData (st.boNorm e) pl ∧
      BBFresh Kt (st.boNorm e) pl := by
    obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := BBFresh.exists_names inv₁ dat₀.toBBCore hst.supply
    exact ⟨{ pl₀ with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }, hpl₀,
      ⟨⟨dat₀.verts, dat₀.blacks, dat₀.shoreX⟩, dat₀.piece⟩, fresh⟩
  have move₁ : OuterBigonAt (st.boNorm e).S (st.boNorm e).C (st.boNorm e).OuterP (st.boNorm e).markedP pl.e₁ := by
    rw [OState.outerP_boNorm, OState.markedP_boNorm hst.inv hb, hple]
    exact move
  have moveₑ : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁ := by
    rw [hple]
    exact move
  obtain ⟨U₁, U₂, V₁, V₂, ho, ho'⟩ := dat.outer_split inv₁ move₁ marks₁ fresh
  have one : OneDiagramQ Kt letters decs PM st (move₁.cut (st.boNorm e).C) := by
    refine ⟨(st.boNorm e).bbNextG pl Kt (move₁.cut (st.boNorm e).C) (st.boNorm e).whites
      ((st.boNorm e).boPieces pl Kt)
      ((st.boNorm e).boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length), rfl, ?_, ?_,
      fun m₁ m₂ _ _ => ?_⟩
    · exact ⟨inv₁.boNext dat move₁ laws marks₁ fresh ho (ho' _ _),
        OState.MarksOnce.boNext move₁ marks₁ ho (ho' _ _),
        OState.RootsFirst.bbNextG (OState.RootsFirst.boNorm hst.roots) fun _ ht =>
          mem_tree_of_splitFace ((st.boNorm e).boSides_trees pl Kt) ht,
        hst.supply⟩
    · rw [dat.bb_blacks_length, hst.inv.boNorm_blacks_length hb]
    · rw [← OState.value_boNorm hst.inv hb laws,
        dat.toBBCore.value_bbNextG inv₁ move₁.bbCut laws fresh (dat.region inv₁ move₁ marks₁ fresh ho (ho' _ _))]
  exact ⟨pl.e₁, hple, moveₑ, one⟩

theorem bo_detach (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : OuterBigonAt st.S st.C st.OuterP st.markedP e) (hb : st.C.faceColour e = true)
    (hs : st.C.shore e = false) (deg_x : st.S.left e = st.S.right (facePerm st.S e)) :
    ∃ (e' : D) (_ : e' = e) (moveₑ : OuterBigonAt st.S st.C st.OuterP st.markedP e'),
      OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
  have inv₁ := hst.inv.boNorm hb
  have marks₁ := OState.MarksOnce.boNorm hst.inv hb hst.marks
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bd_data move hb hs deg_x
  obtain ⟨pl, hple, dat, fresh⟩ : ∃ pl : BBPlan D, pl.e₁ = e ∧ BDData (st.boNorm e) pl ∧
      BBFresh Kt (st.boNorm e) pl := by
    obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := dat₀.exists_names inv₁ hst.supply
    exact ⟨{ pl₀ with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }, hpl₀,
      ⟨⟨⟨dat₀.blacks, dat₀.shoreX⟩, dat₀.verts, dat₀.dsX⟩, dat₀.piece⟩, fresh⟩
  have move₁ : OuterBigonAt (st.boNorm e).S (st.boNorm e).C (st.boNorm e).OuterP (st.boNorm e).markedP pl.e₁ := by
    rw [OState.outerP_boNorm, OState.markedP_boNorm hst.inv hb, hple]
    exact move
  have moveₑ : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁ := by
    rw [hple]
    exact move
  obtain ⟨U₁, U₂, V₁, V₂, ho, ho'⟩ := dat.outer_split inv₁ move₁ marks₁ fresh
  have one : OneDiagramQ Kt letters decs PM st (move₁.cut (st.boNorm e).C) := by
    refine ⟨(st.boNorm e).bbNextG pl Kt (move₁.cut (st.boNorm e).C) (st.boNorm e).whites
      ((st.boNorm e).bdPieces pl Kt)
      ((st.boNorm e).bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length), rfl, ?_, ?_,
      fun m₁ m₂ hm₁ hm₂ => ?_⟩
    · exact ⟨inv₁.bdNext dat move₁ laws marks₁ fresh ho (ho' _ _),
        OState.MarksOnce.bdNext move₁ marks₁ ho (ho' _ _),
        OState.RootsFirst.bdNext inv₁ dat move₁ marks₁, hst.supply⟩
    · rw [dat.bb_blacks_length, hst.inv.boNorm_blacks_length hb]
    · rw [← OState.value_boNorm hst.inv hb laws,
        OState.value_bdNext inv₁ dat move₁ laws marks₁ fresh ho (ho' _ _) hm₁ hm₂]
  exact ⟨pl.e₁, hple, moveₑ, one⟩

/-- **Lemma 14.9(a), a separating bigon**: if the remaining graph of a diagram for a wire system
with base vectors has a separating bigon (at the dart `d`: a shaded bigon with the outer face on
the other side of both of its edges, each of the two parts containing a protected vertex), then
for a dart `e` of the bigon there is a diagram on the graph with the two edges deleted,
`(OuterBigonAt.cut).map`, with `Z(D) = n⁻¹ Z(D₁)`. -/
theorem separatingBigon (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {d : D} (move : OuterBigonAt st.S st.C st.OuterP st.markedP d) :
    ∃ (e : D) (_ : e = d ∨ e = facePerm st.S d) (moveₑ : OuterBigonAt st.S st.C st.OuterP st.markedP e),
      OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
  obtain ⟨e, he, move', hs⟩ : ∃ e, (e = d ∨ e = facePerm st.S d) ∧
      OuterBigonAt st.S st.C st.OuterP st.markedP e ∧ st.C.shore e = false := by
    cases hsd : st.C.shore d
    · exact ⟨d, .inl rfl, move, hsd⟩
    · refine ⟨facePerm st.S d, .inr rfl, move.next, ?_⟩
      show st.C.shore (st.S.left (st.S.right d)) = false
      rw [st.C.shoreAtVertex, st.C.shoreAcrossEdge, hsd, Bool.not_true]
  have fin : ∀ {e' : D} (_ : e' = e) (moveₑ : OuterBigonAt st.S st.C st.OuterP st.markedP e'),
      OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) →
      ∃ (e : D) (_ : e = d ∨ e = facePerm st.S d) (moveₑ : OuterBigonAt st.S st.C st.OuterP st.markedP e),
        OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
    rintro e' rfl moveₑ h
    exact ⟨e', he, moveₑ, h⟩
  by_cases deg_x : st.S.left e = st.S.right (facePerm st.S e)
  · obtain ⟨e', h, m, one⟩ := bo_detach laws hst move' move'.2.1 hs deg_x
    exact fin h m one
  · obtain ⟨e', h, m, one⟩ := bo_keep laws hst move' move'.2.1 hs deg_x
    exact fin h m one

end Bigon

section Leaf

theorem lx_one (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (hst : OpenInv Kt letters decs PM st) {d : D}
    (move : LeafAt st.S st.OuterP st.markedP d) {pl : BBPlan D}
    (base : BBBase st pl) (hu : st.blU pl false = d) (hsh : BLShapeX st pl) (hf : BLFace st pl false) :
    ∃ (e' : D) (_ : e' = d) (moveₑ : LeafAt st.S st.OuterP st.markedP e'),
      OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
  obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := base.exists_names hst.inv hst.supply
  set pl' : BBPlan D := { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }
  have dat : BDCore st pl' := ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2⟩
  have move' : LeafAt st.S st.OuterP st.markedP (st.blU pl' false) := by
    show LeafAt st.S st.OuterP st.markedP (st.blU pl false)
    rw [hu]
    exact move
  refine ⟨st.blU pl' false, hu, move', ?_⟩
  unfold BLFace at hf
  rcases hf with hWi | hWo
  · have datI : LXData st pl' := ⟨dat, hWi⟩
    refine ⟨st.lxNext Kt move', rfl, ?_, ?_, fun m₁ m₂ _ _ => ?_⟩
    · exact hst.lxNext datI move' laws hcl fresh
    · exact dat.toBBBase.bb_blacks_length (Kt := Kt) (K := move'.cut st.C) (ws := st.lxWs pl' Kt)
        (ps := st.pieces) (om := st.outerMap)
    · exact OState.value_lxNext hst.inv datI move' laws fresh move'.2.1 m₁ m₂
  · refine ⟨st.lxoNext Kt move', rfl, ?_, ?_, fun m₁ m₂ _ _ => ?_⟩
    · exact hst.lxoNext dat hWo move' laws hcl fresh
    · exact dat.toBBBase.bb_blacks_length (Kt := Kt) (K := move'.cut st.C) (ws := st.whites) (ps := st.pieces)
        (om := st.blOM pl' Kt false (move'.cut st.C) st.whites)
    · exact OState.value_lxoNext hst.inv dat hWo move' laws fresh move'.2.1 m₁ m₂

theorem ly_one (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (hst : OpenInv Kt letters decs PM st) {d : D}
    (move : LeafAt st.S st.OuterP st.markedP d) {pl : BBPlan D}
    (base : BBBase st pl) (hu : st.blU pl true = d) (hsh : BLShapeY st pl) (hf : BLFace st pl true) :
    ∃ (e' : D) (_ : e' = d) (moveₑ : LeafAt st.S st.OuterP st.markedP e'),
      OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
  subst hu
  obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := base.exists_names hst.inv hst.supply
  have dat : LYCore st { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } :=
    ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2⟩
  have move' : LeafAt st.S st.OuterP st.markedP
      (st.blU { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } true) := move
  refine ⟨_, rfl, move', ?_⟩
  rcases hf with hW | hWo
  · have datW : LYData st { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } := ⟨dat, hW⟩
    refine ⟨st.lyNext Kt move', rfl, ?_, ?_, fun m₁ m₂ _ _ => ?_⟩
    · exact hst.lyNext datW move' laws hcl fresh
    · exact dat.toBBBase.bl_blacks_length
    · exact OState.value_lyNext hst.inv datW move' laws fresh move'.2.1 m₁ m₂
  · refine ⟨st.lyoNext Kt move', rfl, ?_, ?_, fun m₁ m₂ _ _ => ?_⟩
    · exact hst.lyoNext dat hWo move' laws hcl fresh
    · exact dat.toBBBase.bl_blacks_length
    · exact OState.value_lyoNext hst.inv dat hWo move' laws fresh move'.2.1 m₁ m₂

theorem lyd_one (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (hst : OpenInv Kt letters decs PM st) {d : D}
    (move : LeafAt st.S st.OuterP st.markedP d) {pl : BBPlan D}
    (base : BBBase st pl) (hu : st.blU pl true = d) (hsh : BLShapeYD st pl)
    (hW : Piece.face [st.S.right (st.blU pl true), st.blR pl true] ∈ st.pieces) :
    ∃ (e' : D) (_ : e' = d) (moveₑ : LeafAt st.S st.OuterP st.markedP e'),
      OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
  subst hu
  obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := base.exists_names hst.inv hst.supply
  have dat : LYDCore st { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } :=
    ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2.1, hsh.2.2, hW⟩
  have move' : LeafAt st.S st.OuterP st.markedP
      (st.blU { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } true) := move
  refine ⟨_, rfl, move', st.lydNext Kt move', rfl, ?_, ?_, fun m₁ m₂ hm₁ hm₂ => ?_⟩
  · exact hst.lydNext dat move' laws hcl fresh
  · exact dat.toBBBase.bl_blacks_length
  · exact OState.value_lydNext hst.inv dat move' laws fresh move'.2.1 hst.marks hm₁ hm₂

/-- **Lemma 14.9(b), a doubled leaf**: if the remaining graph of a diagram for a wire system with
base vectors has a doubled leaf that is not protected and whose bigon (the face of the dart `d`)
is shaded and not the outer face, then there is a diagram on the graph with the leaf deleted,
`(LeafAt.cut).map`, with `Z(D) = n⁻¹ Z(D₁)`. -/
theorem doubledLeaf (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    {D : Type} [Fintype D] [DecidableEq D] {st : OState D} (hst : OpenInv Kt letters decs PM st) {d : D}
    (move : LeafAt st.S st.OuterP st.markedP d) (hb : st.C.faceColour d = true) :
    ∃ (moveₑ : LeafAt st.S st.OuterP st.markedP d), OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
  set s := st.C.shore d with hs
  have hb' : st.C.faceColour (blE st.S d s) = true := by rw [move.colour_blE st.C s]; exact hb
  have hst' : OpenInv Kt letters decs PM (st.blNorm d s) :=
    ⟨hst.inv.blNorm hb', hst.marks.blNorm hst.inv hb', hst.roots.blNorm, hst.supply⟩
  have move' := LeafAt.blNorm hst.inv hb' move
  have hv : ∀ m₁ m₂, (st.blNorm d s).value Kt m₁ m₂ = st.value Kt m₁ m₂ := fun m₁ m₂ =>
    OState.value_blNorm hst.inv hb' laws m₁ m₂
  have hbl := hst.inv.blNorm_blacks_length hb'
  obtain ⟨pl, -, hu, base, shape⟩ := hst.inv.bl_normal move hb hs.symm
  have fin : (∃ (e' : D) (_ : e' = d) (moveₑ : LeafAt (st.blNorm d s).S (st.blNorm d s).OuterP
      (st.blNorm d s).markedP e'),
      OneDiagramQ Kt letters decs PM (st.blNorm d s) (moveₑ.cut (st.blNorm d s).C)) →
      ∃ (moveₑ : LeafAt st.S st.OuterP st.markedP d), OneDiagramQ Kt letters decs PM st (moveₑ.cut st.C) := by
    rintro ⟨e', rfl, moveₑ, h⟩
    exact ⟨move, h.of_value hv hbl⟩
  rcases shape with ⟨e, hsh, hf⟩ | ⟨e, hsh, hf⟩ | ⟨e, hsh, hf⟩
  · rw [e] at hu
    exact fin (lx_one laws hcl _ hst' move' base hu hsh hf)
  · rw [e] at hu
    exact fin (ly_one laws hcl _ hst' move' base hu hsh hf)
  · rw [e] at hu hf
    exact fin (lyd_one laws hcl _ hst' move' base hu hsh hf)

end Leaf

end SymPlGH.Paper.ShadedBigon
