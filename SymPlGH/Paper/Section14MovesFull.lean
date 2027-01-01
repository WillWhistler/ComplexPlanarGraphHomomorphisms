module

public import SymPlGH.Decision.Even.Open.EvenMovesAt

/-!
# Lemmas 14.8 and 14.9 with one diagram on the graph after the move

The moves M2 (Lemma 14.8), the shaded bigon and the separating bigon (Lemma 14.9(a)) and the shaded doubled leaf
(Lemma 14.9(b)) on the states of the diagrams: at a state with the invariant at which the move applies there is one
state with the invariant (`AfterMove`) whose map is the map of the state after the move, named explicitly:

* for M2 at the centre `d` of degree two, the contraction (`IsVertexContraction`): the darts are those of `D` other
  than `d`, `left d` and their mates, the pairing is the old one, and the rotation is the old one with the gap of either
  removed mate bridged to the successor of the other (the two neighbours become one vertex);
* for a bigon at `d`, the graph with its two edges deleted (`IsEdgeDeletion` at `d` and `φ d`): the darts are those
  other than the four darts of the two edges, the pairing is the old one, and the rotation is the first return of the
  old one; for a doubled leaf at `d`, the graph with the leaf deleted (`IsEdgeDeletion` at `d` and `left d`);

the colouring of its faces and shores is that of the old darts (`OnCutOf`), its number of shaded faces is lowered by
`δ` (the number of shaded faces the move removes) and `Z(D) = n^{-δ} Z(D₁)`.

* `lemma_14_8_full`: Lemma 14.8, `δ = 0`.
* `lemma_14_9_full`: Lemma 14.9, `δ = 1`, at the mark colours below `n` for the separating bigon and the leaf.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MovesFull

open SymPlGH.Decision.Even.Open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
  SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

section Shapes

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The graph with two edges deleted**: the surviving darts are those of `D` other than `a`, `b` and their mates,
and the rotation after the move is the first return of the old rotation to the surviving darts. -/
def IsEdgeDeletion (S : PermutationSystem D) {C : S.CheckerboardColouring} (K : OpenCut S C) (a b : D) : Prop :=
  (∀ x, (∃ e, K.flag e = x) ↔ x ≠ a ∧ x ≠ b ∧ x ≠ S.right a ∧ x ≠ S.right b) ∧
    FirstReturnOnEmbedding S.left K.map.left K.flag

/-- **The graph with a vertex of degree two contracted**: the surviving darts are those of `D` other than the two
darts `d`, `left d` of the vertex and their mates, and the rotation after the move is the old one, except that the gap
of either removed mate is bridged to the successor of the other. -/
def IsVertexContraction (S : PermutationSystem D) {C : S.CheckerboardColouring} (K : OpenCut S C) (d : D) : Prop :=
  (∀ x, (∃ e, K.flag e = x) ↔ x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) ∧
    ∀ e, K.flag (K.map.left e) =
      if S.left (K.flag e) = S.right d then S.left (S.right (S.left d))
      else if S.left (K.flag e) = S.right (S.left d) then S.left (S.right d)
      else S.left (K.flag e)

/-- **A state on the map of a cut**: its map is that of the cut and the colours of its faces and the shores of its
darts are those of their original addresses. -/
def OnCutOf (st : OState D) (K : OpenCut st.S st.C) (st₁ : OState K.Dart) : Prop :=
  st₁.S = K.map ∧ ∀ e, st₁.C.faceColour e = st.C.faceColour (K.flag e) ∧ st₁.C.shore e = st.C.shore (K.flag e)

/-- **One state after a move**: a cut of the map of the shape `Shape` and a state with the invariant on it whose
number of black faces is lowered by `δ` and whose value at all mark colours in `cols` is `q^δ` times the value of
`st`. -/
def AfterMove (Kt : OpenKit) (Inv : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → Prop) (st : OState D)
    (Shape : OpenCut st.S st.C → Prop) (δ : ℕ) (cols : ℕ → Prop) : Prop :=
  ∃ (K : OpenCut st.S st.C) (st₁ : OState K.Dart), Shape K ∧ OnCutOf st K st₁ ∧ Inv st₁ ∧
    st₁.blacks.length + δ = st.blacks.length ∧
    ∀ m₁ m₂ : ℕ, cols m₁ → cols m₂ → st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * st₁.value Kt m₁ m₂

/-- A state on a cut built by `onCut` is on the map of the cut. -/
theorem onCutOf_onCut (st : OState D) (K : OpenCut st.S st.C) (cd : CutData D K.Dart) :
    OnCutOf st K (st.onCut K cd) :=
  ⟨rfl, fun e => ⟨K.faceColour e, K.shore e⟩⟩

omit [DecidableEq D] in
/-- Deleting the edges at `a, b` is deleting them at `b, a`. -/
theorem IsEdgeDeletion.swap {S : PermutationSystem D} {C : S.CheckerboardColouring} {K : OpenCut S C} {a b : D}
    (h : IsEdgeDeletion S K a b) : IsEdgeDeletion S K b a :=
  ⟨fun x => (h.1 x).trans ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₂, h₁, h₄, h₃⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₂, h₁, h₄, h₃⟩⟩,
    h.2⟩

/-- The contraction at the other dart of the centre is the contraction at `d`. -/
theorem IsVertexContraction.of_left {S : PermutationSystem D} {C : S.CheckerboardColouring} {K : OpenCut S C}
    {d : D} (hc : TwoDartCycle S.left d) (h : IsVertexContraction S K (S.left d)) : IsVertexContraction S K d := by
  have h2 : S.left (S.left d) = d := hc.second_to_first
  have hne : S.right d ≠ S.right (S.left d) := fun e => hc.distinct (S.right.injective e)
  unfold IsVertexContraction at h ⊢
  rw [h2] at h
  refine ⟨fun x => (h.1 x).trans ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₂, h₁, h₄, h₃⟩, fun ⟨h₁, h₂, h₃, h₄⟩ =>
    ⟨h₂, h₁, h₄, h₃⟩⟩, fun e => ?_⟩
  rw [h.2 e]
  by_cases e₁ : S.left (K.flag e) = S.right d
  · have e₂ : ¬ S.left (K.flag e) = S.right (S.left d) := fun e' => hne (e₁.symm.trans e')
    rw [if_neg e₂, if_pos e₁, if_pos e₁]
  · by_cases e₂ : S.left (K.flag e) = S.right (S.left d)
    · rw [if_pos e₂, if_neg e₁, if_pos e₂]
    · rw [if_neg e₂, if_neg e₁, if_neg e₁, if_neg e₂]

/-- **The rotation after a doubled leaf is the first return of the old one**: the gap of the first removed mate at
the hub is bridged to the successor of the second, which is the third successor. -/
theorem leaf_firstReturn {S : PermutationSystem D} {outer marked : D → Prop} {d : D} (C : S.CheckerboardColouring)
    (move : LeafAt S outer marked d) :
    FirstReturnOnEmbedding S.left (move.cut C).map.left (move.cut C).flag := by
  intro p
  have hl := move.cut_left C p
  have notR : ∀ o : (move.cut C).Dart, (move.cut C).flag o ≠ S.right d := fun o h =>
    (((move.cut_flag_iff C _).mp ⟨o, rfl⟩).2.2.1) h
  have notR' : ∀ o : (move.cut C).Dart, (move.cut C).flag o ≠ S.right (S.left d) := fun o h =>
    (((move.cut_flag_iff C _).mp ⟨o, rfl⟩).2.2.2) h
  by_cases h : S.left ((move.cut C).flag p) = S.right d
  · rw [if_pos h] at hl
    refine ⟨3, by norm_num, ?_, fun step h0 h3 o => ?_⟩
    · rw [hl]
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, h, move.2.2.1]
    · interval_cases step
      · simp only [pow_one, h]
        exact fun e => notR o e.symm
      · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, h, move.2.2.1]
        exact fun e => notR' o e.symm
  · rw [if_neg h] at hl
    exact ⟨1, one_pos, by rw [pow_one, hl], fun step h0 h1 => absurd h1 (by omega)⟩

end Shapes

/-! ### M2 -/

section M2

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : PlaneMaps Kt.dim ℂ}

/-- **M2 at the dart of the centre with a black corner**: one state after the contraction, with as many black faces
and the same value. -/
theorem m2_after (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st) {d : D}
    (move : M2At st.S st.markedP d) (hd : st.black d = true) :
    AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsVertexContraction st.S K d) 0 fun _ => True := by
  have inv₁ := hst.inv.m2Norm move hd
  have move₁ := M2At.m2Norm hst.inv move hd
  have normal₁ := M2Normal.of_m2Norm hst.inv move hd
  have hd₁ : (st.m2Norm d).black d = true := hd
  obtain ⟨yf, ys, fresh⟩ := M2Fresh.exists_of_supply inv₁ move₁ hd₁ normal₁ hst.supply
  refine ⟨move₁.cut (st.m2Norm d).C, (st.m2Norm d).m2Next Kt d move₁ yf ys,
    ⟨fun x => move₁.cut_flag_iff (st.m2Norm d).C x, fun e => move₁.cut_left (st.m2Norm d).C e⟩,
    onCutOf_onCut (st.m2Norm d) _ _, ?_, ?_, fun m₁ m₂ _ _ => ?_⟩
  · exact ⟨inv₁.m2Next move₁ hd₁ normal₁ yf ys laws fresh,
      OState.MarksOnce.m2Next inv₁ move₁ hd₁ normal₁ fresh (OState.MarksOnce.m2Norm hst.inv move hd hst.marks),
      OState.RootsFirst.m2Next (OState.RootsFirst.m2Norm hst.roots d) move₁ yf ys, hst.supply⟩
  · have h₁ : (st.m2Norm d).blacks.length = st.blacks.length := by
      show (st.m2Blacks d).length = _
      rw [(hst.inv.m2_blacksPerm hd).length_eq, List.length_map]
      rfl
    have h₂ := List.length_pos_of_ne_nil normal₁.blacks_ne
    show ((st.m2Norm d).m2Data Kt d move₁ yf ys).blacks.length + 0 = st.blacks.length
    simp only [OState.m2Data, List.length_map, List.length_cons, List.length_tail]
    omega
  · rw [pow_zero, one_mul, OState.value_m2Next inv₁ move₁ hd₁ normal₁ fresh laws,
      OState.value_m2Norm hst.inv move hd laws]

/-- **M2 gives one state after the contraction** at either dart of the centre. -/
theorem m2_afterMove (laws : KitLaws Kt letters decs) (st : OState D) (hst : OpenInv Kt letters decs PM st) (d : D)
    (move : M2At st.S st.markedP d) :
    AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsVertexContraction st.S K d) 0 fun _ => True := by
  rcases black_or_left st move.1 with hd | hd
  · exact m2_after laws hst move hd
  · obtain ⟨K, st₁, hK, hon, hinv, hbl, hv⟩ := m2_after laws hst (move.other hst.inv.sel.markedVertex) hd
    exact ⟨K, st₁, hK.of_left move.1, hon, hinv, hbl, hv⟩

end M2

/-! ### Black bigons -/

section Bigon

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : PlaneMaps Kt.dim ℂ}

/-- The shape of the cut of a bigon move. -/
theorem bigon_shape {S : PermutationSystem D} {outer : D → Prop} {d' d : D} (C : S.CheckerboardColouring)
    (move : BigonAt S outer d') (h : d' = d) : IsEdgeDeletion S (move.cut C) d (facePerm S d) := by
  subst h
  exact ⟨move.cut_flag_iff C, move.cut_left_firstReturn C⟩

/-- The shape of the cut of a separating bigon move. -/
theorem outerBigon_shape {S : PermutationSystem D} {C : S.CheckerboardColouring} {outer marked : D → Prop}
    {d' d : D} (move : OuterBigonAt S C outer marked d') (h : d' = d) :
    IsEdgeDeletion S (move.cut C) d (facePerm S d) := by
  subst h
  exact ⟨fun x => (move.cut_flag_iff C x).trans ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₂, h₄, h₁, h₃⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₃, h₁, h₄, h₂⟩⟩, move.cut_left_firstReturn C⟩

/-- **A black bigon whose first opposite face is outer**: one state after the deletion of its two edges. -/
theorem bb_after_out₁ (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : BigonAt st.S st.OuterP e) (hb : st.C.faceColour e = true) (hs : st.C.shore e = false)
    (hout₁ : st.OuterP (st.S.right e)) (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e))) :
    AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsEdgeDeletion st.S K e (facePerm st.S e)) 1
      fun _ => True := by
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
  obtain ⟨A, B, ho, ho'⟩ := dat.outer_split inv₁ move₁ fresh
  have shape := bigon_shape (st.bbNormO₁ e).C move₁ hple
  refine ⟨move₁.cut (st.bbNormO₁ e).C,
    (st.bbNormO₁ e).bbNextG pl Kt (move₁.cut (st.bbNormO₁ e).C) pl.restW ((st.bbNormO₁ e).bbPieces₁ pl)
      ((st.bbNormO₁ e).bbOuterMap₁ pl (itemLegs A).length), shape, onCutOf_onCut (st.bbNormO₁ e) _ _, ?_, ?_,
    fun m₁ m₂ _ _ => ?_⟩
  · exact ⟨inv₁.bbOut₁ dat move₁ laws fresh ho (ho' _ _),
      OState.MarksOnce.bbOut₁ move₁ (OState.MarksOnce.bbNormO₁ hst.inv hb hout₁ hout₂ hst.marks) ho (ho' _ _),
      OState.RootsFirst.bbNextG (OState.RootsFirst.bbNormO₁ hst.roots) fun _ ht => mem_tree_of_replaceFace ht,
      hst.supply⟩
  · rw [dat.bb_blacks_length, hst.inv.bbNormO₁_blacks_length hb]
  · rw [pow_one, ← OState.value_bbNormO₁ hst.inv hb hout₁ hout₂ laws,
      dat.toBBCore.value_bbNextG inv₁ move₁.bbCut laws fresh (dat.region inv₁ move₁ fresh ho (ho' _ _))]

/-- **A black bigon whose second opposite face is outer**: one state after the deletion of its two edges. -/
theorem bb_after_out₂ (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : BigonAt st.S st.OuterP e) (hb : st.C.faceColour e = true) (hs : st.C.shore e = false)
    (hout₁ : ¬ st.OuterP (st.S.right e)) (hout₂ : st.OuterP (st.S.right (facePerm st.S e))) :
    AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsEdgeDeletion st.S K e (facePerm st.S e)) 1
      fun _ => True := by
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
  obtain ⟨A, B, ho, ho'⟩ := dat.outer_split inv₁ move₁ fresh
  have shape := bigon_shape (st.bbNormO₂ e).C move₁ hple
  refine ⟨move₁.cut (st.bbNormO₂ e).C,
    (st.bbNormO₂ e).bbNextG pl Kt (move₁.cut (st.bbNormO₂ e).C) pl.restW ((st.bbNormO₂ e).bbPieces₂ pl)
      ((st.bbNormO₂ e).bbOuterMap₂ pl (itemLegs A).length), shape, onCutOf_onCut (st.bbNormO₂ e) _ _, ?_, ?_,
    fun m₁ m₂ _ _ => ?_⟩
  · exact ⟨inv₁.bbOut₂ dat move₁ laws fresh ho (ho' _ _),
      OState.MarksOnce.bbOut₂ move₁ (OState.MarksOnce.bbNormO₂ hst.inv hb hout₁ hst.marks) ho (ho' _ _),
      OState.RootsFirst.bbNextG (OState.RootsFirst.bbNormO₂ hst.roots) fun _ ht => mem_tree_of_replaceFace ht,
      hst.supply⟩
  · rw [dat.bb_blacks_length, hst.inv.bbNormO₂_blacks_length hb]
  · rw [pow_one, ← OState.value_bbNormO₂ hst.inv hb hout₁ laws,
      dat.toBBCore.value_bbNextG inv₁ move₁.bbCut laws fresh (dat.region inv₁ move₁ fresh ho (ho' _ _))]

/-- **A black bigon with both opposite faces inner**: one state after the deletion of its two edges. -/
theorem bb_after_inner (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : BigonAt st.S st.OuterP e) (hb : st.C.faceColour e = true) (hs : st.C.shore e = false)
    (hout₁ : ¬ st.OuterP (st.S.right e)) (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e))) :
    AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsEdgeDeletion st.S K e (facePerm st.S e)) 1
      fun _ => True := by
  have inv₁ := hst.inv.bbNorm move hb hout₁ hout₂
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_data move hb hout₁ hout₂ hs
  obtain ⟨pl, hpl, dat, fresh⟩ := BBFresh.exists_of_supply inv₁ dat₀ hst.supply
  have move₁ : BigonAt (st.bbNorm e).S (st.bbNorm e).OuterP pl.e₁ := by
    rw [hpl, hpl₀]
    exact move
  have shape := bigon_shape (st.bbNorm e).C move₁ (hpl.trans hpl₀)
  refine ⟨move₁.cut (st.bbNorm e).C, (st.bbNorm e).bbNext Kt move₁, shape, onCutOf_onCut (st.bbNorm e) _ _, ?_, ?_,
    fun m₁ m₂ _ _ => ?_⟩
  · exact ⟨inv₁.bbNext dat move₁ laws fresh,
      OState.MarksOnce.bbNext inv₁ dat move₁ (OState.MarksOnce.bbNorm hst.marks),
      OState.RootsFirst.bbNext move₁ (OState.RootsFirst.bbNorm hst.roots), hst.supply⟩
  · rw [dat.bb_blacks_length, hst.inv.bbNorm_blacks_length hb]
  · rw [pow_one, ← OState.value_bbNorm hst.inv move hb hout₁ hout₂ laws, OState.value_bbNext inv₁ dat move₁ laws fresh]

/-- **A black bigon gives one state after the deletion of its two edges.** -/
theorem bb_afterMove (laws : KitLaws Kt letters decs) (st : OState D) (hst : OpenInv Kt letters decs PM st) (d : D)
    (move : BigonAt st.S st.OuterP d) (hb : st.C.faceColour d = true) :
    AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsEdgeDeletion st.S K d (facePerm st.S d)) 1
      fun _ => True := by
  have key : ∀ e, BigonAt st.S st.OuterP e → st.C.faceColour e = true → st.C.shore e = false →
      AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsEdgeDeletion st.S K e (facePerm st.S e)) 1
        fun _ => True := by
    intro e move' hb' hs
    by_cases h₁ : st.OuterP (st.S.right e) <;> by_cases h₂ : st.OuterP (st.S.right (facePerm st.S e))
    · exact (hst.inv.bb_not_both_outer move' h₁ h₂).elim
    · exact bb_after_out₁ laws hst move' hb' hs h₁ h₂
    · exact bb_after_out₂ laws hst move' hb' hs h₁ h₂
    · exact bb_after_inner laws hst move' hb' hs h₁ h₂
  cases hsd : st.C.shore d
  · exact key d move hb hsd
  · have hs : st.C.shore (facePerm st.S d) = false := by
      show st.C.shore (st.S.left (st.S.right d)) = false
      rw [st.C.shoreAtVertex, st.C.shoreAcrossEdge, hsd, Bool.not_true]
    obtain ⟨K, st₁, hK, rest⟩ := key (facePerm st.S d) (move.next hst.inv.sel.outerFace)
      (by rw [st.C.colourAtFace]; exact hb) hs
    rw [move.1.second_to_first] at hK
    exact ⟨K, st₁, hK.swap, rest⟩

/-- **A separating black bigon whose end has degree two**: one state after the deletion of its two edges. -/
theorem bo_after_detach (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : OuterBigonAt st.S st.C st.OuterP st.markedP e) (hb : st.C.faceColour e = true)
    (hs : st.C.shore e = false) (deg_x : st.S.left e = st.S.right (facePerm st.S e)) :
    AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsEdgeDeletion st.S K e (facePerm st.S e)) 1
      fun m => m < Kt.q := by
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
  obtain ⟨U₁, U₂, V₁, V₂, ho, ho'⟩ := dat.outer_split inv₁ move₁ marks₁ fresh
  have shape := outerBigon_shape move₁ hple
  refine ⟨move₁.cut (st.boNorm e).C,
    (st.boNorm e).bbNextG pl Kt (move₁.cut (st.boNorm e).C) (st.boNorm e).whites ((st.boNorm e).bdPieces pl Kt)
      ((st.boNorm e).bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length), shape,
    onCutOf_onCut (st.boNorm e) _ _, ?_, ?_, fun m₁ m₂ hm₁ hm₂ => ?_⟩
  · exact ⟨inv₁.bdNext dat move₁ laws marks₁ fresh ho (ho' _ _),
      OState.MarksOnce.bdNext move₁ marks₁ ho (ho' _ _),
      OState.RootsFirst.bdNext inv₁ dat move₁ marks₁, hst.supply⟩
  · rw [dat.bb_blacks_length, hst.inv.boNorm_blacks_length hb]
  · rw [pow_one, ← OState.value_boNorm hst.inv hb laws,
      OState.value_bdNext inv₁ dat move₁ laws marks₁ fresh ho (ho' _ _) hm₁ hm₂]

/-- **A separating black bigon whose ends keep edges**: one state after the deletion of its two edges. -/
theorem bo_after_keep (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : OuterBigonAt st.S st.C st.OuterP st.markedP e) (hb : st.C.faceColour e = true)
    (hs : st.C.shore e = false) (deg_x : st.S.left e ≠ st.S.right (facePerm st.S e)) :
    AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsEdgeDeletion st.S K e (facePerm st.S e)) 1
      fun _ => True := by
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
  obtain ⟨U₁, U₂, V₁, V₂, ho, ho'⟩ := dat.outer_split inv₁ move₁ marks₁ fresh
  have shape := outerBigon_shape move₁ hple
  refine ⟨move₁.cut (st.boNorm e).C,
    (st.boNorm e).bbNextG pl Kt (move₁.cut (st.boNorm e).C) (st.boNorm e).whites ((st.boNorm e).boPieces pl Kt)
      ((st.boNorm e).boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length), shape,
    onCutOf_onCut (st.boNorm e) _ _, ?_, ?_, fun m₁ m₂ _ _ => ?_⟩
  · exact ⟨inv₁.boNext dat move₁ laws marks₁ fresh ho (ho' _ _),
      OState.MarksOnce.boNext move₁ marks₁ ho (ho' _ _),
      OState.RootsFirst.bbNextG (OState.RootsFirst.boNorm hst.roots) fun _ ht =>
        mem_tree_of_splitFace ((st.boNorm e).boSides_trees pl Kt) ht,
      hst.supply⟩
  · rw [dat.bb_blacks_length, hst.inv.boNorm_blacks_length hb]
  · rw [pow_one, ← OState.value_boNorm hst.inv hb laws,
      dat.toBBCore.value_bbNextG inv₁ move₁.bbCut laws fresh (dat.region inv₁ move₁ marks₁ fresh ho (ho' _ _))]

/-- **A separating black bigon gives one state after the deletion of its two edges**, at mark colours below `q`. -/
theorem bo_afterMove (laws : KitLaws Kt letters decs) (st : OState D) (hst : OpenInv Kt letters decs PM st) (d : D)
    (move : OuterBigonAt st.S st.C st.OuterP st.markedP d) :
    AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsEdgeDeletion st.S K d (facePerm st.S d)) 1
      fun m => m < Kt.q := by
  have key : ∀ e, OuterBigonAt st.S st.C st.OuterP st.markedP e → st.C.shore e = false →
      AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsEdgeDeletion st.S K e (facePerm st.S e)) 1
        fun m => m < Kt.q := by
    intro e move' hs
    by_cases deg_x : st.S.left e = st.S.right (facePerm st.S e)
    · exact bo_after_detach laws hst move' move'.2.1 hs deg_x
    · obtain ⟨K, st₁, hK, hon, hinv, hbl, hv⟩ := bo_after_keep laws hst move' move'.2.1 hs deg_x
      exact ⟨K, st₁, hK, hon, hinv, hbl, fun m₁ m₂ _ _ => hv m₁ m₂ trivial trivial⟩
  cases hsd : st.C.shore d
  · exact key d move hsd
  · have hs : st.C.shore (facePerm st.S d) = false := by
      show st.C.shore (st.S.left (st.S.right d)) = false
      rw [st.C.shoreAtVertex, st.C.shoreAcrossEdge, hsd, Bool.not_true]
    obtain ⟨K, st₁, hK, rest⟩ := key (facePerm st.S d) move.next hs
    rw [move.1.second_to_first] at hK
    exact ⟨K, st₁, hK.swap, rest⟩

end Bigon

/-! ### Black doubled leaves -/

section Leaf

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- The shape of the cut of a leaf move. -/
theorem leaf_shape {D : Type} [Fintype D] [DecidableEq D] {S : PermutationSystem D} {outer marked : D → Prop}
    {d' d : D} (C : S.CheckerboardColouring) (move : LeafAt S outer marked d') (h : d' = d) :
    IsEdgeDeletion S (move.cut C) d (S.left d) := by
  subst h
  exact ⟨move.cut_flag_iff C, leaf_firstReturn C move⟩

/-- **The black leaf petal at `x`**: one state after the deletion of the leaf. -/
theorem lx_after (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (hst : OpenInv Kt letters decs PM st) {d : D}
    (move : LeafAt st.S st.OuterP st.markedP d) {pl : BBPlan D}
    (base : BBBase st pl) (hu : st.blU pl false = d) (hsh : BLShapeX st pl) (hf : BLFace st pl false) :
    AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsEdgeDeletion st.S K d (st.S.left d)) 1
      fun m => m < Kt.q := by
  obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := base.exists_names hst.inv hst.supply
  set pl' : BBPlan D := { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }
  have dat : BDCore st pl' := ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2⟩
  have hu' : st.blU pl' false = d := hu
  have move' : LeafAt st.S st.OuterP st.markedP (st.blU pl' false) := by
    rw [hu']
    exact move
  have shape := leaf_shape st.C move' hu'
  unfold BLFace at hf
  rcases hf with hWi | hWo
  · have datI : LXData st pl' := ⟨dat, hWi⟩
    refine ⟨move'.cut st.C, st.lxNext Kt move', shape, onCutOf_onCut st _ _,
      hst.lxNext datI move' laws hcl fresh, ?_, fun m₁ m₂ _ _ => ?_⟩
    · exact dat.toBBBase.bb_blacks_length (Kt := Kt) (K := move'.cut st.C) (ws := st.lxWs pl' Kt)
        (ps := st.pieces) (om := st.outerMap)
    · rw [pow_one]
      exact OState.value_lxNext hst.inv datI move' laws fresh move'.2.1 m₁ m₂
  · refine ⟨move'.cut st.C, st.lxoNext Kt move', shape, onCutOf_onCut st _ _,
      hst.lxoNext dat hWo move' laws hcl fresh, ?_, fun m₁ m₂ _ _ => ?_⟩
    · exact dat.toBBBase.bb_blacks_length (Kt := Kt) (K := move'.cut st.C) (ws := st.whites) (ps := st.pieces)
        (om := st.blOM pl' Kt false (move'.cut st.C) st.whites)
    · rw [pow_one]
      exact OState.value_lxoNext hst.inv dat hWo move' laws fresh move'.2.1 m₁ m₂

/-- **The black leaf petal at `y`**: one state after the deletion of the leaf. -/
theorem ly_after (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (hst : OpenInv Kt letters decs PM st) {d : D}
    (move : LeafAt st.S st.OuterP st.markedP d) {pl : BBPlan D}
    (base : BBBase st pl) (hu : st.blU pl true = d) (hsh : BLShapeY st pl) (hf : BLFace st pl true) :
    AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsEdgeDeletion st.S K d (st.S.left d)) 1
      fun m => m < Kt.q := by
  subst hu
  obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := base.exists_names hst.inv hst.supply
  have dat : LYCore st { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } :=
    ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2⟩
  have move' : LeafAt st.S st.OuterP st.markedP
      (st.blU { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } true) := move
  have shape : IsEdgeDeletion st.S (move'.cut st.C) (st.blU pl true) (st.S.left (st.blU pl true)) :=
    leaf_shape st.C move' rfl
  rcases hf with hW | hWo
  · have datW : LYData st { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } := ⟨dat, hW⟩
    refine ⟨move'.cut st.C, st.lyNext Kt move', shape, onCutOf_onCut st _ _,
      hst.lyNext datW move' laws hcl fresh, dat.toBBBase.bl_blacks_length, fun m₁ m₂ _ _ => ?_⟩
    rw [pow_one]
    exact OState.value_lyNext hst.inv datW move' laws fresh move'.2.1 m₁ m₂
  · refine ⟨move'.cut st.C, st.lyoNext Kt move', shape, onCutOf_onCut st _ _,
      hst.lyoNext dat hWo move' laws hcl fresh, dat.toBBBase.bl_blacks_length, fun m₁ m₂ _ _ => ?_⟩
    rw [pow_one]
    exact OState.value_lyoNext hst.inv dat hWo move' laws fresh move'.2.1 m₁ m₂

/-- **The black leaf petal whose two ends have degree two**: one state after the deletion of the leaf. -/
theorem lyd_after (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (hst : OpenInv Kt letters decs PM st) {d : D}
    (move : LeafAt st.S st.OuterP st.markedP d) {pl : BBPlan D}
    (base : BBBase st pl) (hu : st.blU pl true = d) (hsh : BLShapeYD st pl)
    (hW : Piece.face [st.S.right (st.blU pl true), st.blR pl true] ∈ st.pieces) :
    AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsEdgeDeletion st.S K d (st.S.left d)) 1
      fun m => m < Kt.q := by
  subst hu
  obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := base.exists_names hst.inv hst.supply
  have dat : LYDCore st { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } :=
    ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2.1, hsh.2.2, hW⟩
  have move' : LeafAt st.S st.OuterP st.markedP
      (st.blU { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } true) := move
  have shape : IsEdgeDeletion st.S (move'.cut st.C) (st.blU pl true) (st.S.left (st.blU pl true)) :=
    leaf_shape st.C move' rfl
  refine ⟨move'.cut st.C, st.lydNext Kt move', shape, onCutOf_onCut st _ _,
    hst.lydNext dat move' laws hcl fresh, dat.toBBBase.bl_blacks_length, fun m₁ m₂ hm₁ hm₂ => ?_⟩
  rw [pow_one]
  exact OState.value_lydNext hst.inv dat move' laws fresh move'.2.1 hst.marks hm₁ hm₂

/-- **A black doubled leaf gives one state after the deletion of the leaf**, at mark colours below `q`: the state
is read in the normal form for the shore of `d`, which keeps the map, the value, the invariant and the number of black
faces, and there the leaf has one of three shapes. -/
theorem bl_afterMove (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (hst : OpenInv Kt letters decs PM st) (d : D)
    (move : LeafAt st.S st.OuterP st.markedP d) (hb : st.C.faceColour d = true) :
    AfterMove Kt (OpenInv Kt letters decs PM) st (fun K => IsEdgeDeletion st.S K d (st.S.left d)) 1
      fun m => m < Kt.q := by
  set s := st.C.shore d with hs
  have hb' : st.C.faceColour (blE st.S d s) = true := by rw [move.colour_blE st.C s]; exact hb
  have hst' : OpenInv Kt letters decs PM (st.blNorm d s) :=
    ⟨hst.inv.blNorm hb', hst.marks.blNorm hst.inv hb', hst.roots.blNorm, hst.supply⟩
  have move' := LeafAt.blNorm hst.inv hb' move
  have hv : ∀ m₁ m₂, (st.blNorm d s).value Kt m₁ m₂ = st.value Kt m₁ m₂ := fun m₁ m₂ =>
    OState.value_blNorm hst.inv hb' laws m₁ m₂
  have hbl := hst.inv.blNorm_blacks_length hb'
  obtain ⟨pl, -, hu, base, shape⟩ := hst.inv.bl_normal move hb hs.symm
  have after : AfterMove Kt (OpenInv Kt letters decs PM) (st.blNorm d s)
      (fun K => IsEdgeDeletion (st.blNorm d s).S K d ((st.blNorm d s).S.left d)) 1 fun m => m < Kt.q := by
    rcases shape with ⟨e, hsh, hf⟩ | ⟨e, hsh, hf⟩ | ⟨e, hsh, hf⟩
    · rw [e] at hu
      exact lx_after laws hcl _ hst' move' base hu hsh hf
    · rw [e] at hu
      exact ly_after laws hcl _ hst' move' base hu hsh hf
    · rw [e] at hu hf
      exact lyd_after laws hcl _ hst' move' base hu hsh hf
  obtain ⟨K, st₁, hK, hon, hinv, hbl₁, hv₁⟩ := after
  exact ⟨K, st₁, hK, hon, hinv, hbl₁.trans hbl, fun m₁ m₂ h₁ h₂ => (hv m₁ m₂).symm.trans (hv₁ m₁ m₂ h₁ h₂)⟩

end Leaf

end SymPlGH.Paper.MovesFull

namespace SymPlGH.Paper.PrintedFirstB

open SymPlGH.Decision.Even.Open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.MovesFull
open SymPlGH.Decision.Even (PlaneMaps)

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **Lemma 14.8 (contraction)**, in the printed form, on the states of the diagrams: let a state with the
invariant have an unprotected vertex of degree two with two distinct neighbours (the move M2 at a dart `d` of its
centre). Then there is one state `D₁` with the invariant whose map is that of the state with the vertex contracted
(`IsVertexContraction`), with the colours of the old darts, with as many black faces, and `Z(D) = Z(D₁)` at all
colours of the marks. -/
theorem lemma_14_8_full (laws : KitLaws Kt letters decs) {D : Type} [Fintype D] [DecidableEq D] (st : OState D)
    (hst : OpenInv Kt letters decs PM st) (d : D) (move : M2At st.S st.markedP d) :
    ∃ (K : OpenCut st.S st.C) (st₁ : OState K.Dart), IsVertexContraction st.S K d ∧ OnCutOf st K st₁ ∧
      OpenInv Kt letters decs PM st₁ ∧ st₁.blacks.length = st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = st₁.value Kt m₁ m₂ := by
  obtain ⟨K, st₁, hK, hon, hinv, hbl, hv⟩ := m2_afterMove laws st hst d move
  exact ⟨K, st₁, hK, hon, hinv, hbl, fun m₁ m₂ => by rw [hv m₁ m₂ trivial trivial, pow_zero, one_mul]⟩

/-- **Lemma 14.8 (contraction).** The printed statement: `lemma_14_8_full`. -/
alias lemma_14_8_printed := lemma_14_8_full

/-- **Lemma 14.9 (the shaded bigon)**, in the printed form, on the states of the diagrams, for a wire system with
base vectors whose closed trees are plane. (a) At a shaded bigon whose two edges have different faces on their other
sides, at a dart `d` of the bigon, there is one state `D₁` with the invariant on the graph with the two edges deleted
(`IsEdgeDeletion` at `d` and `φ d`), with one black face fewer, and `Z(D) = n^{-1} Z(D₁)` at all colours of the marks;
the same holds at a separating bigon, at the colours of the marks below `n`. (b) The same holds for a doubled leaf at
`d` that is not protected and whose bigon is shaded and not the outer face, on the graph with the leaf deleted
(`IsEdgeDeletion` at `d` and `left d`), at the colours of the marks below `n`. -/
theorem lemma_14_9_full (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM) :
    -- (a)
    (∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D), OpenInv Kt letters decs PM st → ∀ d : D,
      BigonAt st.S st.OuterP d → st.C.faceColour d = true →
      ∃ (K : OpenCut st.S st.C) (st₁ : OState K.Dart), IsEdgeDeletion st.S K d (facePerm st.S d) ∧
        OnCutOf st K st₁ ∧ OpenInv Kt letters decs PM st₁ ∧ st₁.blacks.length + 1 = st.blacks.length ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * st₁.value Kt m₁ m₂) ∧
    (∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D), OpenInv Kt letters decs PM st → ∀ d : D,
      OuterBigonAt st.S st.C st.OuterP st.markedP d →
      ∃ (K : OpenCut st.S st.C) (st₁ : OState K.Dart), IsEdgeDeletion st.S K d (facePerm st.S d) ∧
        OnCutOf st K st₁ ∧ OpenInv Kt letters decs PM st₁ ∧ st₁.blacks.length + 1 = st.blacks.length ∧
        ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q → st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * st₁.value Kt m₁ m₂) ∧
    -- (b)
    (∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D), OpenInv Kt letters decs PM st → ∀ d : D,
      LeafAt st.S st.OuterP st.markedP d → st.C.faceColour d = true →
      ∃ (K : OpenCut st.S st.C) (st₁ : OState K.Dart), IsEdgeDeletion st.S K d (st.S.left d) ∧
        OnCutOf st K st₁ ∧ OpenInv Kt letters decs PM st₁ ∧ st₁.blacks.length + 1 = st.blacks.length ∧
        ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q → st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * st₁.value Kt m₁ m₂) := by
  refine ⟨fun st hst d move hb => ?_, fun st hst d move => ?_, fun st hst d move hb => ?_⟩
  · obtain ⟨K, st₁, hK, hon, hinv, hbl, hv⟩ := bb_afterMove laws st hst d move hb
    exact ⟨K, st₁, hK, hon, hinv, hbl, fun m₁ m₂ => by rw [hv m₁ m₂ trivial trivial, pow_one]⟩
  · obtain ⟨K, st₁, hK, hon, hinv, hbl, hv⟩ := bo_afterMove laws st hst d move
    exact ⟨K, st₁, hK, hon, hinv, hbl, fun m₁ m₂ h₁ h₂ => by rw [hv m₁ m₂ h₁ h₂, pow_one]⟩
  · obtain ⟨K, st₁, hK, hon, hinv, hbl, hv⟩ := bl_afterMove laws hcl st hst d move hb
    exact ⟨K, st₁, hK, hon, hinv, hbl, fun m₁ m₂ h₁ h₂ => by rw [hv m₁ m₂ h₁ h₂, pow_one]⟩

/-- **Lemma 14.9 (the shaded bigon).** The printed statement: `lemma_14_9_full`. -/
alias lemma_14_9_printed := lemma_14_9_full

end SymPlGH.Paper.PrintedFirstB
