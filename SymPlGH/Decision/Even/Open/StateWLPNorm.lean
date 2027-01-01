module

public import SymPlGH.Decision.Even.Open.StateWBStep

/-!
# A white leaf petal of the open state and its normal form

The unshaded doubled leaf (Lemma 14.11), on the open state. A white leaf petal at `d` (`WLPAt`): the vertex `u` of `d`
has the two darts `d` and `left d`, both edges end at the hub `x`, at `right d` and `right (left d)`, and bound the
white face `[d, right (left d)]`, the petal, other than the outer face. The black face `F` of `right d` holds, in host
order, the corner `P_i` of the hub at `left⁻¹ (right d)`, the fringes of `right d`, the corner of `u` at `d`, the
fringes of `left d`, and the corner `P_j` of the hub at `right (left d)`. The hub has a third dart
(`LeafAt.hub_moved_of_white`).

The normal form (`WLPAt.clear`) roots the hub at `P_j`, makes its root tree bare and moves the grafts of the petal
sector to the fringes of `left d`: the hub tree is one COPY vertex whose first child is the stack on the leaf of
`P_i`, and the white corner of the petal at the hub reads the first sides of that stack.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **A white leaf petal of a state at `d`** (`LeafAt` with a white face of `d`). -/
structure WLPAt (st : OState D) (d : D) : Prop where
  move : LeafAt st.S st.OuterP st.markedP d
  white : st.C.faceColour d = false

namespace WLPAt

variable {st : OState D} {d : D} (h : WLPAt st d)

include h in
/-- Two left moves fix the dart. -/
theorem left_left : st.S.left (st.S.left d) = d := h.move.1.second_to_first

include h in
/-- The left move does not fix the dart. -/
theorem left_ne : st.S.left d ≠ d := h.move.1.distinct.symm

include h in
/-- The two ends of the petal at the hub are consecutive: `left (right d) = right (left d)`. -/
theorem hub : st.S.left (st.S.right d) = st.S.right (st.S.left d) := h.move.2.2.1

include h in
/-- The petal is the face `[d, right (left d)]`. -/
theorem phi_d : facePerm st.S d = st.S.right (st.S.left d) := h.hub

include h in
/-- The face permutation sends the right neighbour of the left neighbour back to the dart. -/
theorem phi_phi : facePerm st.S (st.S.right (st.S.left d)) = d := by
  show st.S.left (st.S.right (st.S.right (st.S.left d))) = d
  rw [st.C.pairInvolutive, h.left_left]

include h in
/-- The dart is black. -/
theorem black_d : st.black d = true := by
  unfold OState.black
  rw [WBAt.colour_left, h.white]
  rfl

include h in
/-- The left neighbour of the dart is white. -/
theorem white_left : st.black (st.S.left d) = false := by
  unfold OState.black
  rw [h.left_left, h.white]

include h in
/-- The corner of the hub in the petal is white. -/
theorem white_r₁ : st.black (st.S.right d) = false := by
  unfold OState.black
  rw [h.hub, ← h.phi_d, st.C.colourAtFace, h.white]

include h in
/-- The corner `P_j` of the hub at `right (left d)` is black. -/
theorem black_r₂ : st.black (st.S.right (st.S.left d)) = true := by
  unfold OState.black
  rw [WBAt.colour_left, ← h.phi_d, st.C.colourAtFace, h.white]
  rfl

include h in
/-- The corner `P_i` of the hub at `left⁻¹ (right d)` is black. -/
theorem black_ki : st.black (st.S.left⁻¹ (st.S.right d)) = true := by
  unfold OState.black
  rw [WBAt.left_left_inv, st.C.colourAcrossEdge, h.white]
  rfl

include h in
/-- The pairs of `d` and of its left neighbour differ. -/
theorem ne_r₁_r₂ : st.S.right d ≠ st.S.right (st.S.left d) := by
  intro e
  have h₁ := h.white_r₁
  rw [e, h.black_r₂] at h₁
  exact absurd h₁ (by decide)

include h in
/-- The darts of the petal. -/
theorem sameCycle_iff (x : D) :
    (facePerm st.S).SameCycle d x ↔ x = d ∨ x = st.S.right (st.S.left d) := by
  have hne : facePerm st.S d ≠ d := by
    rw [h.phi_d]
    intro e
    have h₂ := congrArg st.C.shore e
    rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex] at h₂
    cases hc : st.C.shore d <;> rw [hc] at h₂ <;> exact absurd h₂ (by decide)
  have hc : TwoDartCycle (facePerm st.S) d := ⟨hne.symm, rfl, by rw [h.phi_d]; exact h.phi_phi⟩
  rw [hc.sameCycle_iff, h.phi_d]

end WLPAt

/-! ### The normal form at the hub -/

/-- **The roots for a white leaf petal at `d`**: `right (left d)` at the hub, the old roots elsewhere. -/
def wlpRoots (S : PermutationSystem D) (d : D) (v : VRec D) : D :=
  if S.right (S.left d) ∈ v.root :: v.ds then S.right (S.left d) else v.root

/-- **The state re-rooted for a white leaf petal at `d`.** -/
def OState.wlpRooted (st : OState D) (d : D) : OState D := st.reroot (wlpRoots st.S d)

/-! ### The cleared hub of a white leaf petal, as a definition -/

namespace OState

/-- **The record of the hub** after re-rooting at `P_j = right (left d)`: its darts after the first two, and its
tree. -/
def wlpRecH (st : OState D) (d : D) : List D × CTree :=
  @Classical.epsilon _ ⟨([], .leaf 0)⟩ fun p =>
    (⟨st.S.right (st.S.left d), st.S.right d :: st.S.left⁻¹ (st.S.right d) :: p.1, p.2⟩ : VRec D) ∈ (st.wlpRooted d).verts

/-- **The tree of the vertex of the petal** after re-rooting. -/
def wlpTreeU (st : OState D) (d : D) : CTree :=
  @Classical.epsilon _ ⟨.leaf 0⟩ fun T => (⟨d, [st.S.left d], T⟩ : VRec D) ∈ (st.wlpRooted d).verts

/-- The darts of the record of the hub. -/
def wlpDsH (st : OState D) (d : D) : List D := st.S.right d :: st.S.left⁻¹ (st.S.right d) :: (st.wlpRecH d).1

/-- **The hub tree made bare** (with the fresh names `freshBlock` at its gaps). -/
def wlpStage₂ (st : OState D) (d : D) : OState D :=
  (st.wlpRooted d).bigonRootNext (st.S.right (st.S.left d)) (st.wlpDsH d) (st.wlpRecH d).2
    (freshBlock (st.wlpRooted d).ltr (st.wlpRooted d).rootBareAvoid)

/-- The parts of the bare hub tree: grafts, the chain above the leaf of `P_i`, the others. -/
def wlpParts (st : OState D) (d : D) : List CTree × CTree × List CTree :=
  bigonRootParts ((st.wlpRecH d).2.pushNF (freshBlock (st.wlpRooted d).ltr (st.wlpRooted d).rootBareAvoid) [] []).1
    (st.cname (st.S.left⁻¹ (st.S.right d)))

/-- **The cleared state of the white leaf petal at `d`** (Lemma 14.11): re-rooted at `P_j`, the hub tree made bare
and the grafts of the petal sector moved to the fringes. -/
def wlpClear (st : OState D) (d : D) : OState D :=
  (st.wlpStage₂ d).graftOutNext (st.S.right (st.S.left d)) (st.wlpDsH d) (st.wlpParts d).1 ((st.wlpParts d).2.1 :: (st.wlpParts d).2.2)

/-- The stack on the leaf of `P_i` in the cleared state. -/
def wlpPs (st : OState D) (d : D) : StripStack := (st.wlpParts d).2.1.chainStack

end OState

section Clear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D} {d : D}

/-- The chosen roots of the white leaf petal are black. -/
theorem wlpRoots_black (inv : StateInv Kt letters decs PM st) (h : WLPAt st d) :
    ∀ v ∈ st.verts, wlpRoots st.S d v ∈ v.ds → st.black (wlpRoots st.S d v) = true := by
  intro v hv _
  unfold wlpRoots
  split_ifs
  · exact h.black_r₂
  · exact inv.root_black hv

/-- Rerooting for a white leaf petal keeps the state invariant. -/
theorem StateInv.wlpRooted (inv : StateInv Kt letters decs PM st) (h : WLPAt st d) :
    StateInv Kt letters decs PM (st.wlpRooted d) := inv.reroot (wlpRoots_black inv h)

/-- Rerooting for a white leaf petal keeps the value of the state. -/
theorem OState.value_wlpRooted (inv : StateInv Kt letters decs PM st) (h : WLPAt st d)
    (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) : (st.wlpRooted d).value Kt m₁ m₂ = st.value Kt m₁ m₂ :=
  OState.value_reroot inv (wlpRoots_black inv h) laws m₁ m₂

/-- Rerooting for a white leaf petal keeps the open invariant. -/
theorem OpenInv.wlpRooted (hst : OpenInv Kt letters decs PM st) (h : WLPAt st d) :
    OpenInv Kt letters decs PM (st.wlpRooted d) :=
  ⟨hst.inv.wlpRooted h, hst.marks.reroot _, hst.roots.reroot _, hst.supply⟩

/-- **The record of the hub after re-rooting**: rooted at `P_j = right (left d)`, its next darts the white corner of
the petal at `right d` and the corner `P_i`. -/
theorem WLPAt.rooted_hub (inv : StateInv Kt letters decs PM st) (h : WLPAt st d) : ∃ (ds : List D) (T : CTree),
    (⟨st.S.right (st.S.left d), st.S.right d :: st.S.left⁻¹ (st.S.right d) :: ds, T⟩ : VRec D) ∈
      (st.wlpRooted d).verts := by
  obtain ⟨v, hv, hxv⟩ := inv.record_exists (st.S.right (st.S.left d))
  have hxv' : st.S.right (st.S.left d) ∈ v.root :: v.ds := by simpa [recordHas] using hxv
  have hmem : v.reroot st.cname (wlpRoots st.S d v) ∈ (st.wlpRooted d).verts := List.mem_map_of_mem hv
  have hr : wlpRoots st.S d v = st.S.right (st.S.left d) := by
    unfold wlpRoots
    rw [ite_eq_left hxv']
  rw [hr] at hmem
  obtain ⟨ds', T, hm⟩ : ∃ (ds' : List D) (T : CTree),
      (⟨st.S.right (st.S.left d), ds', T⟩ : VRec D) ∈ (st.wlpRooted d).verts := by
    by_cases hin : st.S.right (st.S.left d) ∈ v.ds
    · rw [v.reroot_of_mem st.cname _ hin] at hmem
      exact ⟨_, _, hmem⟩
    · rw [v.reroot_of_not_mem st.cname _ hin] at hmem
      have e : st.S.right (st.S.left d) = v.root := by
        rcases List.mem_cons.mp hxv' with e | e
        · exact e
        · exact absurd e hin
      rw [e]
      exact ⟨v.ds, v.tree, hmem⟩
  have cyc := (inv.wlpRooted h).records.vertCycle (st.S.right (st.S.left d), ds') (List.mem_map_of_mem hm)
  have e₁ : st.S.left⁻¹ (st.S.right (st.S.left d)) = st.S.right d := by
    rw [← h.hub]
    exact WBAt.left_inv_left st _
  have h₁ : st.S.left⁻¹ (st.S.right (st.S.left d)) ≠ st.S.right (st.S.left d) := by
    rw [e₁]
    exact h.ne_r₁_r₂
  have h₂ : st.S.left⁻¹ (st.S.left⁻¹ (st.S.right (st.S.left d))) ≠ st.S.right (st.S.left d) := by
    rw [e₁]
    intro e
    apply LeafAt.hub_moved_of_white inv.sel h.move h.white
    rw [← e, WBAt.left_left_inv]
  obtain ⟨rest, hrest⟩ := cyc.cons_cons_cons h₁ h₂
  change ds' = st.S.left⁻¹ (st.S.right (st.S.left d)) :: st.S.left⁻¹ (st.S.left⁻¹ (st.S.right (st.S.left d))) :: rest
    at hrest
  rw [e₁] at hrest
  subst hrest
  exact ⟨rest, T, hm⟩

omit [Fintype D] [DecidableEq D] in
/-- A cycle of two darts lists them in order. -/
theorem IsCycleList.cons_two {p : Equiv.Perm D} {a : D} {l : List D} (h : IsCycleList p (a :: l))
    (h₁ : p a ≠ a) (h₂ : p (p a) = a) : l = [p a] := by
  rcases l with _ | ⟨b, l⟩
  · exfalso
    apply h₁
    have := h.2.2 0 (by simp)
    simpa using this
  · have hb : p a = b := by
      have := h.2.2 0 (by simp)
      have e : (0 + 1) % (a :: b :: l).length = 1 := Nat.mod_eq_of_lt (by simp)
      simp only [e] at this
      simpa using this
    rcases l with _ | ⟨c, l⟩
    · rw [hb]
    · exfalso
      have hc : p b = c := by
        have := h.2.2 1 (by simp)
        have e : (1 + 1) % (a :: b :: c :: l).length = 2 := Nat.mod_eq_of_lt (by simp)
        simp only [e] at this
        simpa using this
      rw [← hb, h₂] at hc
      have nd := h.nodup
      simp only [List.nodup_cons, List.mem_cons, not_or] at nd
      exact nd.1.2.1 hc

/-- **The record of the vertex of the petal**: rooted at `d`, its only other dart `left d`. -/
theorem WLPAt.rooted_u (inv : StateInv Kt letters decs PM st) (h : WLPAt st d) :
    ∃ T : CTree, (⟨d, [st.S.left d], T⟩ : VRec D) ∈ (st.wlpRooted d).verts := by
  obtain ⟨v, hv, hxv⟩ := inv.record_exists d
  have hxv' : d ∈ v.root :: v.ds := by simpa [recordHas] using hxv
  have hhub : st.S.right (st.S.left d) ∉ v.root :: v.ds := by
    intro hm
    have hs := inv.record_sameCycle hv (by simpa [recordHas] using hxv') (by simpa [recordHas] using hm)
    have h₁ := st.C.sameShore_of_sameVertex hs
    rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex] at h₁
    cases hc : st.C.shore d <;> rw [hc] at h₁ <;> exact absurd h₁ (by decide)
  have hmem : v.reroot st.cname (wlpRoots st.S d v) ∈ (st.wlpRooted d).verts := List.mem_map_of_mem hv
  have hr : wlpRoots st.S d v = v.root := by
    unfold wlpRoots
    rw [ite_eq_right hhub]
  rw [hr, v.reroot_of_not_mem st.cname _ (List.nodup_cons.mp (inv.vert_nodup hv)).1] at hmem
  have hroot : v.root = d := by
    rcases List.mem_cons.mp hxv' with e | e
    · exact e.symm
    · -- the root is black, so it is `d`, not `left d`
      have cyc := inv.records.vertCycle (v.root, v.ds) (List.mem_map_of_mem hv)
      have hs : st.S.left⁻¹.SameCycle v.root d := cyc.sameCycle_of_mem List.mem_cons_self (List.mem_cons_of_mem _ e)
      have hs' : st.S.left.SameCycle d v.root := (Equiv.Perm.sameCycle_inv.mp hs).symm
      rcases (h.move.1.sameCycle_iff).mp hs' with e' | e'
      · exact e'
      · exfalso
        have hb := inv.root_black hv
        rw [e', h.white_left] at hb
        exact Bool.false_ne_true hb
  have cyc := inv.records.vertCycle (v.root, v.ds) (List.mem_map_of_mem hv)
  rw [hroot] at cyc
  have hl : st.S.left⁻¹ d = st.S.left d := left_inv_of_left st h.left_left
  have hds := cyc.cons_two (by rw [hl]; exact h.left_ne) (by rw [hl, WBAt.left_inv_left])
  rw [hl] at hds
  refine ⟨v.tree, ?_⟩
  have e : v = ⟨d, [st.S.left d], v.tree⟩ := by
    cases v
    simp only at hroot hds
    rw [hroot, hds]
  rw [← e]
  exact hmem

/-- **The petal is an inner white face**, listed `[d, right (left d)]` or `[right (left d), d]`, and the corner of the
hub in it holds only legs. -/
theorem WLPAt.petal (inv : StateInv Kt letters decs PM st) (h : WLPAt st d) :
    ∃ w ∈ st.whites, (w.ds = [d, st.S.right (st.S.left d)] ∨ w.ds = [st.S.right (st.S.left d), d]) ∧
      ∀ x ∈ st.seg (st.S.right d), ∃ n, x = Sum.inl n := by
  obtain ⟨w, hw, hdw⟩ := inv.mem_whites_of_white h.white h.move.2.2.2
  have cyc := (inv.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1
  have hne : d ≠ st.S.right (st.S.left d) := fun e => by
    have h₂ := congrArg st.C.shore e
    rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex] at h₂
    cases hc : st.C.shore d <;> rw [hc] at h₂ <;> exact absurd h₂ (by decide)
  have hds := eq_pair_of_mem_iff hne cyc.nodup fun x => (cyc.mem_iff hdw x).trans (h.sameCycle_iff x)
  refine ⟨w, hw, hds, ?_⟩
  have hm := inv.inner_marks w hw
  have hin : ∀ x ∈ st.seg (st.S.right d), x ∈ st.deco.reading w.ds := by
    intro x hx
    have e : st.deco.right d = st.S.right d := rfl
    rcases hds with e' | e' <;> rw [e', Deco.reading_pair, e] <;> simp only [List.mem_append] <;> tauto
  intro x hx
  rcases inv.seg_items _ h.white_r₁ x hx with hl | rfl | rfl
  · exact hl
  · exact absurd (hin _ hx) hm.1
  · exact absurd (hin _ hx) hm.2

/-- **The cleared hub, as a definition** (Lemma 14.11): `st.wlpClear d` has the invariant and the value; the hub tree
is one COPY vertex whose first child is the stack `wlpPs` on the leaf of `P_i`; the vertex of the petal keeps its
record; the map, the names of the corners, the black faces and the inner white faces are kept. -/
theorem WLPAt.wlpClear_spec (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st) (h : WLPAt st d) :
    OpenInv Kt letters decs PM (st.wlpClear d) ∧ (∀ m₁ m₂, (st.wlpClear d).value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧
      (st.wlpClear d).base = st.base ∧ (st.wlpClear d).blacks = st.blacks ∧ (st.wlpClear d).cname = st.cname ∧
      (st.wlpClear d).whites.map (·.ds) = st.whites.map (·.ds) ∧
      (⟨st.S.right (st.S.left d), st.wlpDsH d, .copy (CForest.ofList
        (stackOn (st.wlpPs d) (.leaf (st.cname (st.S.left⁻¹ (st.S.right d)))) :: (st.wlpParts d).2.2))⟩ : VRec D) ∈
        (st.wlpClear d).verts ∧
      (⟨d, [st.S.left d], st.wlpTreeU d⟩ : VRec D) ∈ (st.wlpClear d).verts := by
  have inv := hst.inv
  have hst₁ := hst.wlpRooted h
  have hH₁ : (⟨st.S.right (st.S.left d), st.wlpDsH d, (st.wlpRecH d).2⟩ : VRec D) ∈ (st.wlpRooted d).verts := by
    obtain ⟨dsH, T, hm⟩ := h.rooted_hub inv
    exact Classical.epsilon_spec (p := fun p : List D × CTree =>
      (⟨st.S.right (st.S.left d), st.S.right d :: st.S.left⁻¹ (st.S.right d) :: p.1, p.2⟩ : VRec D) ∈ (st.wlpRooted d).verts)
      ⟨(dsH, T), hm⟩
  have hU₁ : (⟨d, [st.S.left d], st.wlpTreeU d⟩ : VRec D) ∈ (st.wlpRooted d).verts := by
    obtain ⟨Tu, hm⟩ := h.rooted_u inv
    exact Classical.epsilon_spec (p := fun T : CTree => (⟨d, [st.S.left d], T⟩ : VRec D) ∈ (st.wlpRooted d).verts)
      ⟨Tu, hm⟩
  obtain ⟨w, hw, -, hlegs⟩ := h.petal inv
  have hne : d ≠ st.S.right (st.S.left d) := fun e => by
    have h₁ := h.white_left
    have h₂ := congrArg st.C.shore e
    rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex] at h₂
    cases hc : st.C.shore d <;> rw [hc] at h₂ <;> exact absurd h₂ (by decide)
  obtain ⟨st₂, gs, ch, rest, est₂, hpp, hst₂, val₂, base₂, blacks₂, whites₂, cname₂, hH₂, hg, hch, oth₂⟩ :=
    hst₁.bigonRootNext_spec laws hH₁ hlegs (freshBlock_spec hst₁.supply _)
  have hU₂ := oth₂ _ hU₁ hne
  obtain ⟨st₃, est₃, hst₃, val₃, base₃, blacks₃, whites₃, cname₃, hH₃, oth₃⟩ := hst₂.graftOutNext_spec laws hH₂ hg
  have hU₃ := oth₃ _ hU₂ hne
  have ech := hch.eq_chainStack
  have hpp' : (gs, ch, rest) = st.wlpParts d := hpp
  have e₃ : st₃ = st.wlpClear d := by
    rw [est₃, est₂]
    show _ = (st.wlpStage₂ d).graftOutNext (st.S.right (st.S.left d)) (st.wlpDsH d) (st.wlpParts d).1
      ((st.wlpParts d).2.1 :: (st.wlpParts d).2.2)
    rw [← hpp']
    rfl
  have eps : ch.chainStack = st.wlpPs d := by
    show _ = (st.wlpParts d).2.1.chainStack
    rw [← hpp']
  have erest : rest = (st.wlpParts d).2.2 := by rw [← hpp']
  subst e₃
  refine ⟨hst₃, fun m₁ m₂ => ?_, base₃.trans base₂, by rw [blacks₃, blacks₂]; rfl,
    cname₃.trans cname₂, by rw [whites₃, whites₂]; rfl, ?_, hU₃⟩
  · rw [val₃, val₂, OState.value_wlpRooted inv h laws]
  · rw [← eps, ← erest]
    rw [ech] at hH₃
    exact hH₃

/-- **The hub of a white leaf petal cleared**: rooted at `P_j`, its root tree made bare and
the grafts of the petal sector moved to the fringes of `left d`, the hub tree is one COPY vertex whose first child is
the stack on the leaf of `P_i`; the vertex of the petal keeps its record; the invariant, the value, the marks, the
map, the names of the corners, the black faces and the inner white faces are kept. -/
theorem WLPAt.clear (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st) (h : WLPAt st d) :
    ∃ (st' : OState D) (dsH : List D) (ps : StripStack) (rest : List CTree) (Tu : CTree),
      OpenInv Kt letters decs PM st' ∧ (∀ m₁ m₂, st'.value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧
      st'.base = st.base ∧ st'.blacks = st.blacks ∧ st'.cname = st.cname ∧
      st'.whites.map (·.ds) = st.whites.map (·.ds) ∧
      (⟨st.S.right (st.S.left d), st.S.right d :: st.S.left⁻¹ (st.S.right d) :: dsH, .copy (CForest.ofList
        (stackOn ps (.leaf (st.cname (st.S.left⁻¹ (st.S.right d)))) :: rest))⟩ : VRec D) ∈ st'.verts ∧
      (⟨d, [st.S.left d], Tu⟩ : VRec D) ∈ st'.verts :=
  ⟨_, _, _, _, _, h.wlpClear_spec laws hst⟩

end Clear

end SymPlGH.Decision.Even.Open
