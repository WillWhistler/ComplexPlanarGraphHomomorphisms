module

public import SymPlGH.Decision.Even.Open.Surgery

/-!
# A vertex tree replaced, with cups in its white corners

Section 14 (clearing strips through COPY vertices,
flattening), with the invariant of the open state: a step of the open reduction that replaces the root tree
of one vertex by a tree whose contour is the old contour with cup blocks inserted. The blocks fall into the white
corners of the vertex (`CupsIn.distrib_darts`), every white map gains the cups read in it (`insertCupsAt`,
`orderCups`), and the new names enter the legs (`OState.vertCups`). The state keeps the invariant
(`StateInv.vertCups`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Alternate

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- **The corners of a vertex alternate**: after its black root, a white corner, then pairs of a black and a white
corner. -/
theorem StateInv.alt_darts {v : VRec D} (hv : v ∈ st.verts) : AltDarts st.black v.ds := by
  have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
    inv.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hb := inv.root_black hv
  have flip : ∀ x, st.black (st.S.left⁻¹ x) = !st.black x := OState.black_leftInv st
  have chain : StepChain (⇑(st.S.left⁻¹)) (v.root :: v.ds) := stepChain_of_step _ fun i hi => by
    have h := cyc.2.2 i (by omega)
    have e : (i + 1) % (v.root :: v.ds).length = i + 1 := Nat.mod_eq_of_lt hi
    simp only [e] at h
    exact h
  have ne : v.ds ≠ [] := by
    intro e
    have := cyc.apply_mem (List.mem_cons_self (a := v.root) (l := v.ds))
    rw [e, List.mem_singleton] at this
    have hf := flip v.root
    rw [this, hb] at hf
    exact absurd hf (by decide)
  refine altDarts_of_chain flip v.root v.ds hb chain (fun h => ?_) ne
  have hl := cyc.apply_getLast
  rw [List.getLast_cons h] at hl
  have hf := flip (v.ds.getLast h)
  rw [hl, hb] at hf
  cases hc : st.black (v.ds.getLast h)
  · rfl
  · rw [hc] at hf; exact absurd hf (by decide)

end Alternate

/-! ### The state -/

namespace OState

variable (st : OState D) (pre post : List (VRec D)) (r : D) (ds : List D) (T' : CTree) (ci' : D → List Item)
  (cups : List (List ℕ × List ℕ))

/-- The records, the white corners and the legs after a vertex tree is replaced. -/
def vertCups₁ : OState D :=
  { st with
    verts := pre ++ ⟨r, ds, T'⟩ :: post
    seg := fun e => if st.black e then st.seg e else ci' e
    legs := st.legs ++ cupNames cups }

/-- **A vertex tree replaced, with cups in its white corners**: the record `⟨r, ds, T⟩` between `pre` and `post` gets
the tree `T'` and its white corners the contents `ci'`, the names of the cups enter the legs, and every white map gains
the cups read in it. -/
def vertCups : OState D :=
  { st.vertCups₁ pre post r ds T' ci' cups with
    whites := st.whites.map fun w => ⟨w.ds,
      insertCupsAt (orderCups (itemLegs ((st.vertCups₁ pre post r ds T' ci' cups).deco.reading w.ds)) cups)
        (itemLegs ((st.vertCups₁ pre post r ds T' ci' cups).deco.reading w.ds)) w.R⟩
    outerMap := insertCupsAt
      (orderCups (itemLegs (st.vertCups₁ pre post r ds T' ci' cups).frame.outerReading) cups)
      (itemLegs (st.vertCups₁ pre post r ds T' ci' cups).frame.outerReading) st.outerMap }

end OState

/-- **The data of a vertex tree replaced with cups**: the record of the vertex, the new contour read corner by corner
(`CupsIn.distrib_darts`), the cups with their letters, new and distinct names, and the facts of the new tree. -/
structure VertCupsData (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ) (st : OState D)
    (pre post : List (VRec D)) (r : D) (ds : List D) (T T' : CTree) (ci' : D → List Item)
    (cx : D → List (List ℕ × List ℕ)) (cups : List (List ℕ × List ℕ)) : Prop where
  verts : st.verts = pre ++ ⟨r, ds, T⟩ :: post
  contour : T'.items = (ds.map ci').flatten
  cupsEq : cups = (ds.map cx).flatten
  corners_in : ∀ x ∈ ds, CupsIn (st.cornerItems x) (ci' x) (cx x)
  corners_off : ∀ x, (x ∉ ds ∨ st.black x = true) → ci' x = st.cornerItems x ∧ cx x = []
  letters_ok : ∀ p ∈ cups, ∃ Y : Word, p.1.map st.ltr = Y ∧ p.2.map st.ltr = Y.map flipLetter
  nodup : (cupNames cups).Nodup
  fresh : ∀ n ∈ st.legs, n ∉ cupNames cups
  tree_ok : T'.WF (Kt.strand (st.C.shore r)) letters ∧
    T'.word (Kt.strand (st.C.shore r)) = st.legWord T'.legs ∧ T'.DecsIn (decs (st.C.shore r))

section Facts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {r : D} {ds : List D}
  {T T' : CTree} {ci' : D → List Item} {cx : D → List (List ℕ × List ℕ)} {cups : List (List ℕ × List ℕ)}
  (dat : VertCupsData Kt letters decs st pre post r ds T T' ci' cx cups)

/-- Replacing a vertex tree with cups keeps the colours of darts. -/
theorem OState.vertCups_black (e : D) : (st.vertCups pre post r ds T' ci' cups).black e = st.black e := rfl

include dat in
/-- The record of the vertex is a record of the state. -/
theorem VertCupsData.mem : (⟨r, ds, T⟩ : VRec D) ∈ st.verts := by
  rw [dat.verts]; exact List.mem_append_right _ List.mem_cons_self

include dat in
/-- The other records are records of the state. -/
theorem VertCupsData.mem_other {u : VRec D} (hu : u ∈ pre ++ post) : u ∈ st.verts := by
  rw [dat.verts]
  rcases List.mem_append.mp hu with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

include inv dat in
/-- The other records hold none of the darts of the vertex. -/
theorem VertCupsData.disjoint {u : VRec D} (hu : u ∈ pre ++ post) {x : D} (hx : x ∈ u.root :: u.ds) :
    x ∉ r :: ds := by
  intro hxd
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  have ne : u ≠ ⟨r, ds, T⟩ := by
    intro e
    rw [e] at hu
    rw [List.nodup_append] at nd
    rcases List.mem_append.mp hu with h | h
    · exact nd.2.2 _ h _ List.mem_cons_self rfl
    · exact (List.nodup_cons.mp nd.2.1).1 h
  exact ne (inv.record_unique _ (dat.mem_other hu) _ dat.mem (decide_eq_true hx) (decide_eq_true hxd))

include dat in
/-- **The white corners after the step**: each is read with the old contents and the blocks of its cups. -/
theorem VertCupsData.seg_cupsIn (e : D) :
    CupsIn (st.seg e) (if st.black e then st.seg e else ci' e) (if st.black e then [] else cx e) := by
  by_cases hb : st.black e = true
  · simp only [hb, ↓reduceIte]
    exact CupsIn.refl _
  · have hw : st.black e = false := by simpa using hb
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
    by_cases hd : e ∈ ds
    · have := dat.corners_in e hd
      simpa only [OState.cornerItems, hw, Bool.false_eq_true, ↓reduceIte] using this
    · obtain ⟨h₁, h₂⟩ := dat.corners_off e (Or.inl hd)
      rw [h₁, h₂]
      simp only [OState.cornerItems, hw, Bool.false_eq_true, ↓reduceIte]
      exact CupsIn.refl _

include inv dat in
/-- The contour of the new tree is the old contour with the blocks inserted. -/
theorem VertCupsData.tree_cupsIn : CupsIn T.items T'.items cups := by
  have hT := inv.items _ dat.mem
  rw [hT, dat.contour, dat.cupsEq]
  clear hT
  have : ∀ (l : List D), (∀ x ∈ l, CupsIn (st.cornerItems x) (ci' x) (cx x)) →
      CupsIn (l.map st.cornerItems).flatten (l.map ci').flatten (l.map cx).flatten := by
    intro l hl
    induction l with
    | nil => exact CupsIn.nil
    | cons x l ih =>
        simp only [List.map_cons, List.flatten_cons]
        exact (hl x List.mem_cons_self).append (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
  exact this ds dat.corners_in

include inv dat in
/-- **The leaves of the new tree** are the old leaves. -/
theorem VertCupsData.leaves : T'.leaves = T.leaves := by
  rw [CTree.leaves_eq_items, CTree.leaves_eq_items]
  exact (dat.tree_cupsIn inv).getRight

include inv dat in
/-- **The new tree carries the marks of the old one.** -/
theorem VertCupsData.marks (m : ℕ) : Sum.inr m ∈ T'.items ↔ Sum.inr m ∈ T.items := by
  have h := (dat.tree_cupsIn inv).getRight
  constructor
  · intro hm
    have : m ∈ T'.items.filterMap Sum.getRight? := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
    rw [h] at this
    obtain ⟨x, hx, hxm⟩ := List.mem_filterMap.mp this
    cases x with
    | inl a => simp at hxm
    | inr a => simp only [Sum.getRight?_inr, Option.some.injEq] at hxm; rw [← hxm]; exact hx
  · intro hm
    have : m ∈ T.items.filterMap Sum.getRight? := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
    rw [← h] at this
    obtain ⟨x, hx, hxm⟩ := List.mem_filterMap.mp this
    cases x with
    | inl a => simp at hxm
    | inr a => simp only [Sum.getRight?_inr, Option.some.injEq] at hxm; rw [← hxm]; exact hx

include dat in
/-- The records of darts are kept. -/
theorem VertCupsData.verts_darts :
    (st.vertCups pre post r ds T' ci' cups).verts.map (fun v => (v.root, v.ds)) =
      st.verts.map (fun v => (v.root, v.ds)) := by
  show (pre ++ ⟨r, ds, T'⟩ :: post).map _ = _
  rw [dat.verts]
  simp

include dat in
/-- **The corner contents after the step**: the old ones off the vertex, the new contour at the vertex. -/
theorem VertCupsData.cornerItems (x : D) :
    (st.vertCups pre post r ds T' ci' cups).cornerItems x = (if x ∈ ds then ci' x else st.cornerItems x) := by
  show (if st.black x then [Sum.inr (st.cname x)] else (if st.black x then st.seg x else ci' x)) = _
  by_cases hb : st.black x = true
  · simp only [hb, ↓reduceIte]
    by_cases hx : x ∈ ds
    · rw [ite_eq_left hx, (dat.corners_off x (Or.inr hb)).1]
      simp only [OState.cornerItems, hb, ↓reduceIte]
    · rw [ite_eq_right hx]
      simp only [OState.cornerItems, hb, ↓reduceIte]
  · have hw : st.black x = false := by simpa using hb
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
    by_cases hx : x ∈ ds
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx, (dat.corners_off x (Or.inl hx)).1]

include inv dat in
/-- **The contours of the trees after the step** are read by their corners. -/
theorem VertCupsData.items : ∀ u ∈ (st.vertCups pre post r ds T' ci' cups).verts,
    u.tree.items = (u.ds.map (st.vertCups pre post r ds T' ci' cups).cornerItems).flatten := by
  intro u hu
  change u ∈ pre ++ ⟨r, ds, T'⟩ :: post at hu
  rcases List.mem_append.mp hu with h | h
  · have hm : u ∈ pre ++ post := List.mem_append_left _ h
    rw [inv.items u (dat.mem_other hm)]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    rw [dat.cornerItems x, ite_eq_right fun hxd => dat.disjoint inv hm (List.mem_cons_of_mem _ hx)
      (List.mem_cons_of_mem _ hxd)]
  rcases List.mem_cons.mp h with rfl | h
  · show T'.items = _
    rw [dat.contour]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    rw [dat.cornerItems x, ite_eq_left hx]
  · have hm : u ∈ pre ++ post := List.mem_append_right _ h
    rw [inv.items u (dat.mem_other hm)]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    rw [dat.cornerItems x, ite_eq_right fun hxd => dat.disjoint inv hm (List.mem_cons_of_mem _ hx)
      (List.mem_cons_of_mem _ hxd)]

include inv dat in
/-- **The white corners after the step hold legs and marks only.** -/
theorem VertCupsData.seg_items : ∀ e, (st.vertCups pre post r ds T' ci' cups).black e = false →
    ∀ x ∈ (st.vertCups pre post r ds T' ci' cups).seg e,
      (∃ n, x = Sum.inl n) ∨ x = Sum.inr markOne ∨ x = Sum.inr markTwo := by
  intro e he x hx
  rw [OState.vertCups_black] at he
  have h := dat.seg_cupsIn e
  rcases h.mem_or_leg x hx with h' | h'
  · exact inv.seg_items e he x h'
  · exact Or.inl h'

include inv dat in
/-- **The legs after the step are the legs of the objects.** -/
theorem VertCupsData.legs_obj :
    (st.vertCups pre post r ds T' ci' cups).objLegs.Perm (st.vertCups pre post r ds T' ci' cups).legs := by
  have hT : T'.legs.Perm (T.legs ++ cupNames cups) := by
    rw [CTree.legs_eq_items, CTree.legs_eq_items]
    exact (dat.tree_cupsIn inv).legs_perm
  have old := inv.legs_obj
  rw [List.perm_iff_count] at old hT ⊢
  intro n
  have h₁ := old n
  have h₂ := hT n
  unfold OState.objLegs at h₁ ⊢
  rw [dat.verts] at h₁
  change List.count n ((pre ++ ⟨r, ds, T'⟩ :: post).flatMap (fun v => v.tree.legs) ++
    st.blacks.flatten.flatMap (fun e => st.deco.fringeLegs e) ++ (treePieces st.pieces).flatMap CTree.legs) =
    List.count n (st.legs ++ cupNames cups)
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at h₁ h₂ ⊢
  omega

omit [Fintype D] [DecidableEq D] in
/-- The cups read in a run of entries are cups of its entries. -/
theorem mem_chainCups {cupsOf : D → D → List (List ℕ × List ℕ)} {p : List ℕ × List ℕ} :
    ∀ {q : D} {L : List D}, p ∈ chainCups cupsOf q L → ∃ w w', p ∈ cupsOf w w'
  | _, [], h => absurd h List.not_mem_nil
  | q, w :: ws, h => by
      simp only [chainCups, List.mem_append] at h
      rcases h with h | h
      · exact mem_chainCups h
      · exact ⟨w, q, h⟩

omit [Fintype D] [DecidableEq D] in
/-- The cups read in a white face are cups of its entries. -/
theorem mem_readingCups {cupsOf : D → D → List (List ℕ × List ℕ)} {p : List ℕ × List ℕ} {L : List D}
    (h : p ∈ readingCups cupsOf L) : ∃ w w', p ∈ cupsOf w w' := by
  unfold readingCups at h
  cases hg : L.getLast? with
  | none => rw [hg] at h; exact absurd h List.not_mem_nil
  | some g => rw [hg] at h; exact mem_chainCups h

include dat in
/-- **The reading of a white list after the step** is the old reading with the cups of its corners inserted. -/
theorem VertCupsData.reading_cupsIn (L : List D) :
    CupsIn (st.deco.reading L) ((st.vertCups pre post r ds T' ci' cups).deco.reading L)
      (readingCups (fun _ w' => if st.black (st.S.right w') then [] else cx (st.S.right w')) L) := by
  refine Deco.reading_cupsIn _ L fun g _ pr _ => ?_
  have := Deco.entry_cupsIn (dc := st.deco) (dc' := (st.vertCups pre post r ds T' ci' cups).deco) rfl
    (w := pr.1) (w' := pr.2) (cf := []) (CupsIn.refl _) (dat.seg_cupsIn (st.S.right pr.2))
  simpa using this

include dat in
/-- The cups read in a white list are cups of the step. -/
theorem VertCupsData.readingCups_sub (L : List D) :
    ∀ p ∈ readingCups (fun _ w' => if st.black (st.S.right w') then [] else cx (st.S.right w')) L, p ∈ cups := by
  intro p hp
  obtain ⟨w, w', hp⟩ := mem_readingCups hp
  by_cases hb : st.black (st.S.right w') = true
  · simp [hb] at hp
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hp
    by_cases hd : st.S.right w' ∈ ds
    · rw [dat.cupsEq]
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, hd, rfl⟩, hp⟩
    · rw [(dat.corners_off _ (Or.inl hd)).2] at hp
      exact absurd hp List.not_mem_nil

include dat in
/-- The cups of the step have strip legs exactly when they have renamed legs. -/
theorem VertCupsData.empty_cups : ∀ p ∈ cups, p.1 = [] → p.2 = [] := by
  intro p hp h1
  obtain ⟨Y, hY, hYs⟩ := dat.letters_ok p hp
  rw [h1] at hY
  have hY0 : Y = [] := by rw [← hY]; rfl
  rw [hY0] at hYs
  exact List.map_eq_nil_iff.mp hYs

include dat in
/-- The names of the cups of the step are new. -/
theorem VertCupsData.first_fresh {o : List Item} (ho : ∀ n ∈ itemLegs o, n ∈ st.legs) :
    ∀ p ∈ cups, ∀ y, p.1.head? = some y → y ∉ itemLegs o := by
  intro p hp y hy hyo
  refine dat.fresh y (ho y hyo) (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ (List.mem_of_mem_head? hy)⟩)

include inv dat in
/-- **The region maps after the step are plane.** -/
theorem VertCupsData.region_mem : ∀ w' ∈ (st.vertCups pre post r ds T' ci' cups).whites,
    PM.mem ((st.vertCups pre post r ds T' ci' cups).legWord
      (itemLegs ((st.vertCups pre post r ds T' ci' cups).deco.reading w'.ds))) w'.R := by
  intro w' hw'
  change w' ∈ st.whites.map (fun w => (⟨w.ds, insertCupsAt
    (orderCups (itemLegs ((st.vertCups₁ pre post r ds T' ci' cups).deco.reading w.ds)) cups)
    (itemLegs ((st.vertCups₁ pre post r ds T' ci' cups).deco.reading w.ds)) w.R⟩ : WRec D)) at hw'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have hc := dat.reading_cupsIn w.ds
  have sub := dat.readingCups_sub w.ds
  have fresh : ∀ m ∈ cupNames cups, m ∉ itemLegs (st.deco.reading w.ds) := fun m hm hm' =>
    dat.fresh m (inv.reading_legs hL m hm') hm
  have hord := orderCups_eq dat.nodup hc sub fresh
  change PM.mem ((itemLegs ((st.vertCups pre post r ds T' ci' cups).deco.reading w.ds)).map st.ltr)
    (insertCupsAt (orderCups (itemLegs ((st.vertCups pre post r ds T' ci' cups).deco.reading w.ds)) cups)
      (itemLegs ((st.vertCups pre post r ds T' ci' cups).deco.reading w.ds)) w.R)
  rw [hord]
  exact mem_insertCupsAt PM _ (hc.filter_ne_nil fun p hp => dat.empty_cups p (sub p hp))
    (fun p hp => dat.letters_ok p (sub p (List.mem_of_mem_filter hp)))
    (fun p hp => dat.first_fresh (inv.reading_legs hL) p (sub p (List.mem_of_mem_filter hp)))
    (inv.region_mem w hw)

include inv dat in
/-- **The inner regions after the step keep no mark.** -/
theorem VertCupsData.inner_marks : ∀ w' ∈ (st.vertCups pre post r ds T' ci' cups).whites,
    Sum.inr markOne ∉ (st.vertCups pre post r ds T' ci' cups).deco.reading w'.ds ∧
      Sum.inr markTwo ∉ (st.vertCups pre post r ds T' ci' cups).deco.reading w'.ds := by
  intro w' hw'
  change w' ∈ st.whites.map (fun w => (⟨w.ds, insertCupsAt
    (orderCups (itemLegs ((st.vertCups₁ pre post r ds T' ci' cups).deco.reading w.ds)) cups)
    (itemLegs ((st.vertCups₁ pre post r ds T' ci' cups).deco.reading w.ds)) w.R⟩ : WRec D)) at hw'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
  obtain ⟨n1, n2⟩ := inv.inner_marks w hw
  have hc := dat.reading_cupsIn w.ds
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases hc.mem_or_leg _ h with h' | ⟨m, hm⟩
    · exact n1 h'
    · cases hm
  · rcases hc.mem_or_leg _ h with h' | ⟨m, hm⟩
    · exact n2 h'
    · cases hm

omit [Fintype D] [DecidableEq D] in
/-- The old items stay in the new reading. -/
theorem CupsIn.subset : ∀ {o n : List Item} {c : List (List ℕ × List ℕ)}, CupsIn o n c → ∀ x ∈ o, x ∈ n := by
  intro o n c h
  induction h with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | item y _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih x hx)
  | cup yf ys _ ih => intro x hx; exact List.mem_append_right _ (ih x hx)

omit [Fintype D] [DecidableEq D] in
/-- An entry does not occur before its first place. -/
theorem not_mem_take_idxOf {α : Type} [DecidableEq α] (x : α) : ∀ l : List α, x ∉ l.take (l.idxOf x)
  | [] => by simp
  | y :: l => by
      by_cases h : y = x
      · subst h; simp
      · have e : (y :: l).idxOf x = l.idxOf x + 1 := by simp [h]
        rw [e, List.take_succ_cons, List.mem_cons, not_or]
        exact ⟨fun e' => h e'.symm, not_mem_take_idxOf x l⟩

omit [Fintype D] [DecidableEq D] in
/-- **A reading with cups inserted, read from a mark**, is the old reading from the mark with the same cups. -/
theorem CupsIn.afterMark_sub {rd rd' : List Item} {c : List (List ℕ × List ℕ)} (h : CupsIn rd rd' c) {m : ℕ}
    (hm : Sum.inr m ∈ rd) : ∃ c', CupsIn (afterMark rd m) (afterMark rd' m) c' ∧ ∀ p ∈ c', p ∈ c := by
  have hsplit := eq_take_idxOf_append hm
  have hnot := not_mem_take_idxOf (Sum.inr m) rd
  rw [hsplit] at h
  obtain ⟨X', Y', c₁, c₂, e, ec, h₁, h₂⟩ := CupsIn.split_at_item h
  have hnot' : Sum.inr m ∉ X' := fun hx => by
    rcases h₁.mem_or_leg _ hx with h' | ⟨n, hn⟩
    · exact hnot h'
    · cases hn
  refine ⟨c₂ ++ c₁, ?_, fun p hp => ?_⟩
  · rw [hsplit, afterMark_split hnot, e, afterMark_split hnot']
    have := (h₂.append h₁).append (CupsIn.refl [Sum.inr m])
    rwa [List.append_nil] at this
  · rw [ec]
    rcases List.mem_append.mp hp with h' | h'
    · exact List.mem_append_right _ h'
    · exact List.mem_append_left _ h'

include dat in
/-- **The reading of an outer piece after the step** is the old reading with cups of the step inserted. -/
theorem VertCupsData.piece_cupsIn (P : Piece D) :
    ∃ c, CupsIn (st.deco.pieceReading P) ((st.vertCups pre post r ds T' ci' cups).deco.pieceReading P) c ∧
      ∀ p ∈ c, p ∈ cups := by
  cases P with
  | face L => exact ⟨_, dat.reading_cupsIn L, dat.readingCups_sub L⟩
  | tree m t => exact ⟨[], CupsIn.refl _, fun p hp => absurd hp List.not_mem_nil⟩

include inv dat in
/-- **The outer reading after the step** is the old outer reading with cups of the step inserted. -/
theorem VertCupsData.outer_cupsIn :
    ∃ c, CupsIn st.frame.outerReading (st.vertCups pre post r ds T' ci' cups).frame.outerReading c ∧
      ∀ p ∈ c, p ∈ cups := by
  rcases inv.pieces_shape with ⟨P, hP, h1, -⟩ | ⟨P₁, P₂, hP, h1, h2⟩
  · obtain ⟨c, hc, hsub⟩ := dat.piece_cupsIn P
    obtain ⟨c', hc', hsub'⟩ := hc.afterMark_sub h1
    refine ⟨c', ?_, fun p hp => hsub p (hsub' p hp)⟩
    have e₁ : st.frame.outerReading = afterMark (st.deco.pieceReading P) markOne := by
      simp only [Frame.outerReading, OState.frame, hP]
    have e₂ : (st.vertCups pre post r ds T' ci' cups).frame.outerReading =
        afterMark ((st.vertCups pre post r ds T' ci' cups).deco.pieceReading P) markOne := by
      show Frame.outerReading ⟨_, _, _, _, st.pieces, _, _, _, _⟩ = _
      simp only [Frame.outerReading, hP]
    rw [e₁, e₂]
    exact hc'
  · obtain ⟨c₁, hc₁, hsub₁⟩ := dat.piece_cupsIn P₁
    obtain ⟨c₂, hc₂, hsub₂⟩ := dat.piece_cupsIn P₂
    obtain ⟨c₁', hc₁', hsub₁'⟩ := hc₁.afterMark_sub h1
    obtain ⟨c₂', hc₂', hsub₂'⟩ := hc₂.afterMark_sub h2
    refine ⟨c₁' ++ c₂', ?_, fun p hp => ?_⟩
    · have e₁ : st.frame.outerReading = afterMark (st.deco.pieceReading P₁) markOne ++
          afterMark (st.deco.pieceReading P₂) markTwo := by
        simp only [Frame.outerReading, OState.frame, hP]
      have e₂ : (st.vertCups pre post r ds T' ci' cups).frame.outerReading =
          afterMark ((st.vertCups pre post r ds T' ci' cups).deco.pieceReading P₁) markOne ++
            afterMark ((st.vertCups pre post r ds T' ci' cups).deco.pieceReading P₂) markTwo := by
        show Frame.outerReading ⟨_, _, _, _, st.pieces, _, _, _, _⟩ = _
        simp only [Frame.outerReading, hP]
      rw [e₁, e₂]
      exact hc₁'.append hc₂'
    · rcases List.mem_append.mp hp with h | h
      · exact hsub₁ p (hsub₁' p h)
      · exact hsub₂ p (hsub₂' p h)

include inv dat in
/-- **The outer pieces after the step keep their marks.** -/
theorem VertCupsData.pieces_shape :
    (∃ P, (st.vertCups pre post r ds T' ci' cups).pieces = [P] ∧
      Sum.inr markOne ∈ (st.vertCups pre post r ds T' ci' cups).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.vertCups pre post r ds T' ci' cups).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.vertCups pre post r ds T' ci' cups).pieces = [P₁, P₂] ∧
      Sum.inr markOne ∈ (st.vertCups pre post r ds T' ci' cups).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.vertCups pre post r ds T' ci' cups).deco.pieceReading P₂ := by
  have keep : ∀ (P : Piece D) {k : ℕ}, Sum.inr k ∈ st.deco.pieceReading P →
      Sum.inr k ∈ (st.vertCups pre post r ds T' ci' cups).deco.pieceReading P := fun P k hk => by
    obtain ⟨c, hc, -⟩ := dat.piece_cupsIn P
    exact hc.subset _ hk
  rcases inv.pieces_shape with ⟨P, hP, h1, h2⟩ | ⟨P₁, P₂, hP, h1, h2⟩
  · exact Or.inl ⟨P, hP, keep P h1, keep P h2⟩
  · exact Or.inr ⟨P₁, P₂, hP, keep P₁ h1, keep P₂ h2⟩

include inv dat in
/-- **The outer content after the step is plane.** -/
theorem VertCupsData.outer_ok : (st.vertCups pre post r ds T' ci' cups).OuterPlane Kt PM := by
  obtain ⟨c, hc, sub⟩ := dat.outer_cupsIn inv
  have hlegs := inv.outer_legs
  have fresh : ∀ m ∈ cupNames cups, m ∉ itemLegs st.frame.outerReading := fun m hm hm' =>
    dat.fresh m (hlegs m hm') hm
  have hord := orderCups_eq dat.nodup hc sub fresh
  have hc' := hc.filter_ne_nil fun p hp => dat.empty_cups p (sub p hp)
  have hlet : ∀ p ∈ c.filter (fun p => !p.1.isEmpty), ∃ Y : Word, p.1.map st.ltr = Y ∧
      p.2.map st.ltr = Y.map flipLetter := fun p hp => dat.letters_ok p (sub p (List.mem_of_mem_filter hp))
  have hfirst : ∀ p ∈ c.filter (fun p => !p.1.isEmpty), ∀ y, p.1.head? = some y →
      y ∉ itemLegs st.frame.outerReading := fun p hp => dat.first_fresh hlegs p (sub p (List.mem_of_mem_filter hp))
  have hmap : (st.vertCups pre post r ds T' ci' cups).outerMap =
      insertCupsAt (c.filter fun p => !p.1.isEmpty)
        (itemLegs (st.vertCups pre post r ds T' ci' cups).frame.outerReading) st.outerMap := by
    rw [← hord]; rfl
  have old := inv.outer_ok
  unfold OState.OuterPlane at old ⊢
  change (match st.pieces with
    | [_] => ∃ (k : ℕ) (g₁ g₂ : List ℕ → ℂ),
        k = (itemLegs ((st.vertCups pre post r ds T' ci' cups).frame.outerReading.takeWhile
          fun x => decide (x ≠ Sum.inr markTwo))).length ∧
        PM.mem ((st.vertCups pre post r ds T' ci' cups).legWord
          ((itemLegs (st.vertCups pre post r ds T' ci' cups).frame.outerReading).take k)) g₁ ∧
        PM.mem ((st.vertCups pre post r ds T' ci' cups).legWord
          ((itemLegs (st.vertCups pre post r ds T' ci' cups).frame.outerReading).drop k)) g₂ ∧
        ∀ l, (st.vertCups pre post r ds T' ci' cups).outerMap l = g₁ (l.take k) * g₂ (l.drop k)
    | [_, _] => PM.mem ((st.vertCups pre post r ds T' ci' cups).legWord
        (itemLegs (st.vertCups pre post r ds T' ci' cups).frame.outerReading))
        (st.vertCups pre post r ds T' ci' cups).outerMap
    | _ => False)
  rw [hmap]
  rcases inv.pieces_shape with ⟨P, hP, -, -⟩ | ⟨P₁, P₂, hP, -, -⟩
  · rw [hP] at old ⊢
    obtain ⟨k, g₁, g₂, hk, h₁, h₂, hR⟩ := old
    exact split_insertCupsAt PM _ hc' hlet hfirst hk h₁ h₂ hR
  · rw [hP] at old ⊢
    exact mem_insertCupsAt PM _ hc' hlet hfirst old

include inv dat in
/-- **The marked darts after the step** are those before it. -/
theorem VertCupsData.markedP : (st.vertCups pre post r ds T' ci' cups).markedP = st.markedP := by
  funext x
  apply propext
  unfold OState.markedP
  change (∃ v ∈ pre ++ ⟨r, ds, T'⟩ :: post, _) ↔ _
  rw [dat.verts]
  constructor
  · rintro ⟨u, hu, hx, hm⟩
    rcases List.mem_append.mp hu with h | h
    · exact ⟨u, List.mem_append_left _ h, hx, hm⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨⟨r, ds, T⟩, List.mem_append_right _ List.mem_cons_self, hx,
        hm.imp (dat.marks inv _).mp (dat.marks inv _).mp⟩
    · exact ⟨u, List.mem_append_right _ (List.mem_cons_of_mem _ h), hx, hm⟩
  · rintro ⟨u, hu, hx, hm⟩
    rcases List.mem_append.mp hu with h | h
    · exact ⟨u, List.mem_append_left _ h, hx, hm⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨⟨r, ds, T'⟩, List.mem_append_right _ List.mem_cons_self, hx,
        hm.imp (dat.marks inv _).mpr (dat.marks inv _).mpr⟩
    · exact ⟨u, List.mem_append_right _ (List.mem_cons_of_mem _ h), hx, hm⟩

include inv dat in
/-- **The invariant after a vertex tree is replaced with cups in its white corners.** -/
theorem StateInv.vertCups : StateInv Kt letters decs PM (st.vertCups pre post r ds T' ci' cups) where
  records := by
    have h := inv.records
    have hW : (st.vertCups pre post r ds T' ci' cups).whites.map (·.ds) = st.whites.map (·.ds) := by
      show (st.whites.map _).map _ = _
      rw [List.map_map]
      rfl
    rw [← dat.verts_darts, ← hW] at h
    exact h
  cname_inj := inv.cname_inj
  cname_mark := inv.cname_mark
  corners := inv.corners
  items := dat.items inv
  seg_items := dat.seg_items inv
  tree_ok := by
    intro u hu
    change u ∈ pre ++ ⟨r, ds, T'⟩ :: post at hu
    rcases List.mem_append.mp hu with h | h
    · exact inv.tree_ok u (dat.mem_other (List.mem_append_left _ h))
    rcases List.mem_cons.mp h with rfl | h
    · exact dat.tree_ok
    · exact inv.tree_ok u (dat.mem_other (List.mem_append_right _ h))
  leaves_nodup := by
    have h := inv.leaves_nodup
    rw [dat.verts] at h
    change ((pre ++ ⟨r, ds, T'⟩ :: post).flatMap fun v => v.tree.leaves).Nodup
    simpa only [List.flatMap_append, List.flatMap_cons, dat.leaves inv] using h
  marks_left := by
    intro u hu hm
    change u ∈ pre ++ ⟨r, ds, T'⟩ :: post at hu
    rcases List.mem_append.mp hu with h | h
    · exact inv.marks_left u (dat.mem_other (List.mem_append_left _ h)) hm
    rcases List.mem_cons.mp h with rfl | h
    · exact inv.marks_left ⟨r, ds, T⟩ dat.mem (hm.imp (dat.marks inv _).mp (dat.marks inv _).mp)
    · exact inv.marks_left u (dat.mem_other (List.mem_append_right _ h)) hm
  fringe_ok := inv.fringe_ok
  piece_ok := inv.piece_ok
  legs_nodup := by
    change (st.legs ++ cupNames cups).Nodup
    exact List.nodup_append.mpr ⟨inv.legs_nodup, dat.nodup, fun a ha b hb e => dat.fresh a ha (e ▸ hb)⟩
  legs_obj := dat.legs_obj inv
  region_mem := dat.region_mem inv
  inner_marks := dat.inner_marks inv
  pieces_shape := dat.pieces_shape inv
  outer_ok := dat.outer_ok inv
  sel := by
    rw [dat.markedP inv]
    exact inv.sel

end Facts

end SymPlGH.Decision.Even.Open
