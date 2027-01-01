module

public import SymPlGH.Decision.Even.Open.StatePieces

/-!
# The normal form of a state for M2

See Section 14: M2 at the unmarked vertex `z = {d, left d}` of
degree two, `d` the dart of `z` with a black corner, reads the black face `F` of the corner of `d` as
`b, c, …, a` (`b = right d`, `c = left d`), the root trees of the first neighbour `x` from the corner `ra = left⁻¹ b`,
of `z` from `d` and of the second neighbour `x'` from `rc = right c`, and the white face `W` of `d` from `rc`. The
normal form (`OState.m2Norm`) re-roots `x` and `x'` at these corners, lists these three records first and `F` first
from `b`, and lists `W` from `rc`, keeping the value and the invariant (`OState.value_m2Norm`, `StateInv.m2Norm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation

/-! ### Picking the unique element with a property -/

/-- The first element of a list with the property `p` (`dflt` if there is none). -/
def pick {α : Type} (vs : List α) (p : α → Bool) (dflt : α) : α := (vs.filter p).headD dflt

/-- In a list without duplicates with a unique member satisfying `p`, the picked member is that
    one. -/
theorem pick_spec {α : Type} {vs : List α} {p : α → Bool} (dflt : α) (nd : vs.Nodup) (ex : ∃ v ∈ vs, p v = true)
    (uniq : ∀ v ∈ vs, ∀ w ∈ vs, p v = true → p w = true → v = w) :
    vs.filter p = [pick vs p dflt] ∧ pick vs p dflt ∈ vs ∧ p (pick vs p dflt) = true := by
  obtain ⟨v, hv, hpv⟩ := ex
  have hvf : v ∈ vs.filter p := List.mem_filter.mpr ⟨hv, hpv⟩
  have ndf : (vs.filter p).Nodup := nd.filter p
  have single : vs.filter p = [v] := by
    cases hf : vs.filter p with
    | nil => rw [hf] at hvf; exact absurd hvf List.not_mem_nil
    | cons x rest =>
      rw [hf] at hvf ndf
      have all : ∀ y ∈ x :: rest, y = v := fun y hy => by
        have hy' : y ∈ vs.filter p := hf ▸ hy
        obtain ⟨hy₁, hy₂⟩ := List.mem_filter.mp hy'
        exact uniq y hy₁ v hv hy₂ hpv
      have hx : x = v := all x List.mem_cons_self
      cases rest with
      | nil => rw [hx]
      | cons y rest' =>
        have hy : y = v := all y (List.mem_cons_of_mem _ List.mem_cons_self)
        exact absurd (hx.trans hy.symm ▸ List.mem_cons_self) (List.nodup_cons.mp ndf).1
  have hpick : pick vs p dflt = v := by
    unfold pick
    rw [single]
    rfl
  rw [hpick]
  exact ⟨single, hv, hpv⟩

/-- If exactly `x` satisfies `p`, the list is a permutation of `x` followed by the members failing
    `p`. -/
theorem perm_of_filter_eq {α : Type} {vs : List α} {p : α → Bool} {x : α} (h : vs.filter p = [x]) :
    vs.Perm (x :: vs.filter fun v => !p v) := by
  have := List.filter_append_perm p vs
  rw [h] at this
  exact this.symm

variable {D : Type} [Fintype D] [DecidableEq D]

/-- A vertex record holds the dart `x`. -/
def recordHas (x : D) (v : VRec D) : Bool := decide (x ∈ v.root :: v.ds)

/-- A face list holds the dart `x`. -/
def listHas (x : D) (L : List D) : Bool := decide (x ∈ L)

/-! ### The normal form -/

/-- The roots chosen for M2 at `d`: the first neighbour at `left⁻¹ (right d)`, the second at `right (left d)`. -/
def m2Roots (S : PermutationSystem D) (d : D) (v : VRec D) : D :=
  if S.right d ∈ v.root :: v.ds then S.left⁻¹ (S.right d)
  else if S.right (S.left d) ∈ v.root :: v.ds then S.right (S.left d) else v.root

/-- The amount by which a white face list is rotated to start at `right (left d)`. -/
def m2Turn (S : PermutationSystem D) (d : D) (L : List D) : ℕ :=
  if S.right (S.left d) ∈ L then L.idxOf (S.right (S.left d)) else 0

namespace OState

variable (st : OState D) (d : D)

/-- The state with its records re-rooted for M2 at `d`. -/
def m2Rerooted : OState D := st.reroot (m2Roots st.S d)

/-- A record used when no record holds a dart. -/
def m2Dflt : VRec D := ⟨d, [], .leaf 0⟩

/-- The records other than the first neighbour. -/
def m2Rest₁ : List (VRec D) := (st.m2Rerooted d).verts.filter fun v => !recordHas (st.S.right d) v

/-- The records other than the first neighbour and `z`. -/
def m2Rest₂ : List (VRec D) := (st.m2Rest₁ d).filter fun v => !recordHas d v

/-- The records other than the three of the move. -/
def m2Rest₃ : List (VRec D) := (st.m2Rest₂ d).filter fun v => !recordHas (st.S.right (st.S.left d)) v

/-- The record of the first neighbour `x`. -/
def m2X : VRec D := pick (st.m2Rerooted d).verts (recordHas (st.S.right d)) (m2Dflt d)

/-- The record of `z`. -/
def m2Z : VRec D := pick (st.m2Rest₁ d) (recordHas d) (m2Dflt d)

/-- The record of the second neighbour `x'`. -/
def m2X' : VRec D := pick (st.m2Rest₂ d) (recordHas (st.S.right (st.S.left d))) (m2Dflt d)

/-- The black face of the move. -/
def m2F : List D := pick (st.m2Rerooted d).blacks (listHas (st.S.right d)) []

/-- The black faces, the face of the move first and listed from the mate of `d`. -/
def m2Blacks : List (List D) :=
  (st.m2F d).rotate ((st.m2F d).idxOf (st.S.right d)) ::
    (st.m2Rerooted d).blacks.filter fun L => !listHas (st.S.right d) L

/-- The inner white faces, the face of `d` listed from `right (left d)`. -/
def m2Whites : List (WRec D) :=
  (st.m2Rerooted d).whites.map fun w => w.rotate (st.m2Rerooted d).deco (m2Turn st.S d w.ds)

/-- The state with the records of the move first. -/
def m2Mid : OState D :=
  (st.m2Rerooted d).withRecords (st.m2X d :: st.m2Z d :: st.m2X' d :: st.m2Rest₃ d) (st.m2Blacks d) (st.m2Whites d)

/-- **The normal form of a state for M2 at `d`.** -/
def m2Norm : OState D := (st.m2Mid d).withPieces ((st.m2Mid d).pieces.map (Piece.rotateBy (m2Turn st.S d)))

end OState

section Facts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

include Kt letters decs PM in
/-- The vertex records of a state are distinct. -/
theorem StateInv.verts_nodup {st : OState D} (inv : StateInv Kt letters decs PM st) : st.verts.Nodup := by
  have flat : (st.verts.map fun v => v.root :: v.ds).flatten.Nodup := by
    have h := inv.records.vertNodup
    rw [List.flatMap_def, List.map_map] at h
    exact h
  have lists : (st.verts.map fun v => v.root :: v.ds).Nodup := by
    refine nodup_of_flatten_nodup flat fun L hL => ?_
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hL
    exact List.cons_ne_nil _ _
  exact List.Nodup.of_map _ lists

include Kt letters decs PM in
/-- A dart lies in one record only. -/
theorem StateInv.record_unique {st : OState D} (inv : StateInv Kt letters decs PM st) {x : D} :
    ∀ v ∈ st.verts, ∀ w ∈ st.verts, recordHas x v = true → recordHas x w = true → v = w := by
  intro v hv w hw hxv hxw
  have flat : (st.verts.map fun v => v.root :: v.ds).flatten.Nodup := by
    have h := inv.records.vertNodup
    rw [List.flatMap_def, List.map_map] at h
    exact h
  have same : v.root :: v.ds = w.root :: w.ds :=
    eq_of_mem_of_flatten_nodup flat (List.mem_map.mpr ⟨v, hv, rfl⟩) (List.mem_map.mpr ⟨w, hw, rfl⟩)
      (by simpa [recordHas] using hxv) (by simpa [recordHas] using hxw)
  have lists : (st.verts.map fun v => v.root :: v.ds).Nodup := by
    refine nodup_of_flatten_nodup flat fun L hL => ?_
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hL
    exact List.cons_ne_nil _ _
  exact List.inj_on_of_nodup_map lists hv hw same

include Kt letters decs PM in
/-- Every dart lies in some record. -/
theorem StateInv.record_exists {st : OState D} (inv : StateInv Kt letters decs PM st) (x : D) :
    ∃ v ∈ st.verts, recordHas x v = true := by
  obtain ⟨y, hy, hin⟩ := List.mem_flatMap.mp (inv.records.vertCover x)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
  exact ⟨v, hv, by simpa [recordHas] using hin⟩

include Kt letters decs PM in
/-- Two darts of one record lie at one vertex. -/
theorem StateInv.record_sameCycle {st : OState D} (inv : StateInv Kt letters decs PM st) {v : VRec D}
    (hv : v ∈ st.verts) {x y : D} (hx : recordHas x v = true) (hy : recordHas y v = true) :
    st.S.left.SameCycle x y := by
  have cyc := inv.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  exact Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem (by simpa [recordHas] using hx)
    (by simpa [recordHas] using hy))

include Kt letters decs PM in
/-- A dart of a black face lies on a listed black face. -/
theorem StateInv.mem_blacks_of_colour {st : OState D} (inv : StateInv Kt letters decs PM st) {x : D}
    (hx : st.C.faceColour x = true) : ∃ L ∈ st.blacks, x ∈ L := by
  have cover := inv.records.face_cover x
  simp only [List.flatten_append, List.mem_append] at cover
  rcases cover with (h | h) | h
  · exact List.mem_flatten.mp h
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
    have white := (inv.records.whiteCycle L hL).2 _ hxL
    rw [hx] at white
    exact absurd white (by decide)
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
    have white := (inv.records.outerCycle L hL).2 _ hxL
    rw [hx] at white
    exact absurd white (by decide)

include Kt letters decs PM in
/-- The listed black faces are distinct and a dart lies on one of them only. -/
theorem StateInv.blacks_unique {st : OState D} (inv : StateInv Kt letters decs PM st) :
    st.blacks.Nodup ∧ ∀ {x : D}, ∀ L ∈ st.blacks, ∀ L' ∈ st.blacks, x ∈ L → x ∈ L' → L = L' := by
  have flat : st.blacks.flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  refine ⟨nodup_of_flatten_nodup flat fun L hL => (inv.records.blackCycle L hL).1.ne_nil, ?_⟩
  intro x L hL L' hL' hx hx'
  exact eq_of_mem_of_flatten_nodup flat hL hL' hx hx'

end Facts

section Norm

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D} (move : M2At st.S st.markedP d)
  (hd : st.black d = true)

include hd in
/-- The face of `d` is white and the face of its mate black. -/
theorem m2_colours : st.C.faceColour d = false ∧ st.C.faceColour (st.S.right d) = true := by
  have h := st.C.colour_at_next_vertex d
  have hd' : st.C.faceColour (st.S.left d) = true := hd
  rw [hd'] at h
  have fd : st.C.faceColour d = false := by
    cases hc : st.C.faceColour d
    · rfl
    · rw [hc] at h; exact absurd h (by decide)
  refine ⟨fd, ?_⟩
  rw [st.C.colourAcrossEdge, fd]
  rfl

include hd in
/-- **The corners of M2 at the two neighbours are black.** -/
theorem m2_roots_black :
    st.black (st.S.left⁻¹ (st.S.right d)) = true ∧ st.black (st.S.right (st.S.left d)) = true := by
  refine ⟨?_, ?_⟩
  · change st.C.faceColour (st.S.left (st.S.left⁻¹ (st.S.right d))) = true
    rw [show st.S.left (st.S.left⁻¹ (st.S.right d)) = st.S.right d by simp]
    exact (m2_colours hd).2
  · exact (st.C.colourAtFace (st.S.left d)).trans hd

include inv hd in
/-- The state re-rooted for M2 keeps the invariant. -/
theorem StateInv.m2Rerooted : StateInv Kt letters decs PM (st.m2Rerooted d) :=
  inv.reroot fun v hv _ => by
    unfold m2Roots
    split_ifs
    · exact (m2_roots_black hd).1
    · exact (m2_roots_black hd).2
    · exact inv.root_black hv

include inv hd in
/-- Rerooting for M2 does not change the value of the state. -/
theorem OState.value_m2Rerooted (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.m2Rerooted d).value Kt m₁ m₂ = st.value Kt m₁ m₂ :=
  OState.value_reroot inv (fun v hv _ => by
    unfold m2Roots
    split_ifs
    · exact (m2_roots_black hd).1
    · exact (m2_roots_black hd).2
    · exact inv.root_black hv) laws m₁ m₂

include inv move hd in
/-- **The three records of the move** in the re-rooted state: each is the only record holding its dart. -/
theorem StateInv.m2_picks :
    (st.m2Rerooted d).verts.filter (recordHas (st.S.right d)) = [st.m2X d] ∧
    (st.m2Rest₁ d).filter (recordHas d) = [st.m2Z d] ∧
    (st.m2Rest₂ d).filter (recordHas (st.S.right (st.S.left d))) = [st.m2X' d] := by
  have inv₁ := inv.m2Rerooted hd
  have nd := inv₁.verts_nodup
  have apartBD : ¬ st.S.left.SameCycle d (st.S.right d) := st.C.mate_at_differentVertex d
  have apartBRc : ¬ st.S.left.SameCycle (st.S.right d) (st.S.right (st.S.left d)) := move.2.2
  have apartDRc : ¬ st.S.left.SameCycle d (st.S.right (st.S.left d)) := fun h =>
    st.C.mate_at_differentVertex (st.S.left d) ((TwoDartCycle.sameCycle_next).symm.trans h)
  have uniqIn : ∀ {x : D} {vs : List (VRec D)}, (∀ v ∈ vs, v ∈ (st.m2Rerooted d).verts) →
      ∀ v ∈ vs, ∀ w ∈ vs, recordHas x v = true → recordHas x w = true → v = w :=
    fun sub v hv w hw => inv₁.record_unique v (sub v hv) w (sub w hw)
  have sub₁ : ∀ v ∈ st.m2Rest₁ d, v ∈ (st.m2Rerooted d).verts := fun v hv => (List.mem_filter.mp hv).1
  have sub₂ : ∀ v ∈ st.m2Rest₂ d, v ∈ (st.m2Rerooted d).verts := fun v hv => sub₁ v (List.mem_filter.mp hv).1
  have notHas : ∀ {x y : D} {v : VRec D}, v ∈ (st.m2Rerooted d).verts → recordHas x v = true →
      ¬ st.S.left.SameCycle x y → recordHas y v = false := by
    intro x y v hv hx apart
    cases hy : recordHas y v
    · rfl
    · exact absurd (inv₁.record_sameCycle hv hx hy) apart
  refine ⟨(pick_spec (OState.m2Dflt d) nd (inv₁.record_exists _) fun v hv w hw => inv₁.record_unique v hv w hw).1,
    ?_, ?_⟩
  · obtain ⟨v, hv, hvd⟩ := inv₁.record_exists d
    have hv₁ : v ∈ st.m2Rest₁ d := List.mem_filter.mpr ⟨hv, by simp [notHas hv hvd apartBD]⟩
    exact (pick_spec (OState.m2Dflt d) (nd.filter _) ⟨v, hv₁, hvd⟩ (uniqIn sub₁)).1
  · obtain ⟨v, hv, hvr⟩ := inv₁.record_exists (st.S.right (st.S.left d))
    have hv₁ : v ∈ st.m2Rest₁ d := List.mem_filter.mpr ⟨hv, by
      simp [notHas hv hvr (fun h => apartBRc h.symm)]⟩
    have hv₂ : v ∈ st.m2Rest₂ d := List.mem_filter.mpr ⟨hv₁, by
      simp [notHas hv hvr (fun h => apartDRc h.symm)]⟩
    exact (pick_spec (OState.m2Dflt d) ((nd.filter _).filter _) ⟨v, hv₂, hvr⟩ (uniqIn sub₂)).1

include inv move hd in
/-- The records of the normal form are a permutation of the re-rooted records. -/
theorem StateInv.m2_vertsPerm :
    (st.m2X d :: st.m2Z d :: st.m2X' d :: st.m2Rest₃ d).Perm (st.m2Rerooted d).verts := by
  obtain ⟨h₁, h₂, h₃⟩ := inv.m2_picks move hd
  exact ((perm_of_filter_eq h₁).trans (((perm_of_filter_eq h₂).trans
    ((perm_of_filter_eq h₃).cons _)).cons _)).symm

/-- The amounts by which the black faces are rotated in the normal form. -/
def m2BlackTurn (S : PermutationSystem D) (d : D) (L : List D) : ℕ :=
  if listHas (S.right d) L = true then L.idxOf (S.right d) else 0

include inv hd in
/-- The black faces of the normal form are the re-rooted ones, reordered, the face of the move rotated. -/
theorem StateInv.m2_blacksPerm :
    (st.m2Blacks d).Perm ((st.m2Rerooted d).blacks.map fun L => L.rotate (m2BlackTurn st.S d L)) := by
  have inv₁ := inv.m2Rerooted hd
  obtain ⟨nd, uniq⟩ := inv₁.blacks_unique
  obtain ⟨L, hL, hbL⟩ := inv₁.mem_blacks_of_colour (m2_colours hd).2
  obtain ⟨hF, -, hFb⟩ := pick_spec (p := listHas (st.S.right d)) ([] : List D) nd ⟨L, hL, by simpa [listHas] using hbL⟩
    fun v hv w hw hx hy => uniq v hv w hw (by simpa [listHas] using hx) (by simpa [listHas] using hy)
  have eq : st.m2Blacks d = (st.m2F d :: (st.m2Rerooted d).blacks.filter fun L => !listHas (st.S.right d) L).map
      fun L => L.rotate (m2BlackTurn st.S d L) := by
    unfold OState.m2Blacks
    rw [List.map_cons]
    congr 1
    · have hFb' : listHas (st.S.right d) (st.m2F d) = true := hFb
      simp only [m2BlackTurn]
      rw [ite_eq_left hFb']
    · symm
      refine (List.map_congr_left fun L hL => ?_).trans (List.map_id _)
      have hno : listHas (st.S.right d) L = false := by simpa using (List.mem_filter.mp hL).2
      simp only [m2BlackTurn, hno, id]
      exact List.rotate_zero L
  rw [eq]
  exact ((perm_of_filter_eq hF).map _).symm

include inv move hd in
/-- **The normal form for M2 keeps the invariant.** -/
theorem StateInv.m2Norm : StateInv Kt letters decs PM (st.m2Norm d) := by
  have inv₁ := inv.m2Rerooted hd
  have inv₂ : StateInv Kt letters decs PM (st.m2Mid d) :=
    inv₁.withRecords (inv.m2_vertsPerm move hd) (m2BlackTurn st.S d) (inv.m2_blacksPerm hd)
      (fun w => m2Turn st.S d w.ds) (List.Perm.refl _)
  exact inv₂.rotatePieces (m2Turn st.S d)

include inv move hd in
/-- **The normal form for M2 keeps the value.** -/
theorem OState.value_m2Norm (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.m2Norm d).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  have inv₁ := inv.m2Rerooted hd
  have inv₂ : StateInv Kt letters decs PM (st.m2Mid d) :=
    inv₁.withRecords (inv.m2_vertsPerm move hd) (m2BlackTurn st.S d) (inv.m2_blacksPerm hd)
      (fun w => m2Turn st.S d w.ds) (List.Perm.refl _)
  have hw : (st.m2Whites d).Perm ((st.m2Rerooted d).whites.map
      fun w => w.rotate (st.m2Rerooted d).deco (m2Turn st.S d w.ds)) := List.Perm.refl _
  unfold OState.m2Norm
  rw [OState.value_rotatePieces inv₂, OState.m2Mid,
    OState.value_withRecords _ Kt (inv.m2_vertsPerm move hd) (m2BlackTurn st.S d) (inv.m2_blacksPerm hd)
      (fun w => m2Turn st.S d w.ds) hw,
    OState.value_m2Rerooted inv hd laws]

end Norm

end SymPlGH.Decision.Even.Open
