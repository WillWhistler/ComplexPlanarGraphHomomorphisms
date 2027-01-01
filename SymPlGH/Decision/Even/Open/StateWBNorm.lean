module

public import SymPlGH.Decision.Even.Open.WhiteLaws

/-!
# A white bigon of the open state and its normal form

Theorem 14.10 (the unshaded bigon with distinct hosts), on the open state:
a white bigon at the dart `d` of a vertex `x` of the shore `L` (`WBAt`) is the white face `[d, φ d]` other than the
outer face whose two opposite faces `F₁` (of `right d`) and `F₂` (of `right (φ d)`) are distinct. The corners at `d`
and `φ d` are black, `right (φ d) = left⁻¹ d`, and both vertices of the bigon have at least three darts
(`WBAt.left_left_ne`, `WBAt.left_left_phi_ne`): a vertex of degree two at the bigon would make the two opposite faces
one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **A white bigon of a state at a dart of `L`**: a face of length two other than the outer face with distinct
opposite faces (`BigonAt`), white, at a dart of the shore `L`. -/
structure WBAt (st : OState D) (d : D) : Prop where
  move : BigonAt st.S st.OuterP d
  white : st.C.faceColour d = false
  shoreL : st.C.shore d = false

/-- The inverse of the rotation at an image. -/
theorem left_inv_of_left (st : OState D) {a b : D} (h : st.S.left a = b) : st.S.left⁻¹ b = a := by
  subst h
  exact st.S.left.symm_apply_apply a

namespace WBAt

variable {st : OState D} {d : D} (h : WBAt st d)

include h in
/-- The face permutation moves the white-black dart. -/
theorem phi_ne : facePerm st.S d ≠ d := h.move.1.distinct.symm

include h in
/-- The face permutation has order two at the white-black dart. -/
theorem phi_phi : facePerm st.S (facePerm st.S d) = d := h.move.1.second_to_first

include h in
/-- The other dart of the bigon after the first edge: `right (φ d) = left⁻¹ d`. -/
theorem right_phi : st.S.right (facePerm st.S d) = st.S.left⁻¹ d := by
  have h2 := h.phi_phi
  change st.S.left (st.S.right (facePerm st.S d)) = d at h2
  exact (left_inv_of_left st h2).symm

/-- The colour of the corner at `left e` is opposite to that of `e`. -/
theorem colour_left (st : OState D) (e : D) : st.C.faceColour (st.S.left e) = !st.C.faceColour e := by
  have h1 := st.C.colourAtFace (st.S.right e)
  rw [Equiv.Perm.mul_apply, st.C.pairInvolutive e] at h1
  rw [h1, st.C.colourAcrossEdge e]

include h in
/-- The white-black dart is black. -/
theorem black_d : st.black d = true := by
  unfold OState.black
  rw [colour_left, h.white]
  rfl

include h in
/-- The face successor of the white-black dart lies on a white face. -/
theorem white_phi : st.C.faceColour (facePerm st.S d) = false := by
  rw [st.C.colourAtFace, h.white]

include h in
/-- The face successor of `d` is black. -/
theorem black_phi : st.black (facePerm st.S d) = true := by
  unfold OState.black
  rw [colour_left, h.white_phi]
  rfl

include h in
/-- The face successor of the white-black dart is on the right shore. -/
theorem shore_phi : st.C.shore (facePerm st.S d) = true := by
  change st.C.shore (st.S.left (st.S.right d)) = true
  rw [st.C.shoreAtVertex, st.C.shoreAcrossEdge, h.shoreL]
  rfl

include h in
/-- The opposite faces of the bigon are distinct. -/
theorem faces_ne : ¬ (facePerm st.S).SameCycle (st.S.right d) (st.S.right (facePerm st.S d)) := h.move.2.2

include h in
/-- The left move does not fix the white-black dart. -/
theorem left_ne : st.S.left d ≠ d := by
  intro e
  -- the face of `right d` would hold `d`
  have hf : facePerm st.S (st.S.right d) = d := by
    change st.S.left (st.S.right (st.S.right d)) = d
    rw [st.C.pairInvolutive d, e]
  have h1 : st.C.faceColour (st.S.right d) = true := by rw [st.C.colourAcrossEdge, h.white]; rfl
  have h2 := st.C.colourAtFace (st.S.right d)
  rw [hf, h.white, h1] at h2
  exact Bool.false_ne_true h2

include h in
/-- **The vertex of `d` has at least three darts**: otherwise the two opposite faces of the bigon would be one. -/
theorem left_left_ne : st.S.left (st.S.left d) ≠ d := by
  intro e
  apply h.faces_ne
  have hl : st.S.left⁻¹ d = st.S.left d := left_inv_of_left st e
  refine ⟨1, ?_⟩
  rw [zpow_one, h.right_phi, hl]
  change st.S.left (st.S.right (st.S.right d)) = st.S.left d
  rw [st.C.pairInvolutive d]

include h in
/-- The face successor of `d` is not fixed by the left map. -/
theorem left_phi_ne : st.S.left (facePerm st.S d) ≠ facePerm st.S d := by
  intro e
  have hf : facePerm st.S (st.S.right (facePerm st.S d)) = facePerm st.S d := by
    change st.S.left (st.S.right (st.S.right (facePerm st.S d))) = facePerm st.S d
    rw [st.C.pairInvolutive, e]
  have h1 : st.C.faceColour (st.S.right (facePerm st.S d)) = true := by
    rw [st.C.colourAcrossEdge, h.white_phi]; rfl
  have h2 := st.C.colourAtFace (st.S.right (facePerm st.S d))
  rw [hf, h.white_phi, h1] at h2
  exact Bool.false_ne_true h2

include h in
/-- **The vertex of `φ d` has at least three darts.** -/
theorem left_left_phi_ne : st.S.left (st.S.left (facePerm st.S d)) ≠ facePerm st.S d := by
  intro e
  apply h.faces_ne
  have hl : st.S.left⁻¹ (facePerm st.S d) = st.S.left (facePerm st.S d) := left_inv_of_left st e
  have hr : st.S.right d = st.S.left⁻¹ (facePerm st.S d) := (left_inv_of_left st rfl).symm
  refine (Equiv.Perm.SameCycle.symm ⟨1, ?_⟩)
  rw [zpow_one]
  change st.S.left (st.S.right (st.S.right (facePerm st.S d))) = st.S.right d
  rw [st.C.pairInvolutive, hr, hl]

/-- The left move undoes the inverse left move. -/
theorem left_left_inv (st : OState D) (x : D) : st.S.left (st.S.left⁻¹ x) = x := by simp

/-- The inverse left move undoes the left move. -/
theorem left_inv_left (st : OState D) (x : D) : st.S.left⁻¹ (st.S.left x) = x := by simp

/-- The inverse left move keeps the shore. -/
theorem shore_left_inv (st : OState D) (x : D) : st.C.shore (st.S.left⁻¹ x) = st.C.shore x := by
  rw [← st.C.shoreAtVertex (st.S.left⁻¹ x), left_left_inv]

/-- The white corner of the vertex of `φ d` before it: `right d = left⁻¹ (φ d)`. -/
theorem right_eq (st : OState D) (d : D) : st.S.right d = st.S.left⁻¹ (facePerm st.S d) :=
  (left_inv_of_left st rfl).symm

include h in
/-- The corner at the dart `left⁻² d` (the deleted `P`) is black. -/
theorem black_kz : st.black (st.S.left⁻¹ (st.S.left⁻¹ d)) = true := by
  unfold OState.black
  rw [left_left_inv, ← h.right_phi, st.C.colourAcrossEdge, h.white_phi]
  rfl

include h in
/-- The corner at the dart `left⁻¹ (right d)` (the deleted `Q`) is black. -/
theorem black_kb : st.black (st.S.left⁻¹ (st.S.right d)) = true := by
  unfold OState.black
  rw [left_left_inv, st.C.colourAcrossEdge, h.white]
  rfl

include h in
/-- The corner of the disk at the vertex of `d` is white. -/
theorem white_a : st.black (st.S.left⁻¹ d) = false := by
  unfold OState.black
  rw [left_left_inv, h.white]

include h in
/-- The corner of the disk at the vertex of `φ d` is white. -/
theorem white_b : st.black (st.S.right d) = false := h.white_phi

include h in
/-- The right neighbour of the white-black dart is on the right shore. -/
theorem shore_b : st.C.shore (st.S.right d) = true := by
  rw [st.C.shoreAcrossEdge, h.shoreL]
  rfl

include h in
/-- The second inverse left neighbour of the white-black dart is on the left shore. -/
theorem shore_kz : st.C.shore (st.S.left⁻¹ (st.S.left⁻¹ d)) = false := by
  rw [shore_left_inv, shore_left_inv, h.shoreL]

include h in
/-- The inverse left neighbour of the right neighbour is on the right shore. -/
theorem shore_kb : st.C.shore (st.S.left⁻¹ (st.S.right d)) = true := by
  rw [shore_left_inv, h.shore_b]

/-- The two ends of an edge lie on the two shores. -/
theorem right_ne_left (st : OState D) (x : D) : st.S.right x ≠ st.S.left x := by
  intro e
  have h₁ := congrArg st.C.shore e
  rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex] at h₁
  cases hx : st.C.shore x <;> rw [hx] at h₁ <;> exact absurd h₁ (by decide)

include h in
/-- The corner after the deleted `P` is not a face of one edge at it. -/
theorem loop_kz : st.S.left (st.S.left (st.S.left⁻¹ (st.S.left⁻¹ d))) ≠
    st.S.right (st.S.left (st.S.left⁻¹ (st.S.left⁻¹ d))) := by
  rw [left_left_inv, left_left_inv, ← h.right_phi, st.C.pairInvolutive]
  exact h.phi_ne.symm

include h in
/-- The corner after the deleted `Q` is not a face of one edge at it. -/
theorem loop_kb : st.S.left (st.S.left (st.S.left⁻¹ (st.S.right d))) ≠
    st.S.right (st.S.left (st.S.left⁻¹ (st.S.right d))) := by
  rw [left_left_inv, st.C.pairInvolutive]
  exact h.phi_ne

include h in
/-- The darts of the face of `d` are `d` and `φ d`. -/
theorem sameCycle_iff (x : D) : (facePerm st.S).SameCycle d x ↔ x = d ∨ x = facePerm st.S d :=
  h.move.1.sameCycle_iff

include h in
/-- The darts `d` and `φ d` lie at distinct vertices, on the two shores. -/
theorem not_sameVertex : ¬ st.S.left.SameCycle d (facePerm st.S d) := by
  intro hs
  have h₁ := st.C.sameShore_of_sameVertex hs
  rw [h.shoreL, h.shore_phi] at h₁
  exact absurd h₁ (by decide)

end WBAt

/-! ### Lists -/

/-- A list without repeats whose entries are two distinct elements lists them in one of two orders. -/
theorem eq_pair_of_mem_iff {α : Type} {a b : α} (hab : a ≠ b) {l : List α} (nd : l.Nodup)
    (hm : ∀ x, x ∈ l ↔ x = a ∨ x = b) : l = [a, b] ∨ l = [b, a] := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
  · exact absurd ((hm a).mpr (.inl rfl)) List.not_mem_nil
  · have ha := (hm a).mpr (.inl rfl)
    have hb := (hm b).mpr (.inr rfl)
    simp only [List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · have hx := (hm x).mp (by simp)
    have hy := (hm y).mp (by simp)
    have hxy : x ≠ y := by simpa using nd
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd rfl hxy
  · exfalso
    have hx := (hm x).mp (by simp)
    have hy := (hm y).mp (by simp)
    have hz := (hm z).mp (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all

omit [Fintype D] [DecidableEq D] in
/-- **The first two darts of a cycle after its head** are the images of the head, when the cycle is longer than two. -/
theorem IsCycleList.cons_cons_cons {p : Equiv.Perm D} {a : D} {l : List D} (h : IsCycleList p (a :: l))
    (h₁ : p a ≠ a) (h₂ : p (p a) ≠ a) : ∃ rest, l = p a :: p (p a) :: rest := by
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
    · exfalso
      apply h₂
      have := h.2.2 1 (by simp)
      have e : (1 + 1) % [a, b].length = 0 := by simp
      simp only [e] at this
      rw [hb]
      simpa using this
    · have hc : p b = c := by
        have := h.2.2 1 (by simp)
        have e : (1 + 1) % (a :: b :: c :: l).length = 2 := Nat.mod_eq_of_lt (by simp)
        simp only [e] at this
        simpa using this
      exact ⟨l, by rw [hb, hc]⟩

/-! ### The base of a state -/

namespace OState

/-- **The map and the colouring of a state.** -/
def base (st : OState D) : Σ S : PermutationSystem D, S.CheckerboardColouring := ⟨st.S, st.C⟩

/-- **A state on another map and colouring.** -/
def rebase (st : OState D) (b : Σ S : PermutationSystem D, S.CheckerboardColouring) : OState D :=
  { st with S := b.1, C := b.2 }

/-- Rebasing a state on its own base keeps it. -/
theorem rebase_eq {st : OState D} {b : Σ S : PermutationSystem D, S.CheckerboardColouring} (h : st.base = b) :
    st.rebase b = st := by
  subst h
  rfl

variable {st st' : OState D} (h : st'.base = st.base)

include h in
/-- The rebased state has the same permutation system. -/
theorem S_of_base : st'.S = st.S := congrArg Sigma.fst h

include h in
/-- The rerooted state has the face colours of the state. -/
theorem faceColour_of_base : st'.C.faceColour = st.C.faceColour :=
  congrArg (fun b : Σ S : PermutationSystem D, S.CheckerboardColouring => b.2.faceColour) h

include h in
/-- The rerooted state has the shores of the state. -/
theorem shore_of_base : st'.C.shore = st.C.shore :=
  congrArg (fun b : Σ S : PermutationSystem D, S.CheckerboardColouring => b.2.shore) h

include h in
/-- The rebased state has the same colouring. -/
theorem black_of_base : st'.black = st.black :=
  congrArg (fun b : Σ S : PermutationSystem D, S.CheckerboardColouring => fun x => b.2.faceColour (b.1.left x)) h

end OState

/-! ### The disk -/

section Disk

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D}

include inv in
/-- A dart of an inner white face is not outer. -/
theorem StateInv.not_outer_of_white {w : WRec D} (hw : w ∈ st.whites) (hd : d ∈ w.ds) : ¬ st.OuterP d := by
  rintro ⟨L, hL, hdL⟩
  have nd := inv.records.faceNodup
  rw [List.flatten_append] at nd
  have h₁ : d ∈ (st.blacks ++ st.whites.map (·.ds)).flatten :=
    List.mem_flatten.mpr ⟨w.ds, List.mem_append_right _ (List.mem_map_of_mem hw), hd⟩
  exact List.disjoint_of_nodup_append nd h₁ (List.mem_flatten.mpr ⟨L, hL, hdL⟩)

include inv in
/-- **The disk of a white bigon** is listed `[d, φ d]` or `[φ d, d]`. -/
theorem WBAt.disk_ds (h : WBAt st d) {w : WRec D} (hw : w ∈ st.whites) (hd : d ∈ w.ds) :
    w.ds = [d, facePerm st.S d] ∨ w.ds = [facePerm st.S d, d] := by
  have cyc := (inv.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1
  exact eq_pair_of_mem_iff h.phi_ne.symm cyc.nodup fun x => (cyc.mem_iff hd x).trans (h.sameCycle_iff x)

omit [Fintype D] [DecidableEq D] in
/-- The reading of a white face of two darts. -/
theorem Deco.reading_pair (dc : Deco D) (w₁ w₂ : D) : dc.reading [w₁, w₂] =
    (dc.fringeLegs (dc.right w₂)).map Sum.inl ++ dc.seg (dc.right w₁) ++
      ((dc.fringeLegs (dc.right w₁)).map Sum.inl ++ dc.seg (dc.right w₂)) := by
  simp [Deco.reading, Deco.chain, Deco.entry]

include inv in
/-- **The corners of the disk hold only legs**: the disk is an inner face, which reads no mark. -/
theorem WBAt.disk_legs (h : WBAt st d) {w : WRec D} (hw : w ∈ st.whites) (hd : d ∈ w.ds) :
    (∀ x ∈ st.seg (st.S.left⁻¹ d), ∃ n, x = Sum.inl n) ∧ ∀ x ∈ st.seg (st.S.right d), ∃ n, x = Sum.inl n := by
  have hm := inv.inner_marks w hw
  have hsub : ∀ x, x ∈ st.seg (st.S.left⁻¹ d) ∨ x ∈ st.seg (st.S.right d) → x ∈ st.deco.reading w.ds := by
    intro x hx
    have hr : st.deco.right (facePerm st.S d) = st.S.left⁻¹ d := h.right_phi
    have hr' : st.deco.right d = st.S.right d := rfl
    rcases h.disk_ds inv hw hd with e | e <;> rw [e, Deco.reading_pair, hr, hr'] <;>
      rcases hx with hx | hx <;> simp only [List.mem_append] <;> tauto
  have legs : ∀ (y : D), st.black y = false → (∀ x ∈ st.seg y, x ∈ st.deco.reading w.ds) →
      ∀ x ∈ st.seg y, ∃ n, x = Sum.inl n := by
    intro y hy hin x hx
    rcases inv.seg_items y hy x hx with hl | rfl | rfl
    · exact hl
    · exact absurd (hin _ hx) hm.1
    · exact absurd (hin _ hx) hm.2
  exact ⟨legs _ h.white_a fun x hx => hsub x (.inl hx), legs _ h.white_b fun x hx => hsub x (.inr hx)⟩

end Disk

/-! ### The roots at the bigon -/

/-- **The roots for a white bigon at `d`**: `d` at its vertex, `φ d` at its vertex, the old roots elsewhere. -/
def wbRoots (S : PermutationSystem D) (d : D) (v : VRec D) : D :=
  if d ∈ v.root :: v.ds then d else if facePerm S d ∈ v.root :: v.ds then facePerm S d else v.root

/-- **The state re-rooted for a white bigon at `d`.** -/
def OState.wbRooted (st : OState D) (d : D) : OState D := st.reroot (wbRoots st.S d)

section Rooted

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D} (h : WBAt st d)

include inv h in
/-- The chosen roots of the white bigon are black. -/
theorem wbRoots_black : ∀ v ∈ st.verts, wbRoots st.S d v ∈ v.ds → st.black (wbRoots st.S d v) = true := by
  intro v hv _
  unfold wbRoots
  split_ifs
  · exact h.black_d
  · exact h.black_phi
  · exact inv.root_black hv

include inv h in
/-- The state invariant holds after rooting at the white-black dart. -/
theorem StateInv.wbRooted : StateInv Kt letters decs PM (st.wbRooted d) := inv.reroot (wbRoots_black inv h)

include inv h in
/-- Under the kit laws, rooting at the white-black dart keeps the value. -/
theorem OState.value_wbRooted (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.wbRooted d).value Kt m₁ m₂ = st.value Kt m₁ m₂ :=
  OState.value_reroot inv (wbRoots_black inv h) laws m₁ m₂

include h in
/-- The open invariant holds after rooting at the white-black dart. -/
theorem OpenInv.wbRooted (hst : OpenInv Kt letters decs PM st) : OpenInv Kt letters decs PM (st.wbRooted d) :=
  ⟨hst.inv.wbRooted h, hst.marks.reroot _, hst.roots.reroot _, hst.supply⟩

include inv in
/-- The record of a dart chosen as a root holds it as its root after re-rooting. -/
theorem StateInv.rooted_record {x : D} (hx : ∀ v ∈ st.verts, x ∈ v.root :: v.ds → wbRoots st.S d v = x) :
    ∃ (ds : List D) (T : CTree), (⟨x, ds, T⟩ : VRec D) ∈ (st.wbRooted d).verts := by
  obtain ⟨v, hv, hxv⟩ := inv.record_exists x
  have hxv' : x ∈ v.root :: v.ds := by simpa [recordHas] using hxv
  have hmem : v.reroot st.cname (wbRoots st.S d v) ∈ (st.wbRooted d).verts := List.mem_map_of_mem hv
  rw [hx v hv hxv'] at hmem
  by_cases hin : x ∈ v.ds
  · rw [v.reroot_of_mem st.cname x hin] at hmem
    exact ⟨_, _, hmem⟩
  · rw [v.reroot_of_not_mem st.cname x hin] at hmem
    have hr : x = v.root := by
      rcases List.mem_cons.mp hxv' with e | e
      · exact e
      · exact absurd e hin
    subst hr
    exact ⟨v.ds, v.tree, hmem⟩

include inv h in
/-- **The record of `d` after re-rooting**: rooted at `d`, its next darts the white corner of the disk and the deleted
`P`. -/
theorem WBAt.rooted_x : ∃ (ds : List D) (T : CTree),
    (⟨d, st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: ds, T⟩ : VRec D) ∈ (st.wbRooted d).verts := by
  obtain ⟨ds, T, hm⟩ := inv.rooted_record (x := d) fun v _ hv => by
    unfold wbRoots
    rw [ite_eq_left hv]
  have cyc := (inv.wbRooted h).records.vertCycle (d, ds) (List.mem_map_of_mem hm)
  have h₁ : st.S.left⁻¹ d ≠ d := fun e => h.left_ne (by
    have := congrArg st.S.left e
    rwa [left_left_inv, eq_comm] at this)
  have h₂ : st.S.left⁻¹ (st.S.left⁻¹ d) ≠ d := fun e => h.left_left_ne (by
    have := congrArg (fun z => st.S.left (st.S.left z)) e
    simp only [left_left_inv] at this
    exact this.symm)
  obtain ⟨rest, hrest⟩ := cyc.cons_cons_cons h₁ h₂
  change ds = st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: rest at hrest
  subst hrest
  exact ⟨rest, T, hm⟩

include inv h in
/-- **The record of `φ d` after re-rooting**: rooted at `φ d`, its next darts the white corner of the disk and the
deleted `Q`. -/
theorem WBAt.rooted_y : ∃ (ds : List D) (T : CTree),
    (⟨facePerm st.S d, st.S.right d :: st.S.left⁻¹ (st.S.right d) :: ds, T⟩ : VRec D) ∈
      (st.wbRooted d).verts := by
  obtain ⟨ds, T, hm⟩ := inv.rooted_record (x := facePerm st.S d) fun v hv hev => by
    unfold wbRoots
    have hd : d ∉ v.root :: v.ds := by
      intro hdv
      apply h.not_sameVertex
      exact inv.record_sameCycle hv (by simpa [recordHas] using hdv) (by simpa [recordHas] using hev)
    rw [ite_eq_right hd, ite_eq_left hev]
  have cyc := (inv.wbRooted h).records.vertCycle (facePerm st.S d, ds) (List.mem_map_of_mem hm)
  have h₁ : st.S.left⁻¹ (facePerm st.S d) ≠ facePerm st.S d := fun e => h.left_phi_ne (by
    have := congrArg st.S.left e
    rwa [left_left_inv, eq_comm] at this)
  have h₂ : st.S.left⁻¹ (st.S.left⁻¹ (facePerm st.S d)) ≠ facePerm st.S d := fun e => h.left_left_phi_ne (by
    have := congrArg (fun z => st.S.left (st.S.left z)) e
    simp only [left_left_inv] at this
    exact this.symm)
  obtain ⟨rest, hrest⟩ := cyc.cons_cons_cons h₁ h₂
  change ds = st.S.left⁻¹ (facePerm st.S d) :: st.S.left⁻¹ (st.S.left⁻¹ (facePerm st.S d)) :: rest at hrest
  rw [← WBAt.right_eq st d] at hrest
  subst hrest
  exact ⟨rest, T, hm⟩

end Rooted

end SymPlGH.Decision.Even.Open
