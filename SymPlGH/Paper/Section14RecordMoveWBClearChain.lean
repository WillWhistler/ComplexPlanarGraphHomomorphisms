module

public import SymPlGH.Paper.Section14RecordMoveWBClearRerootComm

/-!
# The clearing of a white bigon, one vertex at a time (proof of Theorem 14.10, `Clearing`)

The record clears the two vertices of the bigon one after the other, each re-rooted at its own dart. On the state
this is: re-root the lift at `d`, make the root tree of `d` bare and move its grafts, re-root at `φ d`, make the root
tree of `φ d` bare and move its grafts. This is the state of the clearing before its two passes (`OState.wbStage₅`):
re-rooting at `φ d` commutes with the clearing at `d` (`reroot_bigonRootNext`, `reroot_graftOutNext`), the two
re-rootings are the re-rooting of the white bigon (`reroot_reroot_wbRooted`), and the grafts at `d` move past the
clearing of the root tree of `φ d` (`graftOutNext_bigonRootNext_comm`) (`WBAt.wbStage₅_eq_clears`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : PlaneMaps Kt.dim ℂ} {st : OState D} {d : D}

/-- The choice of the root at a dart: the dart when the record holds it, its root otherwise. -/
def rootAtD (x : D) (v : VRec D) : D := if x ∈ v.ds then x else v.root

/-- A record of a re-rooted state whose darts miss the chosen dart of the second re-rooting is a record before it. -/
theorem mem_of_mem_reroot_miss {A : OState D} (hnd : ∀ v ∈ A.verts, (v.root :: v.ds).Nodup) {y : D} {w : VRec D}
    (hw : w ∈ (A.reroot (rootAtD y)).verts) (hy : y ∉ w.root :: w.ds) : w ∈ A.verts := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
  have hya : y ∉ a.root :: a.ds := fun h => hy ((VRec.mem_reroot_iff_wb A.cname a _ y).mpr h)
  have hr : rootAtD y a = a.root := if_neg fun h => hya (List.mem_cons_of_mem _ h)
  rw [hr, VRec.reroot_self_wb A.cname a (hnd a ha)]
  exact ha

theorem reroot_fix_miss (cname : D → ℕ) {y : D} {v : VRec D} (hnd : (v.root :: v.ds).Nodup)
    (hy : y ∉ v.root :: v.ds) : v.reroot cname (rootAtD y v) = v := by
  have hr : rootAtD y v = v.root := if_neg fun h => hy (List.mem_cons_of_mem _ h)
  rw [hr, VRec.reroot_self_wb cname v hnd]

/-- **The state before the two passes is the clearing of the two vertices, each re-rooted at its dart.** -/
theorem WBAt.wbStage₅_eq_clears (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st)
    (h : WBAt st d) :
    (((((st.reroot (rootAtD d)).bigonRootNext d (st.wbDsX d) (st.wbRecX d).2
        (freshBlock (st.wbRooted d).ltr (st.wbRooted d).rootBareAvoid)).graftOutNext d (st.wbDsX d)
        (st.wbPartsX d).1 ((st.wbPartsX d).2.1 :: (st.wbPartsX d).2.2)).reroot
          (rootAtD (SymPlGH.Decision.Even.Open.facePerm st.S d))).bigonRootNext
        (SymPlGH.Decision.Even.Open.facePerm st.S d) (st.wbDsY d) (st.wbRecY d).2
        (freshBlock (st.wbStage₂ d).ltr (st.wbStage₂ d).rootBareAvoid)).graftOutNext
        (SymPlGH.Decision.Even.Open.facePerm st.S d) (st.wbDsY d) (st.wbPartsY d).1
        ((st.wbPartsY d).2.1 :: (st.wbPartsY d).2.2) = st.wbStage₅ d := by
  have inv := hst.inv
  have hne₁ : SymPlGH.Decision.Even.Open.facePerm st.S d ≠ d := h.phi_ne
  -- re-rooted at `d` and `φ d`
  have hst₁ := hst.wbRooted h
  have h₁ : WBAt (st.wbRooted d) d := ⟨h.move, h.white, h.shoreL⟩
  have hx₁ : (⟨d, st.wbDsX d, (st.wbRecX d).2⟩ : VRec D) ∈ (st.wbRooted d).verts := by
    obtain ⟨dsx, Tx, hm⟩ := h.rooted_x inv
    exact Classical.epsilon_spec (p := fun p : List D × CTree =>
      (⟨d, st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: p.1, p.2⟩ : VRec D) ∈ (st.wbRooted d).verts)
      ⟨(dsx, Tx), hm⟩
  have hy₁ : (⟨SymPlGH.Decision.Even.Open.facePerm st.S d, st.wbDsY d, (st.wbRecY d).2⟩ : VRec D) ∈ (st.wbRooted d).verts := by
    obtain ⟨dsy, Ty, hm⟩ := h.rooted_y inv
    exact Classical.epsilon_spec (p := fun p : List D × CTree =>
      (⟨SymPlGH.Decision.Even.Open.facePerm st.S d, st.S.right d :: st.S.left⁻¹ (st.S.right d) :: p.1, p.2⟩ : VRec D) ∈
        (st.wbRooted d).verts) ⟨(dsy, Ty), hm⟩
  obtain ⟨w₀, hw₀, hdw₀⟩ := h.disk_mem inv
  have hlegs₁ := h₁.disk_legs hst₁.inv (w := w₀) hw₀ hdw₀
  -- the root tree of `x`
  obtain ⟨st₂, gsx, chx, restx, est₂, hpx, hst₂, val₂, base₂, blacks₂, whites₂, cname₂, hx₂, hgx, hchx, oth₂⟩ :=
    hst₁.bigonRootNext_spec laws hx₁ hlegs₁.1 (freshBlock_spec hst₁.supply _)
  have base₂' : st₂.base = st.base := base₂
  have hS₂ : st₂.S = st.S := OState.S_of_base base₂'
  have hy₂ := oth₂ _ hy₁ hne₁
  obtain ⟨w₂, hw₂, ew₂⟩ := mem_whites_of_map (f := id) whites₂ hw₀
  have hdw₂ : d ∈ w₂.ds := by rw [ew₂]; exact hdw₀
  have h₂ := h.of_base base₂' hst₂.inv ⟨w₂, hw₂, hdw₂⟩
  have hlegs₂ := h₂.disk_legs hst₂.inv hw₂ hdw₂
  rw [hS₂] at hlegs₂
  -- the root tree of `y`
  obtain ⟨st₃, gsy, chy, resty, est₃, hpy, hst₃, val₃, base₃, blacks₃, whites₃, cname₃, hy₃, hgy, hchy, oth₃⟩ :=
    hst₂.bigonRootNext_spec laws hy₂ hlegs₂.2 (freshBlock_spec hst₂.supply _)
  have hx₃ := oth₃ _ hx₂ hne₁.symm
  obtain ⟨w₃, hw₃, ew₃⟩ := mem_whites_of_map (f := id) whites₃ hw₂
  -- the grafts
  obtain ⟨st₄, est₄, hst₄, val₄, base₄, blacks₄, whites₄, cname₄, hx₄, oth₄⟩ := hst₃.graftOutNext_spec laws hx₃ hgx
  have hy₄ := oth₄ _ hy₃ hne₁
  obtain ⟨st₅, est₅, hst₅, val₅, base₅, blacks₅, whites₅, cname₅, hy₅, oth₅⟩ := hst₄.graftOutNext_spec laws hy₄ hgy
  have hx₅ := oth₅ _ hx₄ hne₁.symm
  have hw₅ : w₃ ∈ st₅.whites := by rw [whites₅, whites₄]; exact hw₃
  have base₅' : st₅.base = st.base := base₅.trans (base₄.trans (base₃.trans base₂'))
  have hS₅ : st₅.S = st.S := OState.S_of_base base₅'
  have hc₅ : st₅.cname = st.cname := cname₅.trans (cname₄.trans (cname₃.trans cname₂))
  -- the stages are the definitions
  have e₂ : st₂ = st.wbStage₂ d := est₂
  have epx : (gsx, chx, restx) = st.wbPartsX d := hpx
  have e₃ : st₃ = st.wbStage₃ d := by rw [est₃, e₂]; rfl
  have epy : (gsy, chy, resty) = st.wbPartsY d := by rw [hpy, e₂]; rfl
  have e₅ : st₅ = st.wbStage₅ d := by
    rw [est₅, est₄, e₃]
    show _ = ((st.wbStage₃ d).graftOutNext d (st.wbDsX d) (st.wbPartsX d).1
      ((st.wbPartsX d).2.1 :: (st.wbPartsX d).2.2)).graftOutNext (SymPlGH.Decision.Even.Open.facePerm st.S d) (st.wbDsY d) (st.wbPartsY d).1
        ((st.wbPartsY d).2.1 :: (st.wbPartsY d).2.2)
    rw [← epx, ← epy]
    rfl
  -- the two vertices of the bigon are distinct
  set y := SymPlGH.Decision.Even.Open.facePerm st.S d with hy
  have hdy : ∀ v ∈ st.verts, d ∈ v.root :: v.ds → y ∉ v.root :: v.ds := fun v hv hd hy' =>
    h.not_sameVertex (inv.record_sameCycle hv (by simpa [recordHas] using hd) (by simpa [recordHas, hy] using hy'))
  have hnd : ∀ v ∈ st.verts, (v.root :: v.ds).Nodup := fun v hv => inv.vert_nodup hv
  have hW : (st.reroot (rootAtD d)).reroot (rootAtD y) = st.wbRooted d := reroot_reroot_wbRooted st d hdy hnd
  set A := st.reroot (rootAtD d) with hA
  have invA : StateInv Kt letters decs PM A := inv.reroot fun v hv hm => by
    unfold rootAtD at hm ⊢
    by_cases hdv : d ∈ v.ds
    · rw [if_pos hdv]; exact h.black_d
    · rw [if_neg hdv]; exact inv.root_black hv
  have hndA : ∀ v ∈ A.verts, (v.root :: v.ds).Nodup := fun v hv => invA.vert_nodup hv
  -- the record of `d` misses `φ d`
  have hyX : y ∉ d :: st.wbDsX d := fun hy' =>
    h.not_sameVertex (hst₁.inv.record_sameCycle hx₁ (by simp [recordHas]) (by simpa [recordHas, hy] using hy'))
  have hnX : (d :: st.wbDsX d).Nodup := hst₁.inv.vert_nodup hx₁
  have hxA : (⟨d, st.wbDsX d, (st.wbRecX d).2⟩ : VRec D) ∈ A.verts :=
    mem_of_mem_reroot_miss hndA (by rw [hW]; exact hx₁) hyX
  have hndW : (A.verts.map fun v => v.reroot A.cname (rootAtD y v)).Nodup := by
    have := StateInv.verts_nodup' hst₁.inv
    rw [← hW] at this; exact this
  have step1 := reroot_bigonRootNext (f := rootAtD y) A hxA hndW (reroot_fix_miss _ hnX hyX)
    (blk := freshBlock (st.wbRooted d).ltr (st.wbRooted d).rootBareAvoid) (reroot_fix_miss _ hnX hyX)
  have hS2 : (A.bigonRootNext d (st.wbDsX d) (st.wbRecX d).2
      (freshBlock (st.wbRooted d).ltr (st.wbRooted d).rootBareAvoid)).reroot (rootAtD y) = st₂ := by
    rw [← step1, hW, e₂]; rfl
  -- the grafts at `d`
  obtain rfl : gsx = (st.wbPartsX d).1 := by rw [← epx]
  obtain rfl : chx = (st.wbPartsX d).2.1 := by rw [← epx]
  obtain rfl : restx = (st.wbPartsX d).2.2 := by rw [← epx]
  set B := A.bigonRootNext d (st.wbDsX d) (st.wbRecX d).2
    (freshBlock (st.wbRooted d).ltr (st.wbRooted d).rootBareAvoid) with hB
  have hBv : ∀ v ∈ B.verts, (v.root :: v.ds).Nodup := by
    intro v hv
    have hsp := listSplit_spec hxA
    have hv' : v ∈ (listSplit A.verts ⟨d, st.wbDsX d, (st.wbRecX d).2⟩).1 ++
        ⟨d, st.wbDsX d, .copy (CForest.ofList ((st.wbRecX d).2.pushNF
          (freshBlock (st.wbRooted d).ltr (st.wbRooted d).rootBareAvoid) [] []).1)⟩ ::
        (listSplit A.verts ⟨d, st.wbDsX d, (st.wbRecX d).2⟩).2 := hv
    rcases List.mem_append.mp hv' with h' | h'
    · exact hndA v (by rw [hsp]; exact List.mem_append_left _ h')
    · rcases List.mem_cons.mp h' with rfl | h'
      · exact hnX
      · exact hndA v (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h'))
  have hxB : (⟨d, st.wbDsX d, .copy (CForest.ofList ((st.wbPartsX d).1 ++ (st.wbPartsX d).2.1 ::
      (st.wbPartsX d).2.2))⟩ : VRec D) ∈ B.verts :=
    mem_of_mem_reroot_miss hBv (by rw [hS2]; exact hx₂) hyX
  have hndB : (B.verts.map fun v => v.reroot B.cname (rootAtD y v)).Nodup := by
    have := StateInv.verts_nodup' hst₂.inv
    rw [← hS2] at this; exact this
  have step2 := reroot_graftOutNext (f := rootAtD y) B hxB hndB (reroot_fix_miss _ hnX hyX)
    (reroot_fix_miss _ hnX hyX)
  rw [← step2, hS2]
  -- the grafts at `d` move past the clearing of the root tree of `φ d`
  subst e₂
  have hb : BlockFresh (st.wbStage₂ d).ltr (st.wbStage₂ d).rootBareAvoid
      (freshBlock (st.wbStage₂ d).ltr (st.wbStage₂ d).rootBareAvoid) := freshBlock_spec hst₂.supply _
  have hx₂' : (⟨d, st.wbDsX d, .copy (CForest.ofList ((st.wbPartsX d).1 ++ (st.wbPartsX d).2.1 ::
      (st.wbPartsX d).2.2))⟩ : VRec D) ∈ (st.wbStage₂ d).verts := hx₂
  have hb' := blockFresh_graftOutNext hst₂.inv hx₂' hb
  rw [← graftOutNext_bigonRootNext_comm hst₂.inv hx₂' hy₂ hne₁.symm hgx hb hb']
  rfl

end SymPlGH.Paper.Section14Record
