module

public import SymPlGH.Paper.Section14RecordMoveWBClearGhostFreeStages
public import SymPlGH.Paper.Section14RecordMoveM2NextLegless
public import SymPlGH.Paper.Section14RecordMoveWBClearReorder

/-!
# The ghosts of the cleared state of a white bigon have no legs (proof of Theorem 14.10, `Clearing`)

The lift of a clean state cleared at a white bigon has only legless ghosts (`wbClear_leglessGhosts`): the two root
trees of the bigon are one COPY vertex over the stack on the leaf of the deleted corner and chains of the normal
form of a tree without an empty equality tensor; every other vertex keeps its lifted tree, whose only possible ghost
is an empty equality tensor; the fringes hold no ghost. So the cleaning keeps the faces of the cleared state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

mutual
/-- A tree without an empty equality tensor does not fade. -/
theorem CTree.not_fades_of_noNil : ∀ {t : CTree}, t.NoNil → ¬ t.Fades
  | .copy .nil, h, _ => h.1 rfl
  | .copy (.cons u rest), h, hf => CTree.not_fades_of_noNil h.2.1 hf.1
  | .strip _ _ _ c, h, hf => CTree.not_fades_of_noNil (t := c) h hf
  | .decoder _ _, _, hf => hf
  | .leaf _, _, hf => hf

/-- A tree without an empty equality tensor has legless ghosts (none at all). -/
theorem CTree.leglessGhosts_of_noNil : ∀ {t : CTree}, t.NoNil → t.LeglessGhosts
  | .copy cs, h => CForest.leglessGhosts_of_noNil h.2
  | .strip _ _ _ c, h => ⟨fun hf => absurd hf (CTree.not_fades_of_noNil (t := c) h),
      CTree.leglessGhosts_of_noNil (t := c) h⟩
  | .decoder _ _, _ => trivial
  | .leaf _, _ => trivial

theorem CForest.leglessGhosts_of_noNil : ∀ {cs : CForest}, cs.NoNilF → cs.LeglessGhostsF
  | .nil, _ => trivial
  | .cons _ rest, h => ⟨CTree.leglessGhosts_of_noNil h.1, CForest.leglessGhosts_of_noNil (cs := rest) h.2⟩
end

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-! ## The records along the stages -/

theorem mem_bigonRootNext_verts {st : OState D} {r : D} {ds : List D} {T : CTree}
    {blk : StripStack → List ℕ → List (List ℕ × List ℕ)} (hv : (⟨r, ds, T⟩ : VRec D) ∈ st.verts) {u : VRec D}
    (hu : u ∈ (st.bigonRootNext r ds T blk).verts) (hr : u.root ≠ r) : u ∈ st.verts := by
  have hu' : u ∈ (listSplit st.verts ⟨r, ds, T⟩).1 ++
      ⟨r, ds, .copy (CForest.ofList (T.pushNF blk [] []).1)⟩ :: (listSplit st.verts ⟨r, ds, T⟩).2 := hu
  have h := mem_of_mem_split hu' fun e => hr (by rw [e])
  rw [listSplit_spec hv]
  exact mem_split_of_mem h

theorem mem_graftOutNext_verts {st : OState D} {r : D} {ds : List D} {gs rest : List CTree}
    (hv : (⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩ : VRec D) ∈ st.verts) {u : VRec D}
    (hu : u ∈ (st.graftOutNext r ds gs rest).verts) (hr : u.root ≠ r) : u ∈ st.verts := by
  have hu' : u ∈ (listSplit st.verts ⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩).1 ++
      ⟨r, ds, .copy (CForest.ofList rest)⟩ ::
        (listSplit st.verts ⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩).2 := hu
  have h := mem_of_mem_split hu' fun e => hr (by rw [e])
  rw [listSplit_spec hv]
  exact mem_split_of_mem h

theorem mem_passAtNext_verts {st : OState D} {r₀ : D} {ds : List D} {T : CTree} {k : D} {yf ys : List ℕ}
    (hv : (⟨r₀, ds, T⟩ : VRec D) ∈ st.verts) {u : VRec D}
    (hu : u ∈ (st.passAtNext Kt r₀ ds T k yf ys).verts) (hr : u.root ≠ r₀) : u ∈ st.verts := by
  have hu' : u ∈ (listSplit st.verts ⟨r₀, ds, T⟩).1 ++
      ⟨r₀, ds, (st.passNorm k).passTree Kt T k ys⟩ :: (listSplit st.verts ⟨r₀, ds, T⟩).2 := hu
  have h := mem_of_mem_split hu' fun e => hr (by rw [e])
  rw [listSplit_spec hv]
  exact mem_split_of_mem h

/-- Two records of a state with the same root are the same. -/
theorem StateInv.eq_of_root {st : OState D} (inv : StateInv Kt letters decs PM st) {u v : VRec D}
    (hu : u ∈ st.verts) (hv : v ∈ st.verts) (h : u.root = v.root) : u = v := by
  by_contra hne
  obtain ⟨A, B, e⟩ := List.append_of_mem hu
  have hvAB : v ∈ A ++ B := mem_of_mem_split (by rw [← e]; exact hv) (Ne.symm hne)
  have gd : ∀ x ∈ v.root :: v.ds, x ∉ u.root :: u.ds := by
    intro x hx hxu
    have nd := inv.records.vertNodup
    rw [e, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons] at nd
    have hx' : x ∈ ((A ++ B).map fun (w : VRec D) => (w.root, w.ds)).flatMap fun (p : D × List D) => p.1 :: p.2 :=
      List.mem_flatMap.mpr ⟨(v.root, v.ds), List.mem_map_of_mem hvAB, hx⟩
    rw [List.map_append, List.flatMap_append] at hx'
    rcases List.mem_append.mp hx' with h₁ | h₁
    · exact (List.nodup_append.mp nd).2.2 x h₁ x (List.mem_append_left _ hxu) rfl
    · exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.2 x hxu x h₁ rfl
  exact gd v.root List.mem_cons_self (by rw [← h]; exact List.mem_cons_self)

/-- **The records of the cleared state other than those of `d` and `φ d`** are records of the re-rooted state. -/
theorem wbClear_others (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st) {d : D}
    (h : WBAt st d) {u : VRec D} (hu : u ∈ (st.wbClear Kt d).verts) (hud : u.root ≠ d)
    (huy : u.root ≠ facePerm st.S d) : u ∈ (st.wbRooted d).verts := by
  have inv := hst.inv
  have hne₁ : facePerm st.S d ≠ d := h.phi_ne
  -- re-rooted at `d` and `φ d`
  have hst₁ := hst.wbRooted h
  have h₁ : WBAt (st.wbRooted d) d := ⟨h.move, h.white, h.shoreL⟩
  have hx₁ : (⟨d, st.wbDsX d, (st.wbRecX d).2⟩ : VRec D) ∈ (st.wbRooted d).verts := by
    obtain ⟨dsx, Tx, hm⟩ := h.rooted_x inv
    exact Classical.epsilon_spec (p := fun p : List D × CTree =>
      (⟨d, st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: p.1, p.2⟩ : VRec D) ∈ (st.wbRooted d).verts)
      ⟨(dsx, Tx), hm⟩
  have hy₁ : (⟨facePerm st.S d, st.wbDsY d, (st.wbRecY d).2⟩ : VRec D) ∈ (st.wbRooted d).verts := by
    obtain ⟨dsy, Ty, hm⟩ := h.rooted_y inv
    exact Classical.epsilon_spec (p := fun p : List D × CTree =>
      (⟨facePerm st.S d, st.S.right d :: st.S.left⁻¹ (st.S.right d) :: p.1, p.2⟩ : VRec D) ∈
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
      ((st.wbPartsX d).2.1 :: (st.wbPartsX d).2.2)).graftOutNext (facePerm st.S d) (st.wbDsY d) (st.wbPartsY d).1
        ((st.wbPartsY d).2.1 :: (st.wbPartsY d).2.2)
    rw [← epx, ← epy]
    rfl
  -- the chains as stacks
  have hc₂ : st₂.cname = st.cname := cname₂
  have hc₁ : (st.wbRooted d).cname = st.cname := rfl
  have echx := hchx.eq_chainStack
  have echy := hchy.eq_chainStack
  rw [hc₁] at echx
  rw [hc₂] at echy
  have hy₅' : (⟨facePerm st.S d, st.wbDsY d, .copy (CForest.ofList
      (stackOn chy.chainStack (.leaf (st₅.cname (st.S.left⁻¹ (st.S.right d)))) :: resty))⟩ : VRec D) ∈ st₅.verts := by
    rw [hc₅, ← echy]
    exact hy₅
  -- the pass of the deleted `Q`
  have hkb : st.S.left⁻¹ (st.S.right d) ∈ st.wbDsY d := by simp [OState.wbDsY]
  have hbkb : st₅.black (st.S.left⁻¹ (st.S.right d)) = true := by
    rw [OState.black_of_base base₅']; exact h.black_kb
  have hnekb : st₅.S.right (st.S.left⁻¹ (st.S.right d)) ≠ st₅.S.left (st.S.left⁻¹ (st.S.right d)) :=
    WBAt.right_ne_left st₅ _
  have hlkb : st₅.S.left (st₅.S.left (st.S.left⁻¹ (st.S.right d))) ≠
      st₅.S.right (st₅.S.left (st.S.left⁻¹ (st.S.right d))) := by
    rw [hS₅]; exact h.loop_kb
  obtain ⟨st₆, sy, est₆, esy, hst₆, val₆, base₆, blacks₆, whites₆, cname₆, hy₆, oth₆, fr₆, fr₆'⟩ :=
    hst₅.passAtNext_spec laws hy₅' hkb hbkb hnekb hlkb
      (hst₅.inv.passNames_spec laws hst₅.supply (listSplit_spec hy₅') hkb hbkb hnekb hlkb)
  have hx₆ := oth₆ _ hx₅ hne₁.symm
  have base₆' : st₆.base = st.base := base₆.trans base₅'
  have hS₆ : st₆.S = st.S := OState.S_of_base base₆'
  have hc₆ : st₆.cname = st.cname := cname₆.trans hc₅
  -- the pass of the deleted `P`
  have hx₆' : (⟨d, st.wbDsX d, .copy (CForest.ofList
      (stackOn chx.chainStack (.leaf (st₆.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ st₆.verts := by
    rw [hc₆, ← echx]
    exact hx₆
  have hkz : st.S.left⁻¹ (st.S.left⁻¹ d) ∈ st.wbDsX d := by simp [OState.wbDsX]
  have hbkz : st₆.black (st.S.left⁻¹ (st.S.left⁻¹ d)) = true := by
    rw [OState.black_of_base base₆']; exact h.black_kz
  have hnekz : st₆.S.right (st.S.left⁻¹ (st.S.left⁻¹ d)) ≠ st₆.S.left (st.S.left⁻¹ (st.S.left⁻¹ d)) :=
    WBAt.right_ne_left st₆ _
  have hlkz : st₆.S.left (st₆.S.left (st.S.left⁻¹ (st.S.left⁻¹ d))) ≠
      st₆.S.right (st₆.S.left (st.S.left⁻¹ (st.S.left⁻¹ d))) := by
    rw [hS₆]; exact h.loop_kz
  obtain ⟨st₇, sx, est₇, esx, hst₇, val₇, base₇, blacks₇, whites₇, cname₇, hx₇, oth₇, fr₇, fr₇'⟩ :=
    hst₆.passAtNext_spec laws hx₆' hkz hbkz hnekz hlkz
      (hst₆.inv.passNames_spec laws hst₆.supply (listSplit_spec hx₆') hkz hbkz hnekz hlkz)
  have hy₇ := oth₇ _ hy₆ hne₁
  have base₇' : st₇.base = st.base := base₇.trans base₆'
  have hc₇ : st₇.cname = st.cname := cname₇.trans hc₆
  -- the last stages are the definitions
  have e₆ : st₆ = st.wbStage₆ Kt d := by
    rw [est₆, e₅]
    show _ = (st.wbStage₅ d).passAtNext Kt (facePerm st.S d) (st.wbDsY d) (.copy (CForest.ofList
      (stackOn (st.wbPartsY d).2.1.chainStack (.leaf (st.cname (st.S.left⁻¹ (st.S.right d)))) ::
        (st.wbPartsY d).2.2))) (st.S.left⁻¹ (st.S.right d))
      ((st.wbStage₅ d).passNames Kt (st.S.left⁻¹ (st.S.right d))).1
      ((st.wbStage₅ d).passNames Kt (st.S.left⁻¹ (st.S.right d))).2
    rw [← epy]
    rfl
  -- back along the stages
  have hv₆ : (⟨d, st.wbDsX d, st.wbTreeX d⟩ : VRec D) ∈ (st.wbStage₆ Kt d).verts := by
    rw [← e₆]
    have : st.wbTreeX d = .copy (CForest.ofList
        (stackOn chx.chainStack (.leaf (st₆.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) :: restx)) := by
      rw [hc₆, OState.wbTreeX, ← epx]
    rw [this]; exact hx₆'
  have u₆ : u ∈ (st.wbStage₆ Kt d).verts := mem_passAtNext_verts hv₆ hu hud
  have hv₅ : (⟨facePerm st.S d, st.wbDsY d, st.wbTreeY d⟩ : VRec D) ∈ (st.wbStage₅ d).verts := by
    rw [← e₅]
    have : st.wbTreeY d = .copy (CForest.ofList
        (stackOn chy.chainStack (.leaf (st₅.cname (st.S.left⁻¹ (st.S.right d)))) :: resty)) := by
      rw [hc₅, OState.wbTreeY, ← epy]
    rw [this]; exact hy₅'
  have u₅ : u ∈ (st.wbStage₅ d).verts := mem_passAtNext_verts hv₅ u₆ huy
  have hy₄' : (⟨facePerm st.S d, st.wbDsY d, .copy (CForest.ofList
      ((st.wbPartsY d).1 ++ (st.wbPartsY d).2.1 :: (st.wbPartsY d).2.2))⟩ : VRec D) ∈
      ((st.wbStage₃ d).graftOutNext d (st.wbDsX d) (st.wbPartsX d).1
        ((st.wbPartsX d).2.1 :: (st.wbPartsX d).2.2)).verts := by
    rw [← epy, ← epx, ← e₃]
    rw [est₄] at hy₄
    exact hy₄
  have u₄ : u ∈ ((st.wbStage₃ d).graftOutNext d (st.wbDsX d) (st.wbPartsX d).1
      ((st.wbPartsX d).2.1 :: (st.wbPartsX d).2.2)).verts := mem_graftOutNext_verts hy₄' u₅ huy
  have hx₃' : (⟨d, st.wbDsX d, .copy (CForest.ofList
      ((st.wbPartsX d).1 ++ (st.wbPartsX d).2.1 :: (st.wbPartsX d).2.2))⟩ : VRec D) ∈ (st.wbStage₃ d).verts := by
    rw [← epx, ← e₃]; exact hx₃
  have u₃ : u ∈ (st.wbStage₃ d).verts := mem_graftOutNext_verts hx₃' u₄ hud
  have hy₂' : (⟨facePerm st.S d, st.wbDsY d, (st.wbRecY d).2⟩ : VRec D) ∈ (st.wbStage₂ d).verts := by
    rw [← e₂]; exact hy₂
  have u₂ : u ∈ (st.wbStage₂ d).verts := mem_bigonRootNext_verts hy₂' u₃ huy
  exact mem_bigonRootNext_verts hx₁ u₂ hud

end SymPlGH.Decision.Even.Open
