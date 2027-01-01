module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassAuto

/-!
# The two passes of the clearing of a white bigon, with their data (proof of Theorem 14.10, `Clearing`)

The clearing of the white bigon `[d, φ d]` (`OState.wbClear`) ends with two passes: of the deleted corner
`L⁻¹ (R d)` at the vertex `φ d`, after the grafts (`OState.wbStage₅`), and of the deleted corner `L⁻¹ (L⁻¹ d)` at the
vertex `d` after it (`OState.wbStage₆`). Each state before a pass has the open invariant, holds the record of its
vertex, and has the data of that pass with its names (`WBAt.wbClear_passData`).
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

/-- **The data of the two passes of the clearing.** -/
theorem WBAt.wbClear_passData (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st)
    (h : WBAt st d) :
    OpenInv Kt letters decs PM (st.wbStage₅ d) ∧
      (⟨SymPlGH.Decision.Even.Open.facePerm st.S d, st.wbDsY d, st.wbTreeY d⟩ : VRec D) ∈ (st.wbStage₅ d).verts ∧
      PassData Kt ((st.wbStage₅ d).passNorm (st.S.left⁻¹ (st.S.right d)))
        (listSplit (st.wbStage₅ d).verts ⟨SymPlGH.Decision.Even.Open.facePerm st.S d, st.wbDsY d, st.wbTreeY d⟩).1
        (listSplit (st.wbStage₅ d).verts ⟨SymPlGH.Decision.Even.Open.facePerm st.S d, st.wbDsY d, st.wbTreeY d⟩).2
        (SymPlGH.Decision.Even.Open.facePerm st.S d) (st.wbDsY d) (st.wbTreeY d) (st.S.left⁻¹ (st.S.right d))
        ((st.wbStage₅ d).passNames Kt (st.S.left⁻¹ (st.S.right d))).1
        ((st.wbStage₅ d).passNames Kt (st.S.left⁻¹ (st.S.right d))).2 ∧
      OpenInv Kt letters decs PM (st.wbStage₆ Kt d) ∧
      (⟨d, st.wbDsX d, st.wbTreeX d⟩ : VRec D) ∈ (st.wbStage₆ Kt d).verts ∧
      PassData Kt ((st.wbStage₆ Kt d).passNorm (st.S.left⁻¹ (st.S.left⁻¹ d)))
        (listSplit (st.wbStage₆ Kt d).verts ⟨d, st.wbDsX d, st.wbTreeX d⟩).1
        (listSplit (st.wbStage₆ Kt d).verts ⟨d, st.wbDsX d, st.wbTreeX d⟩).2
        d (st.wbDsX d) (st.wbTreeX d) (st.S.left⁻¹ (st.S.left⁻¹ d))
        ((st.wbStage₆ Kt d).passNames Kt (st.S.left⁻¹ (st.S.left⁻¹ d))).1
        ((st.wbStage₆ Kt d).passNames Kt (st.S.left⁻¹ (st.S.left⁻¹ d))).2 := by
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
  -- the chains as stacks
  have hc₂ : st₂.cname = st.cname := cname₂
  have hc₁ : (st.wbRooted d).cname = st.cname := rfl
  have echx := hchx.eq_chainStack
  have echy := hchy.eq_chainStack
  rw [hc₁] at echx
  rw [hc₂] at echy
  have hy₅' : (⟨SymPlGH.Decision.Even.Open.facePerm st.S d, st.wbDsY d, .copy (CForest.ofList
      (SymPlGH.Decision.Even.Open.stackOn chy.chainStack (.leaf (st₅.cname (st.S.left⁻¹ (st.S.right d)))) :: resty))⟩ : VRec D) ∈ st₅.verts := by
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
      (SymPlGH.Decision.Even.Open.stackOn chx.chainStack (.leaf (st₆.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ st₆.verts := by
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
    show _ = (st.wbStage₅ d).passAtNext Kt (SymPlGH.Decision.Even.Open.facePerm st.S d) (st.wbDsY d) (.copy (CForest.ofList
      (SymPlGH.Decision.Even.Open.stackOn (st.wbPartsY d).2.1.chainStack (.leaf (st.cname (st.S.left⁻¹ (st.S.right d)))) ::
        (st.wbPartsY d).2.2))) (st.S.left⁻¹ (st.S.right d))
      ((st.wbStage₅ d).passNames Kt (st.S.left⁻¹ (st.S.right d))).1
      ((st.wbStage₅ d).passNames Kt (st.S.left⁻¹ (st.S.right d))).2
    rw [← epy]
    rfl
  have e₇ : st₇ = st.wbClear Kt d := by
    rw [est₇, e₆]
    show _ = (st.wbStage₆ Kt d).passAtNext Kt d (st.wbDsX d) (.copy (CForest.ofList
      (SymPlGH.Decision.Even.Open.stackOn (st.wbPartsX d).2.1.chainStack (.leaf (st.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) ::
        (st.wbPartsX d).2.2))) (st.S.left⁻¹ (st.S.left⁻¹ d))
      ((st.wbStage₆ Kt d).passNames Kt (st.S.left⁻¹ (st.S.left⁻¹ d))).1
      ((st.wbStage₆ Kt d).passNames Kt (st.S.left⁻¹ (st.S.left⁻¹ d))).2
    rw [← epx]
    rfl
  have hyT : (CTree.copy (CForest.ofList
      (SymPlGH.Decision.Even.Open.stackOn chy.chainStack (.leaf (st₅.cname (st.S.left⁻¹ (st.S.right d)))) :: resty))) = st.wbTreeY d := by
    rw [hc₅]; unfold OState.wbTreeY; rw [← epy]
  have hxT : (CTree.copy (CForest.ofList
      (SymPlGH.Decision.Even.Open.stackOn chx.chainStack (.leaf (st₆.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) :: restx))) = st.wbTreeX d := by
    rw [hc₆]; unfold OState.wbTreeX; rw [← epx]
  rw [hyT] at hy₅'
  rw [hxT] at hx₆'
  obtain ⟨dat₁, -, -⟩ := hst₅.inv.passNext_of_names laws (listSplit_spec hy₅') hkb hbkb hnekb hlkb
    (hst₅.inv.passNames_spec laws hst₅.supply (listSplit_spec hy₅') hkb hbkb hnekb hlkb)
  obtain ⟨dat₂, -, -⟩ := hst₆.inv.passNext_of_names laws (listSplit_spec hx₆') hkz hbkz hnekz hlkz
    (hst₆.inv.passNames_spec laws hst₆.supply (listSplit_spec hx₆') hkz hbkz hnekz hlkz)
  subst e₅ e₆
  exact ⟨hst₅, hy₅', dat₁, hst₆, hx₆', dat₂⟩

end SymPlGH.Paper.Section14Record
