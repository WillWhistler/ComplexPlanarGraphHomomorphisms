module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRelist
public import SymPlGH.Decision.Even.Open.StateWBMerge

/-!
# The unshaded bigon on records: the state before the merge (Theorem 14.10)

The merge of a cleared white bigon after the host visit (`OState.wbMergeNext`) is the merge (`OState.mgNext`) of the
state listed for it (`OState.mgPre`): the records of the two vertices first, the black faces and the disk first. That
state has the invariant and the data of the merge (`mgPre_spec`), its records are those of the state up to order, and
its inner white faces those of the state, listed from other darts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **The state listed for the merge** has the invariant and the data of the merge; its records are those of the
state up to order, its black faces those of the state (listed from other darts) up to order, and its inner white faces
those of the state listed from other darts, up to order; its decorations are those of the state. -/
theorem WBAt.mgPre_spec {st₀ s : OState D} {d : D} (h₀ : WBAt st₀ d)
    (hb : s.base = st₀.base) (hs : OpenInv Kt letters decs PM s) {dsx dsy : List D} {psx psQ : StripStack}
    {ys : List ℕ} {Tr Ty : CForest} {Fx F₂ : List D} {D₆ : List ℕ → ℂ}
    (hx : (⟨d, st₀.S.left⁻¹ d :: st₀.S.left⁻¹ (st₀.S.left⁻¹ d) :: dsx, .strip (stackWord psQ) (stackFirst psQ) ys
      (.copy (.cons (stackOn psx (.leaf (s.cname (st₀.S.left⁻¹ (st₀.S.left⁻¹ d))))) Tr))⟩ : VRec D) ∈ s.verts)
    (hy : (⟨facePerm st₀.S d, st₀.S.right d :: st₀.S.left⁻¹ (st₀.S.right d) :: dsy,
      .copy (.cons (.leaf (s.cname (st₀.S.left⁻¹ (st₀.S.right d)))) Ty)⟩ : VRec D) ∈ s.verts)
    (hF₁ : (st₀.S.right d :: Fx) ∈ s.blacks) (hF₂ : F₂ ∈ s.blacks) (heF₂ : st₀.S.right (facePerm st₀.S d) ∈ F₂)
    (fr₁ : s.fringes (st₀.S.right d) = []) (fr₂ : s.fringes (st₀.S.left⁻¹ d) = [])
    (hw : (⟨[facePerm st₀.S d, d], D₆⟩ : WRec D) ∈ s.whites) (hsegB : s.seg (st₀.S.right d) = []) :
    StateInv Kt letters decs PM (OState.mgPre st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆) ∧
      MergeData (OState.mgPre st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆)
        (OState.mgPlanOf st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆) ∧
      (OState.mgPre st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆).verts.Perm s.verts ∧
      (∃ kb : List D → ℕ, (OState.mgPre st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆).blacks.Perm
        (s.blacks.map fun L => L.rotate (kb L))) ∧
      (OState.mgPre st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆).whites.Perm
        (s.whites.map fun w => w.rotate s.deco (turnTo d w.ds)) ∧
      (OState.mgPre st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆).deco = s.deco ∧
      (OState.mgPre st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆).base = st₀.base := by
  set s' := s.rebase st₀.base with hs'
  have e' : s' = s := OState.rebase_eq hb
  have hs₁ : OpenInv Kt letters decs PM s' := by rw [e']; exact hs
  have inv' := hs₁.inv
  have hb' : s'.base = st₀.base := rfl
  have hwd : ∃ w ∈ s'.whites, d ∈ w.ds := ⟨_, hw, by simp⟩
  have h' : WBAt s' d := h₀.of_base hb' inv' hwd
  set e := facePerm st₀.S d with hedef
  set xr : VRec D := ⟨d, st₀.S.left⁻¹ d :: st₀.S.left⁻¹ (st₀.S.left⁻¹ d) :: dsx, .strip (stackWord psQ)
    (stackFirst psQ) ys (.copy (.cons (stackOn psx (.leaf (s.cname (st₀.S.left⁻¹ (st₀.S.left⁻¹ d))))) Tr))⟩ with hxr
  set yr : VRec D := ⟨e, st₀.S.right d :: st₀.S.left⁻¹ (st₀.S.right d) :: dsy,
    .copy (.cons (.leaf (s.cname (st₀.S.left⁻¹ (st₀.S.right d)))) Ty)⟩ with hyr
  have hxy : xr ≠ yr := fun h => h₀.phi_ne (congrArg VRec.root h).symm
  have hAB₁ := listSplit_spec hx
  set A₁ := (listSplit s.verts xr).1 with hA₁
  set B₁ := (listSplit s.verts xr).2 with hB₁
  have hy₁ : yr ∈ A₁ ++ B₁ := by
    have hy' : yr ∈ s.verts := hy
    rw [hAB₁] at hy'
    exact mem_of_mem_split hy' hxy.symm
  have hAB₂ := listSplit_spec hy₁
  set A₂ := (listSplit (A₁ ++ B₁) yr).1 with hA₂
  set B₂ := (listSplit (A₁ ++ B₁) yr).2 with hB₂
  have hvp : (xr :: yr :: (A₂ ++ B₂)).Perm s'.verts := by
    show (xr :: yr :: (A₂ ++ B₂)).Perm s.verts
    rw [hAB₁]
    have p₁ : (A₁ ++ xr :: B₁).Perm (xr :: (A₁ ++ B₁)) := List.perm_middle
    have p₂ : (A₁ ++ B₁).Perm (yr :: (A₂ ++ B₂)) := by
      rw [hAB₂]
      exact List.perm_middle
    exact (p₁.trans (p₂.cons xr)).symm
  have hF₂c := inv'.records.blackCycle F₂ hF₂
  have hF₁c := inv'.records.blackCycle _ hF₁
  have hnot : st₀.S.right e ∉ st₀.S.right d :: Fx := fun hm =>
    h₀.faces_ne (hF₁c.1.sameCycle_of_mem List.mem_cons_self hm)
  set Fy := (F₂.rotate (turnTo (st₀.S.right e) F₂)).tail with hFydef
  have hFy : F₂.rotate (turnTo (st₀.S.right e) F₂) = st₀.S.right e :: Fy := by
    obtain ⟨Fy', hFy'⟩ := rotate_turnTo heF₂
    rw [hFydef, hFy']
    rfl
  set rot : List D → ℕ := turnTo (st₀.S.right e) with hrot
  have hrot₁ : (st₀.S.right d :: Fx).rotate (rot (st₀.S.right d :: Fx)) = st₀.S.right d :: Fx := by
    rw [hrot]
    unfold turnTo
    rw [ite_eq_right hnot, List.rotate_zero]
  have hm₁ : (st₀.S.right d :: Fx) ∈ s'.blacks.map fun L => L.rotate (rot L) := by
    have := List.mem_map_of_mem (f := fun L => L.rotate (rot L)) hF₁
    rw [hrot₁] at this
    exact this
  have hm₂ : (st₀.S.right e :: Fy) ∈ s'.blacks.map fun L => L.rotate (rot L) := by
    have := List.mem_map_of_mem (f := fun L => L.rotate (rot L)) hF₂
    rw [show rot F₂ = turnTo (st₀.S.right e) F₂ from rfl, hFy] at this
    exact this
  have hne₁₂ : (st₀.S.right e :: Fy) ≠ (st₀.S.right d :: Fx) := fun h => hnot (by rw [← h]; exact List.mem_cons_self)
  have hm₂' : (st₀.S.right e :: Fy) ∈ (s'.blacks.map fun L => L.rotate (rot L)).erase (st₀.S.right d :: Fx) :=
    (List.mem_erase_of_ne hne₁₂).mpr hm₂
  set restB := ((s'.blacks.map fun L => L.rotate (rot L)).erase (st₀.S.right d :: Fx)).erase (st₀.S.right e :: Fy)
    with hrestB
  have hbp : ((st₀.S.right d :: Fx) :: (st₀.S.right e :: Fy) :: restB).Perm (s'.blacks.map fun L => L.rotate (rot L)) :=
    ((List.perm_cons_erase hm₂').cons _).symm.trans (List.perm_cons_erase hm₁).symm
  set kw : WRec D → ℕ := fun w => turnTo d w.ds with hkw
  set diskr := (⟨[e, d], D₆⟩ : WRec D).rotate s'.deco (kw ⟨[e, d], D₆⟩) with hdiskr
  have hdm : diskr ∈ s'.whites.map fun w => w.rotate s'.deco (kw w) := List.mem_map_of_mem hw
  have hAB₃ := listSplit_spec hdm
  set A₃ := (listSplit (s'.whites.map fun w => w.rotate s'.deco (kw w)) diskr).1 with hA₃
  set B₃ := (listSplit (s'.whites.map fun w => w.rotate s'.deco (kw w)) diskr).2 with hB₃
  set restW := A₃ ++ B₃ with hrestW
  have hwp : (diskr :: restW).Perm (s'.whites.map fun w => w.rotate s'.deco (kw w)) := by
    rw [hAB₃]
    exact List.perm_middle.symm
  have hk1 : kw ⟨[e, d], D₆⟩ = 1 := by
    show turnTo d [e, d] = 1
    unfold turnTo
    rw [ite_eq_left (by simp), List.idxOf_cons_ne _ h₀.phi_ne, List.idxOf_cons_self]
  have hdisk_ds : diskr.ds = [d, e] := by
    rw [hdiskr, hk1]
    rfl
  set s₄ := s'.withRecords (xr :: yr :: (A₂ ++ B₂))
    ((st₀.S.right d :: Fx) :: (st₀.S.right e :: Fy) :: restB) (diskr :: restW) with hs₄
  have inv₄ : StateInv Kt letters decs PM s₄ := inv'.withRecords hvp rot hbp kw hwp
  set pl : MergePlan D := ⟨d, dsx, dsy, stackWord psQ, stackFirst psQ, ys, psx, Tr, Ty,
    A₂ ++ B₂, Fx, Fy, restB, diskr.R, restW⟩ with hpl
  have dat : MergeData s₄ pl := {
    verts := rfl
    blacks := rfl
    whites := by
      show diskr :: restW = _
      rw [show diskr = ⟨diskr.ds, diskr.R⟩ from rfl, hdisk_ds]
      rfl
    fringe₁ := fr₁
    fringe₂ := by
      show s.fringes (st₀.S.right e) = []
      rw [h₀.right_phi]
      exact fr₂
    shoreX := h₀.shoreL }
  have hpre : OState.mgPre st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆ = s₄ := rfl
  have hplan : OState.mgPlanOf st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆ = pl := rfl
  rw [hpre, hplan]
  refine ⟨inv₄, dat, ?_, ⟨rot, ?_⟩, ?_, ?_, rfl⟩
  · exact hvp.trans (by rw [e'])
  · show ((st₀.S.right d :: Fx) :: (st₀.S.right e :: Fy) :: restB).Perm _
    have := hbp
    rw [e'] at this
    exact this
  · show (diskr :: restW).Perm _
    have := hwp
    rw [e'] at this
    exact this
  · show s'.deco = s.deco
    rw [e']

end SymPlGH.Decision.Even.Open
