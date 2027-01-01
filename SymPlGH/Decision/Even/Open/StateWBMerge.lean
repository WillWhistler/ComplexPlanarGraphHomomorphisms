module

public import SymPlGH.Decision.Even.Open.StateWBVisit
public import SymPlGH.Decision.Even.Open.StateMergeNext
public import SymPlGH.Decision.Even.Open.StateMergeStep
public import SymPlGH.Decision.Even.Open.DiskBend

/-!
# The merge of a white bigon after the host visit

The last step of the unshaded bigon (proof of Theorem 14.10), on the open state. After the host visit of the deleted `Q`, the records of the
two vertices, the two black faces and the disk are listed as the merge requires (`WBAt.mergeTerm`): the vertex of `d`
and that of `φ d` first, `F₁` from `right d` and `F₂` from `right (φ d)` first, and the disk listed `[d, φ d]` first,
its map kept since the corner of the disk at the vertex of `φ d` is empty. The merge then lowers the number of black
faces by one and divides the value by `q`, when the map of the disk is natural for the passage of `L`. That holds for
the disk of a term `J(ω_B ⊗ ω_A)` of the normal form (`WBAt.term_natural`): its map is `J(ω_B ⊗ I_A)` with the word of
the stack of the deleted `Q` bent onto its input (`NFTerm.disk_natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### The map of the disk is natural -/

/-- A list of length at most one is its own reverse. -/
theorem reverse_eq_self_of_length_le_one {α : Type} : ∀ {l : List α}, l.length ≤ 1 → l.reverse = l
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, h => by simp at h

/-- **The map of the disk of a term is natural**: a map of the disk that, on the valid assignments, reads
`J(ω_B ⊗ I_A)` on the first sides of the stack of the deleted `P` followed by those of the stack of the deleted `Q`
reversed, is natural for the passage of `L` from the word `A W_y` of the stack of the deleted `Q` to the dual of the
word of the stack of the deleted `P`. -/
theorem term_natural {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks ℂ} (M : MagicBlocks dim letters n h)
    (τ : NFTerm) (vac : Letter → ℕ → ℂ) (U Wy : Word)
    (natJ : IsNaturalMap dim n h τ.word (U ++ WordNode.dualWord Wy) τ.J)
    (natB : IsNaturalState dim n h τ.B.toList (vacProd vac τ.B.toList))
    (old : MagicBlocks.OnWord letters (WordNode.dualWord Wy))
    (mate : ∀ x ∈ WordNode.dualWord Wy ++ Wy, ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a)
    (O : List ℕ → List ℕ → ℂ)
    (hO : ∀ γ α, Valid dim U γ → Valid dim (τ.A.toList ++ Wy) α →
      O γ α = diskTerm dim vac τ (U.length + Wy.length) (γ ++ α.reverse)) :
    IsNaturalMap dim n h (τ.A.toList ++ Wy) U O := by
  refine isNaturalMap_congr (NFTerm.disk_natural M τ vac U Wy natJ natB old mate) fun γ α hγ hα => ?_
  rw [hO γ α hγ hα]
  have hlγ : γ.length = U.length := hγ.length
  have hlα : α.length = τ.A.toList.length + Wy.length := by rw [hα.length, List.length_append]
  have hA : τ.A.toList.length ≤ 1 := by cases τ.A <;> simp
  obtain ⟨α₁, α₂, rfl, l₁, l₂⟩ : ∃ α₁ α₂ : List ℕ, α = α₁ ++ α₂ ∧ α₁.length = τ.A.toList.length ∧
      α₂.length = Wy.length :=
    ⟨α.take τ.A.toList.length, α.drop τ.A.toList.length, (List.take_append_drop _ α).symm,
      by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩
  unfold diskTerm
  have e₀ : γ ++ (α₁ ++ α₂).reverse = (γ ++ α₂.reverse) ++ α₁.reverse := by
    rw [List.reverse_append, List.append_assoc]
  have hl : (γ ++ α₂.reverse).length = U.length + Wy.length := by
    rw [List.length_append, List.length_reverse, hlγ, l₂]
  rw [e₀, ← hl, List.take_left, List.drop_left, List.drop_left' l₁, List.take_left' l₁,
    reverse_eq_self_of_length_le_one (l := α₁) (by omega)]

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The merge after the host visit -/

section MergeDefs

namespace OState

/-- The record of `d` before the merge of a cleared white bigon, after the host visit. -/
def mgRecX (st₀ s : OState D) (d : D) (dsx dsy : List D) (psx psQ : StripStack) (ys : List ℕ) (Tr Ty : CForest)
    (Fx F₂ : List D) (D₆ : List ℕ → ℂ) : VRec D :=
  ⟨d, st₀.S.left⁻¹ d :: st₀.S.left⁻¹ (st₀.S.left⁻¹ d) :: dsx, .strip (stackWord psQ) (stackFirst psQ) ys
    (.copy (.cons (stackOn psx (.leaf (s.cname (st₀.S.left⁻¹ (st₀.S.left⁻¹ d))))) Tr))⟩

/-- The record of `φ d` before the merge of a cleared white bigon, after the host visit. -/
def mgRecY (st₀ s : OState D) (d : D) (dsx dsy : List D) (psx psQ : StripStack) (ys : List ℕ) (Tr Ty : CForest)
    (Fx F₂ : List D) (D₆ : List ℕ → ℂ) : VRec D :=
  ⟨facePerm st₀.S d, st₀.S.right d :: st₀.S.left⁻¹ (st₀.S.right d) :: dsy,
    .copy (.cons (.leaf (s.cname (st₀.S.left⁻¹ (st₀.S.right d)))) Ty)⟩

/-- The other records before the merge. -/
def mgRestV (st₀ s : OState D) (d : D) (dsx dsy : List D) (psx psQ : StripStack) (ys : List ℕ) (Tr Ty : CForest)
    (Fx F₂ : List D) (D₆ : List ℕ → ℂ) : List (VRec D) :=
  (listSplit ((listSplit s.verts (mgRecX st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆)).1 ++ (listSplit s.verts (mgRecX st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆)).2)
      (mgRecY st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆)).1 ++
    (listSplit ((listSplit s.verts (mgRecX st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆)).1 ++ (listSplit s.verts (mgRecX st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆)).2)
      (mgRecY st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆)).2

/-- The black face `F₂` listed from `right (φ d)`, without its first dart. -/
def mgFy (st₀ s : OState D) (d : D) (dsx dsy : List D) (psx psQ : StripStack) (ys : List ℕ) (Tr Ty : CForest)
    (Fx F₂ : List D) (D₆ : List ℕ → ℂ) : List D :=
  (F₂.rotate (turnTo (st₀.S.right (facePerm st₀.S d)) F₂)).tail

/-- The other black faces before the merge, listed from `right (φ d)` when they hold it. -/
def mgRestB (st₀ s : OState D) (d : D) (dsx dsy : List D) (psx psQ : StripStack) (ys : List ℕ) (Tr Ty : CForest)
    (Fx F₂ : List D) (D₆ : List ℕ → ℂ) : List (List D) :=
  (((s.rebase st₀.base).blacks.map fun L => L.rotate (turnTo (st₀.S.right (facePerm st₀.S d)) L)).erase
    (st₀.S.right d :: Fx)).erase (st₀.S.right (facePerm st₀.S d) :: mgFy st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆)

/-- The disk `[φ d, d]` listed from `d`. -/
def mgDisk (st₀ s : OState D) (d : D) (dsx dsy : List D) (psx psQ : StripStack) (ys : List ℕ) (Tr Ty : CForest)
    (Fx F₂ : List D) (D₆ : List ℕ → ℂ) : WRec D :=
  (⟨[facePerm st₀.S d, d], D₆⟩ : WRec D).rotate (s.rebase st₀.base).deco
    (turnTo d [facePerm st₀.S d, d])

/-- The other white faces before the merge, listed from `d` when they hold it. -/
def mgRestW (st₀ s : OState D) (d : D) (dsx dsy : List D) (psx psQ : StripStack) (ys : List ℕ) (Tr Ty : CForest)
    (Fx F₂ : List D) (D₆ : List ℕ → ℂ) : List (WRec D) :=
  (listSplit ((s.rebase st₀.base).whites.map fun w => w.rotate (s.rebase st₀.base).deco (turnTo d w.ds))
      (mgDisk st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆)).1 ++
    (listSplit ((s.rebase st₀.base).whites.map fun w => w.rotate (s.rebase st₀.base).deco (turnTo d w.ds))
      (mgDisk st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆)).2

/-- **The normal form for the merge**: the records of `d` and `φ d` first, `F₁` and `F₂` first, the disk first. -/
def mgPre (st₀ s : OState D) (d : D) (dsx dsy : List D) (psx psQ : StripStack) (ys : List ℕ) (Tr Ty : CForest)
    (Fx F₂ : List D) (D₆ : List ℕ → ℂ) : OState D :=
  (s.rebase st₀.base).withRecords (mgRecX st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆ :: mgRecY st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆ :: mgRestV st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆)
    ((st₀.S.right d :: Fx) :: (st₀.S.right (facePerm st₀.S d) :: mgFy st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆) :: mgRestB st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆)
    (mgDisk st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆ :: mgRestW st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆)

/-- **The plan of the merge.** -/
def mgPlanOf (st₀ s : OState D) (d : D) (dsx dsy : List D) (psx psQ : StripStack) (ys : List ℕ) (Tr Ty : CForest)
    (Fx F₂ : List D) (D₆ : List ℕ → ℂ) : MergePlan D :=
  ⟨d, dsx, dsy, stackWord psQ, stackFirst psQ, ys, psx, Tr, Ty, mgRestV st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆, Fx, mgFy st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆, mgRestB st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆,
    (mgDisk st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆).R, mgRestW st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆⟩

/-- **The state after the merge of a cleared white bigon** (Theorem 14.10), on the darts of the cut of the bigon of
`st₀` (`OState.mgNext` from the normal form `mgPre`); `hout` says the bigon is not the outer face of `s`. -/
def wbMergeNext (Kt : OpenKit) (st₀ s : OState D) (d : D) (dsx dsy : List D) (psx psQ : StripStack) (ys : List ℕ) (Tr Ty : CForest)
    (Fx F₂ : List D) (D₆ : List ℕ → ℂ) (h₀ : WBAt st₀ d) (hout : ¬ s.OuterP d) :
    OState (h₀.move.cut st₀.C).Dart :=
  (mgPre st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆).mgNext (pl := mgPlanOf st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆) Kt ⟨h₀.move.1, hout, h₀.move.2.2⟩

end OState

end MergeDefs

section Merge

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **The merge of a white bigon after the host visit**: when the vertex of `d` carries
the root strip of the visit above a COPY vertex whose first child is the stack of the deleted `P`, the deleted `Q` is
bare, the two edges of the disk carry no fringes, the corner of the disk at the vertex of `φ d` is empty, and the map
of the disk is natural, the state after the merge (on the darts of the cut of the bigon of `st₀`) has the invariant,
one black face fewer, and `q` times the value. -/
theorem WBAt.wbMergeNext_spec (laws : KitLaws Kt letters decs) {st₀ s : OState D} {d : D} (h₀ : WBAt st₀ d)
    (hb : s.base = st₀.base) (hs : OpenInv Kt letters decs PM s) {dsx dsy : List D} {psx psQ : StripStack}
    {ys : List ℕ} {Tr Ty : CForest} {Fx F₂ : List D} {D₆ : List ℕ → ℂ}
    (hx : (⟨d, st₀.S.left⁻¹ d :: st₀.S.left⁻¹ (st₀.S.left⁻¹ d) :: dsx, .strip (stackWord psQ) (stackFirst psQ) ys
      (.copy (.cons (stackOn psx (.leaf (s.cname (st₀.S.left⁻¹ (st₀.S.left⁻¹ d))))) Tr))⟩ : VRec D) ∈ s.verts)
    (hy : (⟨facePerm st₀.S d, st₀.S.right d :: st₀.S.left⁻¹ (st₀.S.right d) :: dsy,
      .copy (.cons (.leaf (s.cname (st₀.S.left⁻¹ (st₀.S.right d)))) Ty)⟩ : VRec D) ∈ s.verts)
    (hF₁ : (st₀.S.right d :: Fx) ∈ s.blacks) (hF₂ : F₂ ∈ s.blacks) (heF₂ : st₀.S.right (facePerm st₀.S d) ∈ F₂)
    (fr₁ : s.fringes (st₀.S.right d) = []) (fr₂ : s.fringes (st₀.S.left⁻¹ d) = [])
    (hw : (⟨[facePerm st₀.S d, d], D₆⟩ : WRec D) ∈ s.whites) (hsegB : s.seg (st₀.S.right d) = [])
    (nat : IsNaturalMap Kt.dim Kt.q (Kt.pass false) (stackWord psQ) (WordNode.dualWord (stackWord psx))
      fun γ α => D₆ (α.reverse ++ γ)) (hout : ¬ s.OuterP d) :
    OpenInv Kt letters decs PM (OState.wbMergeNext Kt st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆ h₀ hout) ∧
      (OState.wbMergeNext Kt st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆ h₀ hout).blacks.length + 1 = s.blacks.length ∧
      ∀ m₁ m₂, s.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) *
        (OState.wbMergeNext Kt st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆ h₀ hout).value Kt m₁ m₂ := by
  -- the state on the map of `st₀`
  set s' := s.rebase st₀.base with hs'
  have e' : s' = s := OState.rebase_eq hb
  have hs₁ : OpenInv Kt letters decs PM s' := by rw [e']; exact hs
  have inv' := hs₁.inv
  have hval' : ∀ m₁ m₂, s.value Kt m₁ m₂ = s'.value Kt m₁ m₂ := fun m₁ m₂ => by rw [e']
  have hb' : s'.base = st₀.base := rfl
  have hwd : ∃ w ∈ s'.whites, d ∈ w.ds := ⟨_, hw, by simp⟩
  have h' : WBAt s' d := h₀.of_base hb' inv' hwd
  set e := facePerm st₀.S d with hedef
  -- the records of the merge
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
  -- the black faces, `F₂` listed from `right (φ d)`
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
  -- the disk, listed `[d, φ d]`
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
  have hdisk_R : ∀ l, diskr.R l = D₆ l := by
    intro l
    rw [hdiskr]
    show D₆ (l.drop (itemLegs (s'.deco.tailBlock ([e, d].take (kw ⟨[e, d], D₆⟩))
        ([e, d].drop (kw ⟨[e, d], D₆⟩)))).length ++
      l.take (itemLegs (s'.deco.tailBlock ([e, d].take (kw ⟨[e, d], D₆⟩)) ([e, d].drop (kw ⟨[e, d], D₆⟩)))).length) = _
    rw [hk1]
    have et : s'.deco.tailBlock ([e, d].take 1) ([e, d].drop 1) = [] := by
      show (s'.deco.fringeLegs (s'.deco.right e)).map Sum.inl ++ s'.deco.seg (s'.deco.right d) = []
      have e₁ : s'.deco.right e = st₀.S.left⁻¹ d := h₀.right_phi
      have e₂ : s'.deco.right d = st₀.S.right d := rfl
      rw [e₁, e₂]
      show ((s.fringes (st₀.S.left⁻¹ d)).flatMap fun f => f.2.legs).map Sum.inl ++ s.seg (st₀.S.right d) = []
      rw [fr₂, hsegB]
      rfl
    rw [et]
    show D₆ (l.drop 0 ++ l.take 0) = D₆ l
    simp
  -- the normal form for the merge
  set s₄ := s'.withRecords (xr :: yr :: (A₂ ++ B₂))
    ((st₀.S.right d :: Fx) :: (st₀.S.right e :: Fy) :: restB) (diskr :: restW) with hs₄
  have inv₄ : StateInv Kt letters decs PM s₄ := inv'.withRecords hvp rot hbp kw hwp
  have hst₄ : OpenInv Kt letters decs PM s₄ :=
    ⟨inv₄, hs₁.marks.withRecords _ _ _, hs₁.roots.withRecords _ _ _, hs₁.supply⟩
  have hval₄ : ∀ m₁ m₂, s₄.value Kt m₁ m₂ = s'.value Kt m₁ m₂ := fun m₁ m₂ =>
    OState.value_withRecords _ Kt hvp rot hbp kw hwp m₁ m₂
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
  have h₄ : WBAt s₄ d := h₀.of_base rfl inv₄ ⟨diskr, List.mem_cons_self, by rw [hdisk_ds]; simp⟩
  have nat₄ : IsNaturalMap Kt.dim Kt.q (Kt.pass false) pl.W (WordNode.dualWord (stackWord pl.ps)) pl.O :=
    isNaturalMap_congr nat fun γ α _ _ => by
      show D₆ (α.reverse ++ γ) = diskr.R (α.reverse ++ γ)
      rw [hdisk_R]
  have move₄ : BigonAt s₄.S s₄.OuterP pl.d := h₄.move
  refine ⟨⟨inv₄.mgNext dat move₄, OState.MarksOnce.mgNext inv₄ dat move₄ hst₄.marks,
    OState.RootsFirst.mgNext move₄ hst₄.roots, hs₁.supply⟩, ?_, fun m₁ m₂ => ?_⟩
  · show (((Fx ++ Fy) :: restB).map (pullList (move₄.cut s₄.C).flag)).length + 1 = s.blacks.length
    have hl := hbp.length_eq
    rw [List.length_map] at hl
    simp only [List.length_map, List.length_cons] at hl ⊢
    have : s'.blacks.length = s.blacks.length := by rw [e']
    omega
  · rw [hval' m₁ m₂, ← hval₄ m₁ m₂]
    exact OState.value_mgNext inv₄ dat move₄ laws.hadamard (laws.magic false) laws.mate nat₄ m₁ m₂

/-- **The merge of a white bigon after the host visit**: when the vertex of `d` carries
the root strip of the visit above a COPY vertex whose first child is the stack of the deleted `P`, the deleted `Q` is
bare, the two edges of the disk carry no fringes, the corner of the disk at the vertex of `φ d` is empty, and the map
of the disk is natural, the state after the merge (on the darts of the cut of the bigon of `st₀`) has the invariant,
one black face fewer, and `q` times the value. -/
theorem WBAt.mergeTerm (laws : KitLaws Kt letters decs) {st₀ s : OState D} {d : D} (h₀ : WBAt st₀ d)
    (hb : s.base = st₀.base) (hs : OpenInv Kt letters decs PM s) {dsx dsy : List D} {psx psQ : StripStack}
    {ys : List ℕ} {Tr Ty : CForest} {Fx F₂ : List D} {D₆ : List ℕ → ℂ}
    (hx : (⟨d, st₀.S.left⁻¹ d :: st₀.S.left⁻¹ (st₀.S.left⁻¹ d) :: dsx, .strip (stackWord psQ) (stackFirst psQ) ys
      (.copy (.cons (stackOn psx (.leaf (s.cname (st₀.S.left⁻¹ (st₀.S.left⁻¹ d))))) Tr))⟩ : VRec D) ∈ s.verts)
    (hy : (⟨facePerm st₀.S d, st₀.S.right d :: st₀.S.left⁻¹ (st₀.S.right d) :: dsy,
      .copy (.cons (.leaf (s.cname (st₀.S.left⁻¹ (st₀.S.right d)))) Ty)⟩ : VRec D) ∈ s.verts)
    (hF₁ : (st₀.S.right d :: Fx) ∈ s.blacks) (hF₂ : F₂ ∈ s.blacks) (heF₂ : st₀.S.right (facePerm st₀.S d) ∈ F₂)
    (fr₁ : s.fringes (st₀.S.right d) = []) (fr₂ : s.fringes (st₀.S.left⁻¹ d) = [])
    (hw : (⟨[facePerm st₀.S d, d], D₆⟩ : WRec D) ∈ s.whites) (hsegB : s.seg (st₀.S.right d) = [])
    (nat : IsNaturalMap Kt.dim Kt.q (Kt.pass false) (stackWord psQ) (WordNode.dualWord (stackWord psx))
      fun γ α => D₆ (α.reverse ++ γ)) :
    ∃ sf : OState (h₀.move.cut st₀.C).Dart, OpenInv Kt letters decs PM sf ∧ sf.blacks.length + 1 = s.blacks.length ∧
      ∀ m₁ m₂, s.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) * sf.value Kt m₁ m₂ :=
  ⟨_, h₀.wbMergeNext_spec laws hb hs hx hy hF₁ hF₂ heF₂ fr₁ fr₂ hw hsegB nat
    (hs.inv.not_outer_of_white hw (by simp))⟩

end Merge

end SymPlGH.Decision.Even.Open
