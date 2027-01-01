module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacClean
public import SymPlGH.Paper.Section14RecordMoveM2DenotesGhosts
public import SymPlGH.Paper.Section14OpenUnmarkedLiftInv

/-!
# Safe roots through the clearing of a white bigon (proof of Theorem 14.10)

A root tree is safe when, with its marks made trivial, it is a COPY vertex or has no ghost strip (`CTree.RootSafe`).
The lift of a clean state with the unmarked invariant has only safe roots (`liftAt_rootSafe`); the clearing of a white
bigon keeps every other record and makes the two root trees at the bigon COPY vertices, so the cleared state has only
safe roots (`WBAt.wbClear_rootSafe`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Every record is rooted at `a` or `b`, or has a safe root tree once its marks are made trivial. -/
def BigonSafe (a b : D) (X : OState D) : Prop :=
  ∀ w ∈ X.verts, w.root = a ∨ w.root = b ∨ (CTree.stripMarks w.tree).RootSafe

/-- Replacing one record, split out of the records, by a record rooted at `a` or `b` keeps the safe roots. -/
theorem bigonSafe_split {a b : D} {X Y : OState D} {u new : VRec D} (hQ : BigonSafe a b X) (hu : u ∈ X.verts)
    (hv : Y.verts = (listSplit X.verts u).1 ++ new :: (listSplit X.verts u).2) (hr : new.root = a ∨ new.root = b) :
    BigonSafe a b Y := by
  intro w hw
  have hsp := listSplit_spec hu
  rw [hv] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hQ w (by rw [hsp]; exact List.mem_append_left _ hw)
  · rcases List.mem_cons.mp hw with rfl | hw
    · rcases hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr (Or.inl hr)
    · exact hQ w (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw))

theorem bigonSafe_bigonRootNext {a b r : D} {X : OState D} {ds : List D} {T : CTree}
    {blk : StripStack → List ℕ → List (List ℕ × List ℕ)} (hQ : BigonSafe a b X) (hu : (⟨r, ds, T⟩ : VRec D) ∈ X.verts)
    (hr : r = a ∨ r = b) : BigonSafe a b (X.bigonRootNext r ds T blk) :=
  bigonSafe_split hQ hu rfl hr

theorem bigonSafe_graftOutNext {a b r : D} {X : OState D} {ds : List D} {gs rest : List CTree} (hQ : BigonSafe a b X)
    (hu : (⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩ : VRec D) ∈ X.verts) (hr : r = a ∨ r = b) :
    BigonSafe a b (X.graftOutNext r ds gs rest) :=
  bigonSafe_split hQ hu rfl hr

theorem bigonSafe_passAtNext (Kt : OpenKit) {a b r₀ k : D} {X : OState D} {ds : List D} {T : CTree} {yf ys : List ℕ}
    (hQ : BigonSafe a b X) (hu : (⟨r₀, ds, T⟩ : VRec D) ∈ X.verts) (hr : r₀ = a ∨ r₀ = b) :
    BigonSafe a b (X.passAtNext Kt r₀ ds T k yf ys) :=
  bigonSafe_split (Y := X.passAtNext Kt r₀ ds T k yf ys) hQ hu rfl hr

/-- The root of a record is not among its other darts. -/
theorem root_not_mem_ds {S : PermutationSystem D} {C : S.CheckerboardColouring} {verts : List (VRec D)}
    {blacks whites outers : List (List D)} (h : RecInv S C (verts.map fun v => (v.root, v.ds)) blacks whites outers)
    {v : VRec D} (hv : v ∈ verts) : v.root ∉ v.ds := by
  have hnd := h.vertNodup
  rw [List.flatMap_map, List.nodup_flatMap] at hnd
  exact (List.nodup_cons.mp (hnd.1 v hv)).1

/-- Two records with the same root are the same. -/
theorem eq_of_root_eq {S : PermutationSystem D} {C : S.CheckerboardColouring} {verts : List (VRec D)}
    {blacks whites outers : List (List D)} (h : RecInv S C (verts.map fun v => (v.root, v.ds)) blacks whites outers)
    {v w : VRec D} (hv : v ∈ verts) (hw : w ∈ verts) (e : v.root = w.root) : v = w := by
  by_contra hne
  have hnd := h.vertNodup
  rw [List.flatMap_map, List.nodup_flatMap] at hnd
  have hs : Std.Symm (Function.onFun List.Disjoint fun v : VRec D => v.root :: v.ds) :=
    ⟨fun _ _ hxy => List.Disjoint.symm hxy⟩
  have hd := hnd.2.forall hv hw hne
  exact hd (List.mem_cons_self (a := v.root) (l := v.ds)) (by rw [e]; exact List.mem_cons_self)

/-- **Re-rooting for a white bigon keeps the safe roots** of the records away from the bigon. -/
theorem bigonSafe_wbRooted {X : OState D} {d : D}
    (hroot : ∀ v ∈ X.verts, v.root ∉ v.ds) (hQ : ∀ v ∈ X.verts, (CTree.stripMarks v.tree).RootSafe) :
    BigonSafe d (facePerm X.S d) (X.wbRooted d) := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (show w ∈ X.verts.map fun v => v.reroot X.cname (wbRoots X.S d v) from hw)
  unfold wbRoots
  split_ifs with h₁ h₂
  · exact Or.inl (VRec.reroot_root X.cname h₁)
  · exact Or.inr (Or.inl (VRec.reroot_root X.cname h₂))
  · right; right
    have e : v.reroot X.cname v.root = v := by
      unfold VRec.reroot
      rw [if_neg (hroot v hv)]
    rw [e]
    exact hQ v hv

/-- **The lift of a clean state with the unmarked invariant has only safe roots.** -/
theorem liftAt_rootSafe {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {st : OState D} (hu : UInv Kt letters decs PM st) (hc : st.Clean) {ds : List D} {c : D} (spot : LiftSpot st ds c) :
    ∀ v ∈ (st.liftAt c).verts, (CTree.stripMarks v.tree).RootSafe := by
  intro v hv
  obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv
  have n₁ : markOne ∉ u.tree.leaves := fun h => uinv_leaf_ne_mark hu hu' h (Or.inl rfl) rfl
  have n₂ : markTwo ∉ u.tree.leaves := fun h => uinv_leaf_ne_mark hu hu' h (Or.inr rfl) rfl
  left
  split_ifs
  · have hb : st.black (st.S.left c) = true := by
      have h₁ : st.black (st.S.left c) = !st.black c := by
        unfold OState.black; exact st.C.colour_at_next_vertex (st.S.left c)
      rw [h₁, spot.white]; rfl
    have hk := hu.cname_mark (st.S.left c) hb
    exact noGhostStrip_liftStrip st u c n₁ n₂ hk.1 hk.2 (hc.2 u hu')
  · rw [CTree.stripMarks_of_not n₁ n₂]; exact hc.2 u hu'

section Clear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D} {d : D}

/-- **The cleared state of a white bigon has only safe roots** when the state has. -/
theorem WBAt.wbClear_rootSafe (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st) (h : WBAt st d)
    (hQ : ∀ v ∈ st.verts, (CTree.stripMarks v.tree).RootSafe) :
    ∀ v ∈ (st.wbClear Kt d).verts, (CTree.stripMarks v.tree).RootSafe := by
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
  rw [hS₅, left_left_inv] at fr₆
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
  rw [hS₆, left_left_inv] at fr₇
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
  have e₇ : st₇ = st.wbClear Kt d := by
    rw [est₇, e₆]
    show _ = (st.wbStage₆ Kt d).passAtNext Kt d (st.wbDsX d) (.copy (CForest.ofList
      (stackOn (st.wbPartsX d).2.1.chainStack (.leaf (st.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) ::
        (st.wbPartsX d).2.2))) (st.S.left⁻¹ (st.S.left⁻¹ d))
      ((st.wbStage₆ Kt d).passNames Kt (st.S.left⁻¹ (st.S.left⁻¹ d))).1
      ((st.wbStage₆ Kt d).passNames Kt (st.S.left⁻¹ (st.S.left⁻¹ d))).2
    rw [← epx]
    rfl
  -- the safe roots along the stages
  have Q₁ : BigonSafe d (facePerm st.S d) (st.wbRooted d) :=
    bigonSafe_wbRooted (fun v hv => root_not_mem_ds inv.records hv) hQ
  have Q₂ : BigonSafe d (facePerm st.S d) st₂ := by
    rw [est₂]; exact bigonSafe_bigonRootNext Q₁ hx₁ (Or.inl rfl)
  have Q₃ : BigonSafe d (facePerm st.S d) st₃ := by
    rw [est₃]; exact bigonSafe_bigonRootNext Q₂ hy₂ (Or.inr rfl)
  have Q₄ : BigonSafe d (facePerm st.S d) st₄ := by
    rw [est₄]; exact bigonSafe_graftOutNext Q₃ hx₃ (Or.inl rfl)
  have Q₅ : BigonSafe d (facePerm st.S d) st₅ := by
    rw [est₅]; exact bigonSafe_graftOutNext Q₄ hy₄ (Or.inr rfl)
  have Q₆ : BigonSafe d (facePerm st.S d) st₆ := by
    rw [est₆]; exact bigonSafe_passAtNext Kt Q₅ hy₅' (Or.inr rfl)
  have Q₇ : BigonSafe d (facePerm st.S d) st₇ := by
    rw [est₇]; exact bigonSafe_passAtNext Kt Q₆ hx₆' (Or.inl rfl)
  rw [e₇] at Q₇
  -- the two records at the bigon
  obtain ⟨hcl, -, -, -, -, -, hX, hY, -, -⟩ := h.wbClear_spec laws hst
  intro v hv
  rcases Q₇ v hv with e | e | hs
  · rw [← eq_of_root_eq hcl.inv.records hX hv e.symm]
    exact Or.inr trivial
  · rw [← eq_of_root_eq hcl.inv.records hY hv e.symm]
    exact Or.inr trivial
  · exact hs

end Clear

end SymPlGH.Decision.Even.Open
