module

public import SymPlGH.Decision.Even.Open.StateMergeRead
public import SymPlGH.Decision.Even.Open.StateVisitPlan

@[expose] public section

attribute [local simp] Function.swap

/-!
# The merge of a white bigon as a step between frames

Theorem 14.10 (the unshaded bigon, at its end), on the open state: for the data of
a merge in a state (`MergeData`), the frame of the state and the frame after the merge moved back to the original
darts
(`OState.frameD`) form a step of the merge of a white bigon (`MergeData.step`), so that the merge divides the value by
`q` (`OState.value_mgNext`).

* `MergeData.frameD_verts`, `MergeData.frameD_blacks`, `MergeData.frameD_whites`, `MergeData.frameD_pieces`: the frame
  after the merge at the original addresses: `x` rooted at the deleted `P` without the stack, `y` rooted at the deleted
  `Q` without it, `F₁` and `F₂` merged, the disk gone.
* `OState.mgPsi`, `OState.mgXm`, `OState.mgYm`, `OState.mgRh`, `OState.mgRd`: the factors of the step.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)
open scoped BigOperators

/-! ### Products and sums -/

/-- The trace of a product of three factors brought to start at the last. -/
theorem trace_rot3 {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A * B * C) = Matrix.trace (C * A * B) := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- The host word of an append is the product of the host words. -/
theorem Deco.hostWord_append {D : Type} (Kt : OpenKit) (dc : Deco D) (L₁ L₂ : List D) (κ ℓ : ℕ → ℕ) :
    dc.hostWord Kt (L₁ ++ L₂) κ ℓ = dc.hostWord Kt L₁ κ ℓ * dc.hostWord Kt L₂ κ ℓ := by
  simp only [Deco.hostWord, List.map_append, List.prod_append]

/-- The fringe matrix of the empty fringe is one. -/
theorem fringeMat_nil (Kt : OpenKit) (κ ℓ : ℕ → ℕ) : fringeMat Kt [] κ ℓ = 1 := rfl

/-- A factor that does not change on the visited assignments moves out of the sum. -/
theorem sumVars_mul_off (rng : ℕ → ℕ) (N : List ℕ) (F c : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ)
    (hc : ∀ ℓ₁, Visits rng N ℓ ℓ₁ → c ℓ₁ = c ℓ) :
    sumVars rng N (fun ℓ₁ => c ℓ₁ * F ℓ₁) ℓ = c ℓ * sumVars rng N F ℓ := by
  rw [← sumVars_mul_left]
  exact sumVars_congr_on _ _ _ _ _ fun ℓ₁ hv => by rw [hc ℓ₁ hv]

/-- The sides of a stack reading its letters are as long as the words of their strips. -/
theorem stack_lengths_of_read {ltr : ℕ → Letter} {ps : StripStack} (h : StackRead ltr ps) :
    ∀ x ∈ ps, x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length := fun x hx => by
  have h₁ := congrArg List.length (h x hx).1
  have h₂ := congrArg List.length (h x hx).2
  rw [List.length_map, length_dualWord] at h₁
  rw [List.length_map] at h₂
  exact ⟨h₁, h₂⟩

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The corner names after the merge are kept off the two deleted corners. -/
theorem OState.mgCname_off (st : OState D) (pl : MergePlan D) {e : D} (h₁ : e ≠ st.mgKz pl)
    (h₂ : e ≠ st.mgKb pl) : st.mgCname pl e = st.cname e := by
  unfold OState.mgCname
  rw [Function.update_of_ne h₁, Function.update_of_ne h₂]

/-! ### The data of the merge -/

section Facts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)

include inv dat in
/-- **The tree of `x` reads its letters**: the root strip, the stack. -/
theorem MergeData.readX : pl.a.map st.ltr = WordNode.dualWord pl.W ∧ pl.b.map st.ltr = pl.W ∧
    StackRead st.ltr pl.ps := by
  obtain ⟨hwf, hword, -⟩ := inv.tree_ok _ dat.memX
  have hnr := (CTree.nodesRead_iff _ _ hwf).mp hword.symm
  simp only [OState.mgX, CTree.NodesRead, CForest.NodesRead] at hnr
  exact ⟨hnr.1, hnr.2.1, ((nodesRead_stackOn _ _ _).mp hnr.2.2.1).1⟩

include inv dat in
/-- The root of `y` lies on the shore `R`. -/
theorem MergeData.shore_e : st.C.shore (facePerm st.S pl.d) = true :=
  (inv.shore_of_mem dat.memY List.mem_cons_self).symm.trans (dat.shoreY inv List.mem_cons_self)

include inv dat in
/-- The deleted `P` and `Q` are distinct darts. -/
theorem MergeData.kz_ne_kb : st.mgKz pl ≠ st.mgKb pl := fun e => (dat.names_ne inv).2.2.2.2.1 (by rw [e])

include inv dat in
/-- The records of `x` and `y` are distinct and are not among the other records. -/
theorem MergeData.records_ne : st.mgX pl ≠ st.mgY pl ∧ st.mgX pl ∉ pl.restV ∧ st.mgY pl ∉ pl.restV := by
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  obtain ⟨n₁, nd₁⟩ := List.nodup_cons.mp nd
  exact ⟨fun e => n₁ (by rw [e]; exact List.mem_cons_self), fun h => n₁ (List.mem_cons_of_mem _ h),
    (List.nodup_cons.mp nd₁).1⟩

/-- The legs of the stack and of the first side of the root strip of `x`. -/
abbrev MergePlan.acd (pl : MergePlan D) : List ℕ := pl.a ++ (stackFirst pl.ps ++ stackSecond pl.ps)

include inv dat in
/-- **The legs removed or moved by the merge** are distinct legs of the tree of `x`. -/
theorem MergeData.acd_ok : pl.acd.Nodup ∧ (∀ n ∈ pl.acd, n ∈ (st.mgX pl).tree.legs) ∧ ∀ n ∈ pl.acd, n ∈ st.legs := by
  have sub : pl.acd.Sublist (st.mgX pl).tree.legs := by
    rw [OState.mgX_legs]
    exact List.Sublist.append_left ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)) _
  exact ⟨sub.nodup (dat.legsX_ok inv).1, fun n hn => sub.subset hn,
    fun n hn => (dat.legsX_ok inv).2 n (sub.subset hn)⟩

include inv dat in
/-- The first side of the root strip of `x` is apart from the stack, the second side apart from both. -/
theorem MergeData.legs_apart : (∀ n ∈ pl.a, n ∉ stackFirst pl.ps ++ stackSecond pl.ps) ∧
    (∀ n ∈ pl.b, n ∉ pl.acd) ∧ ∀ n ∈ pl.Tr.legs, n ∉ pl.acd := by
  have nd := (dat.legsX_ok inv).1
  rw [OState.mgX_legs] at nd
  obtain ⟨-, nd₂, h₁⟩ := List.nodup_append.mp nd
  obtain ⟨nd₃, -, h₃⟩ := List.nodup_append.mp nd₂
  obtain ⟨-, -, h₄⟩ := List.nodup_append.mp nd₃
  refine ⟨fun n hn h => h₁ n hn n (List.mem_append_left _ (List.mem_append_left _ h)) rfl, fun n hn h => ?_,
    fun n hn h => ?_⟩
  · rcases List.mem_append.mp h with h | h
    · exact h₁ n h n (List.mem_append_right _ hn) rfl
    · exact h₃ n (List.mem_append_left _ h) n hn rfl
  · rcases List.mem_append.mp h with h | h
    · exact h₁ n h n (List.mem_append_left _ (List.mem_append_right _ hn)) rfl
    · exact h₄ n h n hn rfl

include inv dat in
/-- **No other tree holds a leg of the tree of `x`**. -/
theorem MergeData.legs_off_x {n : ℕ} (hn : n ∈ pl.acd) :
    (∀ v ∈ pl.restV, n ∉ v.tree.legs) ∧ n ∉ pl.Ty.legs ∧ (∀ e ∈ st.blacks.flatten, n ∉ st.deco.fringeLegs e) ∧
      ∀ m t, Piece.tree m t ∈ st.pieces → n ∉ t.legs := by
  have hx := (dat.acd_ok inv).2.1 n hn
  refine ⟨fun v hv h => (dat.records_ne inv).2.1 ?_, fun h => (dat.records_ne inv).1 ?_,
    fun e he h => inv.tree_leg_not_fringe dat.memX hx he h, fun m t ht h => inv.tree_leg_not_piece dat.memX hx ht h⟩
  · rw [inv.tree_leg_unique dat.memX (dat.memRest hv) hx h]
    exact hv
  · refine inv.tree_leg_unique dat.memX dat.memY hx ?_
    simp only [OState.mgY, CTree.legs, CForest.legs, List.nil_append]
    exact h

include inv dat in
/-- **The leaves of the trees other than the stack are no deleted corner.** -/
theorem MergeData.leaves_off :
    (∀ k ∈ pl.Tr.leaves, k ≠ st.cname (st.mgKz pl) ∧ k ≠ st.cname (st.mgKb pl)) ∧
    (∀ k ∈ pl.Ty.leaves, k ≠ st.cname (st.mgKz pl) ∧ k ≠ st.cname (st.mgKb pl)) ∧
    ∀ v ∈ pl.restV, ∀ k ∈ v.tree.leaves, k ≠ st.cname (st.mgKz pl) ∧ k ≠ st.cname (st.mgKb pl) := by
  have hnd := inv.leaves_nodup
  rw [dat.verts] at hnd
  simp only [List.flatMap_cons] at hnd
  have ndX := (List.nodup_append.mp hnd).1
  have ndY := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
  simp only [OState.mgX, OState.mgY, CTree.leaves, CForest.leaves, leaves_stackOn, List.singleton_append,
    List.nodup_cons] at ndX ndY
  have kbX : st.mgKb pl ∉ (st.mgX pl).ds := fun h => dat.xy_apart inv (List.mem_cons_of_mem _ h)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have kzY : st.mgKz pl ∉ (st.mgY pl).ds := fun h => dat.xy_apart inv
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (List.mem_cons_of_mem _ h)
  refine ⟨fun k hk => ⟨fun e => ndX.1 (e ▸ hk), inv.leaf_ne dat.memX ?_ (dat.black_kb inv) kbX⟩,
    fun k hk => ⟨inv.leaf_ne dat.memY ?_ (dat.black_kz inv) kzY, fun e => ndY.1 (e ▸ hk)⟩,
    fun v hv k hk => ⟨inv.leaf_ne (dat.memRest hv) hk (dat.black_kz inv) fun h => dat.rest_apart inv
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (List.mem_flatMap.mpr ⟨v, hv, List.mem_cons_of_mem _ h⟩),
      inv.leaf_ne (dat.memRest hv) hk (dat.black_kb inv) fun h => dat.rest_apart inv
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (List.mem_flatMap.mpr ⟨v, hv, List.mem_cons_of_mem _ h⟩)⟩⟩
  · simp only [OState.mgX, CTree.leaves, CForest.leaves, leaves_stackOn]
    exact List.mem_cons_of_mem _ hk
  · simp only [OState.mgY, CTree.leaves, CForest.leaves]
    exact List.mem_cons_of_mem _ hk

include inv dat in
/-- The roots of the other records are neither deleted corner, nor are their names. -/
theorem MergeData.rest_root {v : VRec D} (hv : v ∈ pl.restV) : v.root ≠ st.mgKz pl ∧ v.root ≠ st.mgKb pl ∧
    st.cname v.root ≠ st.cname (st.mgKz pl) ∧ st.cname v.root ≠ st.cname (st.mgKb pl) := by
  have hr : v.root ∈ pl.restV.flatMap fun v => v.root :: v.ds := List.mem_flatMap.mpr ⟨v, hv, List.mem_cons_self⟩
  have h₁ : v.root ≠ st.mgKz pl := fun e => dat.rest_apart inv
    (List.mem_append_left _ (by rw [e]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hr
  have h₂ : v.root ≠ st.mgKb pl := fun e => dat.rest_apart inv
    (List.mem_append_right _ (by rw [e]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hr
  have hb := inv.root_black (dat.memRest hv)
  exact ⟨h₁, h₂, fun e => h₁ (inv.cname_inj _ _ hb (dat.black_kz inv) e),
    fun e => h₂ (inv.cname_inj _ _ hb (dat.black_kb inv) e)⟩

include inv dat in
/-- **The darts of the black faces other than the last of `F₁` and `F₂`** are not the mates of the deleted corners;
the last are. -/
theorem MergeData.hosts_off : (∃ Fx', pl.Fx = Fx' ++ [st.S.right (st.mgKb pl)] ∧
      ∀ e ∈ Fx', e ≠ st.S.right (st.mgKz pl) ∧ e ≠ st.S.right (st.mgKb pl)) ∧
    (∃ Fy', pl.Fy = Fy' ++ [st.S.right (st.mgKz pl)] ∧
      ∀ e ∈ Fy', e ≠ st.S.right (st.mgKz pl) ∧ e ≠ st.S.right (st.mgKb pl)) ∧
    ∀ ds ∈ pl.restB, ∀ e ∈ ds, e ≠ st.S.right (st.mgKz pl) ∧ e ≠ st.S.right (st.mgKb pl) := by
  obtain ⟨Fx', hFx⟩ := dat.shape_f₁ inv
  obtain ⟨Fy', hFy⟩ := dat.shape_f₂ inv
  obtain ⟨-, uniq⟩ := inv.blacks_unique
  have ap := dat.blacks_apart inv
  have m₁ : st.S.right (st.mgKb pl) ∈ st.S.right pl.d :: pl.Fx := by
    rw [hFx]; exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have m₂ : st.S.right (st.mgKz pl) ∈ st.S.right (facePerm st.S pl.d) :: pl.Fy := by
    rw [hFy]; exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have nd₁ := (inv.records.blackCycle _ dat.mem_f₁).1.nodup
  have nd₂ := (inv.records.blackCycle _ dat.mem_f₂).1.nodup
  rw [hFx] at nd₁
  rw [hFy] at nd₂
  have l₁ : st.S.right (st.mgKb pl) ∉ Fx' := fun h =>
    (List.nodup_append.mp (List.nodup_cons.mp nd₁).2).2.2 _ h _ List.mem_cons_self rfl
  have l₂ : st.S.right (st.mgKz pl) ∉ Fy' := fun h =>
    (List.nodup_append.mp (List.nodup_cons.mp nd₂).2).2.2 _ h _ List.mem_cons_self rfl
  have inF₁ : ∀ e ∈ Fx', e ∈ st.S.right pl.d :: pl.Fx := fun e he => by
    rw [hFx]; exact List.mem_cons_of_mem _ (List.mem_append_left _ he)
  have inF₂ : ∀ e ∈ Fy', e ∈ st.S.right (facePerm st.S pl.d) :: pl.Fy := fun e he => by
    rw [hFy]; exact List.mem_cons_of_mem _ (List.mem_append_left _ he)
  refine ⟨⟨Fx', hFx, fun e he => ⟨fun h => ap.1 ?_, fun h => l₁ (h ▸ he)⟩⟩,
    ⟨Fy', hFy, fun e he => ⟨fun h => l₂ (h ▸ he), fun h => ap.1 ?_⟩⟩, fun ds hds e he => ⟨fun h => ap.2.2 ?_,
      fun h => ap.2.1 ?_⟩⟩
  · rw [h] at he
    exact uniq _ dat.mem_f₁ _ dat.mem_f₂ (inF₁ _ (h ▸ he)) m₂
  · rw [h] at he
    exact uniq _ dat.mem_f₁ _ dat.mem_f₂ m₁ (inF₂ _ (h ▸ he))
  · have hds' : ds ∈ st.blacks := by rw [dat.blacks]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hds)
    rw [← uniq _ hds' _ dat.mem_f₂ (h ▸ he) m₂]
    exact hds
  · have hds' : ds ∈ st.blacks := by rw [dat.blacks]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hds)
    rw [← uniq _ hds' _ dat.mem_f₁ (h ▸ he) m₁]
    exact hds

include inv in
/-- The corner after a dart of a black face other than the mates of the deleted corners keeps its name, which is not
the name of a deleted corner. -/
theorem StateInv.mgName_off {e : D} (he : e ∈ st.blacks.flatten) (h₁ : e ≠ st.S.right (st.mgKz pl))
    (h₂ : e ≠ st.S.right (st.mgKb pl)) (hz : st.black (st.mgKz pl) = true) (hb : st.black (st.mgKb pl) = true) :
    st.mgCname pl (st.S.right e) = st.cname (st.S.right e) ∧ st.cname (st.S.right e) ≠ st.cname (st.mgKz pl) ∧
      st.cname (st.S.right e) ≠ st.cname (st.mgKb pl) := by
  have r₁ : st.S.right e ≠ st.mgKz pl := fun h => h₁ (by rw [← h, st.C.pairInvolutive])
  have r₂ : st.S.right e ≠ st.mgKb pl := fun h => h₂ (by rw [← h, st.C.pairInvolutive])
  have hr := inv.right_black (List.mem_flatten.mp he)
  exact ⟨st.mgCname_off pl r₁ r₂, fun h => r₁ (inv.cname_inj _ _ hr hz h), fun h => r₂ (inv.cname_inj _ _ hr hb h)⟩

end Facts

/-! ### The frame after the merge -/

section Frame

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat move in
/-- The darts of `F₁` and `F₂` other than the edges of the disk survive. -/
theorem MergeData.surv_hosts {z : D} (hz : z ∈ pl.Fx ++ pl.Fy) : ∃ e, (move.cut st.C).flag e = z := by
  obtain ⟨-, uniq⟩ := inv.blacks_unique
  have ap := dat.blacks_apart inv
  have col : st.C.faceColour z = true := by
    rcases List.mem_append.mp hz with h | h
    · exact (inv.records.blackCycle _ dat.mem_f₁).2 z (List.mem_cons_of_mem _ h)
    · exact (inv.records.blackCycle _ dat.mem_f₂).2 z (List.mem_cons_of_mem _ h)
  have nd₁ := List.nodup_cons.mp (inv.records.blackCycle _ dat.mem_f₁).1.nodup
  have nd₂ := List.nodup_cons.mp (inv.records.blackCycle _ dat.mem_f₂).1.nodup
  obtain ⟨-, c₁, c₂⟩ := dat.disk_cycle inv
  refine (move.cut_flag_iff st.C z).mpr ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e, c₁] at col; exact absurd col (by decide)
  · rw [e, c₂] at col; exact absurd col (by decide)
  · rcases List.mem_append.mp hz with h | h
    · exact nd₁.1 (e ▸ h)
    · exact ap.1 (uniq _ dat.mem_f₁ _ dat.mem_f₂ List.mem_cons_self (by rw [← e]; exact List.mem_cons_of_mem _ h))
  · rcases List.mem_append.mp hz with h | h
    · exact ap.1 (uniq _ dat.mem_f₁ _ dat.mem_f₂ (by rw [← e]; exact List.mem_cons_of_mem _ h) List.mem_cons_self)
    · exact nd₂.1 (e ▸ h)

include inv dat move in
/-- The darts of the other black faces, inner white faces and outer faces survive. -/
theorem MergeData.surv_rest_faces {L : List D}
    (hL : L ∈ pl.restB ∨ L ∈ pl.restW.map (·.ds) ++ facePieces st.pieces) {z : D} (hz : z ∈ L) :
    ∃ e, (move.cut st.C).flag e = z := by
  have ap := dat.blacks_apart inv
  obtain ⟨-, c₁, -⟩ := dat.disk_cycle inv
  rcases hL with hL | hL
  · have hb : L ∈ st.blacks := by rw [dat.blacks]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hL)
    refine dat.surv_face inv move (List.mem_append_left _ (List.mem_append_left _ hb)) (fun e => ap.2.1 (e ▸ hL))
      (fun e => ap.2.2 (e ▸ hL)) (fun e => ?_) hz
    have := (inv.records.blackCycle L hb).2 pl.d (by rw [e]; exact List.mem_cons_self)
    rw [c₁] at this
    exact absurd this (by decide)
  · have hw := dat.rest_mem hL
    have white := (inv.white_face hw).2
    have hL' : L ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces := by
      rcases List.mem_append.mp hw with h | h
      · exact List.mem_append_left _ (List.mem_append_right _ h)
      · exact List.mem_append_right _ h
    refine dat.surv_face inv move hL' (fun e => ?_) (fun e => ?_) (fun e => dat.disk_not_mem inv (e ▸ hL)) hz
    · have h₁ := white _ (by rw [e]; exact List.mem_cons_self)
      rw [(inv.records.blackCycle _ dat.mem_f₁).2 _ List.mem_cons_self] at h₁
      exact absurd h₁ (by decide)
    · have h₁ := white _ (by rw [e]; exact List.mem_cons_self)
      rw [(inv.records.blackCycle _ dat.mem_f₂).2 _ List.mem_cons_self] at h₁
      exact absurd h₁ (by decide)

include inv dat move in
/-- **The records after the merge at the original addresses**: `x` rooted at the deleted `P` with the stack gone, `y`
rooted at the deleted `Q` with `Q` gone, the other records kept. -/
theorem MergeData.frameD_verts :
    (st.frameD (move.cut st.C) (st.mgData Kt move)).verts =
      ⟨st.mgKz pl, pl.dsX, .strip pl.W pl.a pl.b (.copy pl.Tr)⟩ :: ⟨st.mgKb pl, pl.dsY, .copy pl.Ty⟩ :: pl.restV := by
  obtain ⟨ez, hez⟩ := dat.surv_x inv move (List.mem_cons_self (a := st.mgKz pl) (l := pl.dsX))
  obtain ⟨eb, heb⟩ := dat.surv_y inv move (List.mem_cons_self (a := st.mgKb pl) (l := pl.dsY))
  set f := (move.cut st.C).flag with hf
  have gone : ∀ x, x = pl.d ∨ x = facePerm st.S pl.d ∨ x = st.S.right pl.d ∨
      x = st.S.right (facePerm st.S pl.d) → ∀ e, f e ≠ x := by
    intro x hx e h
    have := (move.cut_flag_iff st.C x).mp ⟨e, h⟩
    rcases hx with rfl | rfl | rfl | rfl
    · exact this.1 rfl
    · exact this.2.1 rfl
    · exact this.2.2.1 rfl
    · exact this.2.2.2 rfl
  have g₁ : ∀ e, f e ≠ st.S.left⁻¹ pl.d := by
    rw [← dat.right_phi inv]; exact gone _ (.inr (.inr (.inr rfl)))
  have hx : VRec.pullTo f (st.mgX' pl) = some ⟨ez, pullList f pl.dsX, .strip pl.W pl.a pl.b (.copy pl.Tr)⟩ := by
    simp only [VRec.pullTo, OState.mgX', pullList_cons_out f (gone _ (.inl rfl)), pullList_cons_out f g₁, ← hez,
      pullList_cons_image]
  have hy : VRec.pullTo f (st.mgY' pl) = some ⟨eb, pullList f pl.dsY, .copy pl.Ty⟩ := by
    simp only [VRec.pullTo, OState.mgY', pullList_cons_out f (gone _ (.inr (.inl rfl))),
      pullList_cons_out f (gone _ (.inr (.inr (.inl rfl)))), ← heb, pullList_cons_image]
  show ((st.mgX' pl :: st.mgY' pl :: pl.restV).filterMap (VRec.pullTo f)).map
    (fun v => (⟨f v.root, v.ds.map f, v.tree⟩ : VRec D)) = _
  rw [List.filterMap_cons_some hx, List.filterMap_cons_some hy, List.map_cons, List.map_cons,
    filterMap_pullTo_back f pl.restV fun v hv x hx => dat.surv_rest inv move hv hx,
    pullList_map_of_surv f fun x hx => dat.surv_x inv move (List.mem_cons_of_mem _ hx),
    pullList_map_of_surv f fun x hx => dat.surv_y inv move (List.mem_cons_of_mem _ hx), hez, heb]

include inv dat move in
/-- **The black faces after the merge at the original addresses**: `F₁` and `F₂` merged, the others kept. -/
theorem MergeData.frameD_blacks :
    (st.frameD (move.cut st.C) (st.mgData Kt move)).blacks = (pl.Fx ++ pl.Fy) :: pl.restB := by
  show ((((pl.Fx ++ pl.Fy) :: pl.restB).map (pullList (move.cut st.C).flag)).map (·.map (move.cut st.C).flag)) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ((pl.Fx ++ pl.Fy) :: pl.restB)]
  refine List.map_congr_left fun L hL => ?_
  refine pullList_map_of_surv _ fun x hx => ?_
  rcases List.mem_cons.mp hL with h | h
  · rw [h] at hx
    exact dat.surv_hosts inv move hx
  · exact dat.surv_rest_faces inv move (.inl h) hx

include inv dat move in
/-- **The inner white faces after the merge at the original addresses**: the disk gone, the others kept. -/
theorem MergeData.frameD_whites :
    (st.frameD (move.cut st.C) (st.mgData Kt move)).whites = st.mgWhitesD pl Kt := by
  show ((st.mgWhitesD pl Kt).map (fun w => (⟨pullList (move.cut st.C).flag w.ds, w.R⟩ : WRec _))).map
    (fun w => (⟨w.ds.map (move.cut st.C).flag, w.R⟩ : WRec D)) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (st.mgWhitesD pl Kt)]
  refine List.map_congr_left fun w hw => ?_
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
  simp only [Function.comp_apply, id]
  rw [pullList_map_of_surv _ fun x hx => dat.surv_rest_faces inv move
    (.inr (List.mem_append_left _ (List.mem_map.mpr ⟨w₀, hw₀, rfl⟩))) hx]

include inv dat move in
/-- **The outer pieces after the merge at the original addresses** are kept. -/
theorem MergeData.frameD_pieces : (st.frameD (move.cut st.C) (st.mgData Kt move)).pieces = st.pieces := by
  show (st.pieces.map (Piece.pullTo (move.cut st.C).flag)).map (Piece.map (move.cut st.C).flag) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id st.pieces]
  refine List.map_congr_left fun P hP => ?_
  cases P with
  | face L =>
      simp only [Function.comp_apply, Piece.pullTo, Piece.map, id]
      rw [pullList_map_of_surv _ fun x hx => dat.surv_rest_faces inv move
        (.inr (List.mem_append_right _ (mem_facePieces hP))) hx]
  | tree m t => rfl

include inv dat move in
/-- The outer reading after the merge at the original addresses. -/
theorem MergeData.frameD_outerReading :
    (st.frameD (move.cut st.C) (st.mgData Kt move)).outerReading = st.mgOuterReading pl :=
  Frame.outerReading_congr rfl (dat.frameD_pieces inv move)

end Frame

/-! ### The factors of the merge -/

namespace OState

variable (Kt : OpenKit) (st : OState D) (pl : MergePlan D)

/-- **The rest of the vertex trees** at the colour `x` below the root strip of `x`: the other children of its COPY
node, the tree of `y` without the deleted `Q` at the root colour of `y`, and the other records. -/
def mgPsi (x : ℕ) (κ ℓ : ℕ → ℕ) : ℂ :=
  pl.Tr.val (Kt.strand false) x κ ℓ * (pl.Ty.val (Kt.strand true) (κ (st.cname (facePerm st.S pl.d))) κ ℓ *
    (pl.restV.map fun v => st.deco.vertexVal Kt v κ ℓ).prod)

/-- The host word of `F₂` from the surviving `Q` to the deleted `P`. -/
def mgXm (κ ℓ : ℕ → ℕ) : Matrix (Fin Kt.q) (Fin Kt.q) ℂ :=
  st.deco.hostWord Kt pl.Fy.dropLast κ ℓ * fringeMat Kt (st.fringes (st.S.right (st.mgKz pl))) κ ℓ

/-- The host word of `F₁` from the surviving `P` to the deleted `Q`. -/
def mgYm (κ ℓ : ℕ → ℕ) : Matrix (Fin Kt.q) (Fin Kt.q) ℂ :=
  st.deco.hostWord Kt pl.Fx.dropLast κ ℓ * fringeMat Kt (st.fringes (st.S.right (st.mgKb pl))) κ ℓ

/-- The traces of the other black faces. -/
def mgRh (κ ℓ : ℕ → ℕ) : ℂ := (pl.restB.map fun ds => Matrix.trace (st.deco.hostWord Kt ds κ ℓ)).prod

/-- The maps of the other inner white faces. -/
def mgRW (ℓ : ℕ → ℕ) : ℂ := (pl.restW.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod

/-- The other regions and the outer content. -/
def mgRd (κ ℓ : ℕ → ℕ) : ℂ := st.mgRW pl ℓ * st.frame.outerVal Kt κ ℓ

/-- The legs off the stack and off the first side of the root strip of `x`. -/
def mgOthers : List ℕ := st.legs.filter fun n => n ∉ pl.acd

end OState

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
/-- **The vertex trees before the merge**: the root strip of `x` above the stack of the deleted `P`, the bare deleted
`Q` reading the root colour of `y`. -/
theorem MergeData.vert (κ ℓ : ℕ → ℕ) (hκ : ∀ k ∈ st.corners, κ k < Kt.q) :
    st.frame.vertexProd Kt κ ℓ =
      (if κ (st.cname (facePerm st.S pl.d)) = κ (st.cname (st.mgKb pl)) then 1 else 0) * ∑ x : Fin Kt.q,
        wordBlock Kt.q (Kt.pass false) pl.W (κ (st.cname pl.d)) x.val (pl.a.map ℓ).reverse (pl.b.map ℓ) *
          wordBlock Kt.q (Kt.pass false) (stackWord pl.ps) x.val (κ (st.cname (st.mgKz pl)))
            ((stackFirst pl.ps).map ℓ).reverse ((stackSecond pl.ps).map ℓ) * st.mgPsi Kt pl x.val κ ℓ := by
  have hl := stack_lengths_of_read (dat.readX inv).2.2
  have hkz : κ (st.cname (st.mgKz pl)) < Kt.q := hκ _ (inv.cname_mem_corners (dat.black_kz inv))
  have hX : st.deco.vertexVal Kt (st.mgX pl) κ ℓ = ∑ x : Fin Kt.q,
      wordBlock Kt.q (Kt.pass false) pl.W (κ (st.cname pl.d)) x.val (pl.a.map ℓ).reverse (pl.b.map ℓ) *
        (wordBlock Kt.q (Kt.pass false) (stackWord pl.ps) x.val (κ (st.cname (st.mgKz pl)))
          ((stackFirst pl.ps).map ℓ).reverse ((stackSecond pl.ps).map ℓ) * pl.Tr.val (Kt.strand false) x.val κ ℓ) := by
    show (st.mgX pl).tree.val (Kt.strand (st.C.shore pl.d)) (κ (st.cname pl.d)) κ ℓ = _
    rw [dat.shoreX]
    simp only [OState.mgX, CTree.val, CForest.val]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [val_stackOn_leaf pl.ps hl _ x.val x.isLt κ ℓ hkz]
    rfl
  have hY : st.deco.vertexVal Kt (st.mgY pl) κ ℓ =
      (if κ (st.cname (facePerm st.S pl.d)) = κ (st.cname (st.mgKb pl)) then 1 else 0) *
        pl.Ty.val (Kt.strand true) (κ (st.cname (facePerm st.S pl.d))) κ ℓ := by
    show (st.mgY pl).tree.val (Kt.strand (st.C.shore (facePerm st.S pl.d))) (κ (st.cname (facePerm st.S pl.d))) κ ℓ = _
    rw [dat.shore_e inv]
    simp only [OState.mgY, CTree.val, CForest.val]
  show (st.verts.map fun v => st.deco.vertexVal Kt v κ ℓ).prod = _
  rw [dat.verts]
  simp only [List.map_cons, List.prod_cons, hX, hY, OState.mgPsi]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

include inv dat move in
/-- **The vertex trees after the merge**: the root strip of `x` above the rest. -/
theorem MergeData.vert' (κ ℓ : ℕ → ℕ) :
    (st.frameD (move.cut st.C) (st.mgData Kt move)).vertexProd Kt κ ℓ = ∑ x : Fin Kt.q,
      wordBlock Kt.q (Kt.pass false) pl.W (κ (st.cname pl.d)) x.val (pl.a.map ℓ).reverse (pl.b.map ℓ) *
        st.mgPsi Kt pl x.val κ ℓ := by
  have hzb := dat.kz_ne_kb inv
  have hsz : st.C.shore (st.mgKz pl) = false := dat.shore_x' inv (List.mem_cons_of_mem _ List.mem_cons_self)
  have hsb : st.C.shore (st.mgKb pl) = true := dat.shoreY inv (List.mem_cons_of_mem _ List.mem_cons_self)
  have hrest : (pl.restV.map fun v => (st.mgDeco pl).vertexVal Kt v κ ℓ) =
      pl.restV.map fun v => st.deco.vertexVal Kt v κ ℓ := List.map_congr_left fun v hv => by
    obtain ⟨h₁, h₂, -, -⟩ := dat.rest_root inv hv
    show v.tree.val (Kt.strand (st.C.shore v.root)) (κ (st.mgCname pl v.root)) κ ℓ =
      v.tree.val (Kt.strand (st.C.shore v.root)) (κ (st.cname v.root)) κ ℓ
    rw [st.mgCname_off pl h₁ h₂]
  have hX : (st.mgDeco pl).vertexVal Kt ⟨st.mgKz pl, pl.dsX, .strip pl.W pl.a pl.b (.copy pl.Tr)⟩ κ ℓ =
      ∑ x : Fin Kt.q, wordBlock Kt.q (Kt.pass false) pl.W (κ (st.cname pl.d)) x.val (pl.a.map ℓ).reverse
        (pl.b.map ℓ) * pl.Tr.val (Kt.strand false) x.val κ ℓ := by
    show (CTree.strip pl.W pl.a pl.b (.copy pl.Tr)).val (Kt.strand (st.C.shore (st.mgKz pl)))
      (κ (st.mgCname pl (st.mgKz pl))) κ ℓ = _
    rw [hsz]
    unfold OState.mgCname
    rw [Function.update_self]
    simp only [CTree.val]
    rfl
  have hY : (st.mgDeco pl).vertexVal Kt ⟨st.mgKb pl, pl.dsY, .copy pl.Ty⟩ κ ℓ =
      pl.Ty.val (Kt.strand true) (κ (st.cname (facePerm st.S pl.d))) κ ℓ := by
    show (CTree.copy pl.Ty).val (Kt.strand (st.C.shore (st.mgKb pl))) (κ (st.mgCname pl (st.mgKb pl))) κ ℓ = _
    rw [hsb]
    unfold OState.mgCname
    rw [Function.update_of_ne hzb.symm, Function.update_self]
    rfl
  show ((st.frameD (move.cut st.C) (st.mgData Kt move)).verts.map fun v =>
    (st.mgDeco pl).vertexVal Kt v κ ℓ).prod = _
  rw [dat.frameD_verts inv move]
  simp only [List.map_cons, List.prod_cons, hrest, hX, hY, OState.mgPsi, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

include inv dat in
/-- **The hosts before the merge**: `F₁` reads the surviving `P` then the deleted `Q`, `F₂` the surviving `Q` then the
deleted `P`. -/
theorem MergeData.host (κ ℓ : ℕ → ℕ) : st.frame.hostProd Kt κ ℓ =
    Matrix.trace (cornerAt Kt true (κ (st.cname (st.mgKb pl))) * cornerAt Kt false (κ (st.cname pl.d)) *
      st.mgYm Kt pl κ ℓ) * Matrix.trace (cornerAt Kt false (κ (st.cname (st.mgKz pl))) *
        cornerAt Kt true (κ (st.cname (facePerm st.S pl.d))) * st.mgXm Kt pl κ ℓ) * st.mgRh Kt pl κ ℓ := by
  obtain ⟨⟨Fx', hFx, -⟩, ⟨Fy', hFy, -⟩, -⟩ := dat.hosts_off inv
  have hsb : st.C.shore (st.mgKb pl) = true := dat.shoreY inv (List.mem_cons_of_mem _ List.mem_cons_self)
  have hsz : st.C.shore (st.mgKz pl) = false := dat.shore_x' inv (List.mem_cons_of_mem _ List.mem_cons_self)
  have h₁ : Matrix.trace (st.deco.hostWord Kt (st.S.right pl.d :: pl.Fx) κ ℓ) =
      Matrix.trace (cornerAt Kt true (κ (st.cname (st.mgKb pl))) * cornerAt Kt false (κ (st.cname pl.d)) *
        st.mgYm Kt pl κ ℓ) := by
    rw [← trace_rot3]
    congr 1
    unfold OState.mgYm
    rw [hFx, List.dropLast_concat, Deco.hostWord_cons, Deco.hostWord_append_single]
    simp only [OState.deco]
    rw [dat.fringe₁, st.C.pairInvolutive, st.C.pairInvolutive, dat.shoreX, hsb, fringeMat_nil, one_mul]
    simp only [Matrix.mul_assoc]
  have h₂ : Matrix.trace (st.deco.hostWord Kt (st.S.right (facePerm st.S pl.d) :: pl.Fy) κ ℓ) =
      Matrix.trace (cornerAt Kt false (κ (st.cname (st.mgKz pl))) *
        cornerAt Kt true (κ (st.cname (facePerm st.S pl.d))) * st.mgXm Kt pl κ ℓ) := by
    rw [← trace_rot3]
    congr 1
    unfold OState.mgXm
    rw [hFy, List.dropLast_concat, Deco.hostWord_cons, Deco.hostWord_append_single]
    simp only [OState.deco]
    rw [dat.fringe₂, st.C.pairInvolutive, st.C.pairInvolutive, dat.shore_e inv, hsz, fringeMat_nil, one_mul]
    simp only [Matrix.mul_assoc]
  show (st.blacks.map fun ds => Matrix.trace (st.deco.hostWord Kt ds κ ℓ)).prod = _
  rw [dat.blacks]
  simp only [List.map_cons, List.prod_cons]
  rw [h₁, h₂]
  unfold OState.mgRh
  ring

include inv dat in
/-- A host word along the darts of black faces other than the mates of the deleted corners reads the same corner
names after the merge. -/
theorem MergeData.hostWord_same (κ ℓ : ℕ → ℕ) {L : List D}
    (hL : ∀ e ∈ L, e ∈ st.blacks.flatten ∧ e ≠ st.S.right (st.mgKz pl) ∧ e ≠ st.S.right (st.mgKb pl)) :
    (st.mgDeco pl).hostWord Kt L κ ℓ = st.deco.hostWord Kt L κ ℓ :=
  Deco.hostWord_congr _ _ L κ κ ℓ ℓ fun e he => ⟨rfl, rfl, by
    obtain ⟨h₀, h₁, h₂⟩ := hL e he
    show κ (st.mgCname pl (st.S.right e)) = κ (st.cname (st.S.right e))
    rw [(inv.mgName_off h₀ h₁ h₂ (dat.black_kz inv) (dat.black_kb inv)).1]⟩

include dat in
/-- The darts of `F₁`, `F₂` and of the other black faces are darts of black faces. -/
theorem MergeData.hosts_mem : (∀ e ∈ pl.Fx, e ∈ st.blacks.flatten) ∧ (∀ e ∈ pl.Fy, e ∈ st.blacks.flatten) ∧
    ∀ ds ∈ pl.restB, ∀ e ∈ ds, e ∈ st.blacks.flatten := by
  have hB : ∀ ds ∈ pl.restB, ds ∈ st.blacks := fun ds hds => by
    rw [dat.blacks]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hds)
  exact ⟨fun e he => List.mem_flatten.mpr ⟨_, dat.mem_f₁, List.mem_cons_of_mem _ he⟩,
    fun e he => List.mem_flatten.mpr ⟨_, dat.mem_f₂, List.mem_cons_of_mem _ he⟩,
    fun ds hds e he => List.mem_flatten.mpr ⟨ds, hB ds hds, he⟩⟩

include inv dat move in
/-- **The hosts after the merge**: `F₁` and `F₂` merged read the surviving `Q` and the surviving `P`. -/
theorem MergeData.host' (κ ℓ : ℕ → ℕ) : (st.frameD (move.cut st.C) (st.mgData Kt move)).hostProd Kt κ ℓ =
    Matrix.trace (cornerAt Kt true (κ (st.cname (facePerm st.S pl.d))) * st.mgXm Kt pl κ ℓ *
      cornerAt Kt false (κ (st.cname pl.d)) * st.mgYm Kt pl κ ℓ) * st.mgRh Kt pl κ ℓ := by
  obtain ⟨⟨Fx', hFx, offx⟩, ⟨Fy', hFy, offy⟩, offr⟩ := dat.hosts_off inv
  obtain ⟨memx, memy, memr⟩ := dat.hosts_mem
  have hzb := dat.kz_ne_kb inv
  have hsb : st.C.shore (st.mgKb pl) = true := dat.shoreY inv (List.mem_cons_of_mem _ List.mem_cons_self)
  have hsz : st.C.shore (st.mgKz pl) = false := dat.shore_x' inv (List.mem_cons_of_mem _ List.mem_cons_self)
  have hx' : ∀ e ∈ Fx', e ∈ st.blacks.flatten ∧ e ≠ st.S.right (st.mgKz pl) ∧ e ≠ st.S.right (st.mgKb pl) :=
    fun e he => ⟨memx e (by rw [hFx]; exact List.mem_append_left _ he), offx e he⟩
  have hy' : ∀ e ∈ Fy', e ∈ st.blacks.flatten ∧ e ≠ st.S.right (st.mgKz pl) ∧ e ≠ st.S.right (st.mgKb pl) :=
    fun e he => ⟨memy e (by rw [hFy]; exact List.mem_append_left _ he), offy e he⟩
  have hm : (st.mgDeco pl).hostWord Kt (pl.Fx ++ pl.Fy) κ ℓ = st.mgYm Kt pl κ ℓ *
      (cornerAt Kt true (κ (st.cname (facePerm st.S pl.d))) * st.mgXm Kt pl κ ℓ *
        cornerAt Kt false (κ (st.cname pl.d))) := by
    unfold OState.mgYm OState.mgXm
    rw [hFx, hFy, List.dropLast_concat, List.dropLast_concat, Deco.hostWord_append, Deco.hostWord_append_single,
      Deco.hostWord_append_single, dat.hostWord_same inv κ ℓ hx', dat.hostWord_same inv κ ℓ hy']
    simp only [OState.mgDeco]
    rw [st.C.pairInvolutive, st.C.pairInvolutive, hsb, hsz]
    unfold OState.mgCname
    rw [Function.update_self, Function.update_of_ne hzb.symm, Function.update_self]
    simp only [Matrix.mul_assoc]
  have hr : (pl.restB.map fun ds => Matrix.trace ((st.mgDeco pl).hostWord Kt ds κ ℓ)).prod = st.mgRh Kt pl κ ℓ := by
    unfold OState.mgRh
    congr 1
    refine List.map_congr_left fun ds hds => ?_
    rw [dat.hostWord_same inv κ ℓ fun e he => ⟨memr ds hds e he, offr ds hds e he⟩]
  show ((st.frameD (move.cut st.C) (st.mgData Kt move)).blacks.map fun ds =>
    Matrix.trace ((st.mgDeco pl).hostWord Kt ds κ ℓ)).prod = _
  rw [dat.frameD_blacks inv move]
  simp only [List.map_cons, List.prod_cons]
  rw [hm, Matrix.trace_mul_comm, hr]

include inv dat in
/-- **The regions before the merge**: the disk reads the first side of the root strip of `x` and the first sides of
the stack through its old map. -/
theorem MergeData.region (κ ℓ : ℕ → ℕ) : st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ =
    pl.O ((stackFirst pl.ps).map ℓ) (pl.a.map ℓ).reverse * st.mgRd Kt pl κ ℓ := by
  show (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod * st.frame.outerVal Kt κ ℓ = _
  rw [dat.whites]
  simp only [List.map_cons, List.prod_cons]
  rw [dat.disk_reading inv, itemLegs_map_inl]
  unfold MergePlan.O OState.mgRd OState.mgRW
  rw [List.reverse_reverse, List.map_append, mul_assoc]

include inv dat in
/-- **The other factors read neither the deleted corners nor the legs of the stack and of the first side of the root
strip of `x`.** -/
theorem MergeData.off (κ κ' ℓ ℓ' : ℕ → ℕ)
    (hκ : ∀ m, m ∉ [st.cname (st.mgKz pl), st.cname (st.mgKb pl)] → κ m = κ' m)
    (hℓ : ∀ m, m ∉ pl.a ++ (stackFirst pl.ps ++ stackSecond pl.ps) → ℓ m = ℓ' m) :
    (∀ x, st.mgPsi Kt pl x κ ℓ = st.mgPsi Kt pl x κ' ℓ') ∧ st.mgXm Kt pl κ ℓ = st.mgXm Kt pl κ' ℓ' ∧
      st.mgYm Kt pl κ ℓ = st.mgYm Kt pl κ' ℓ' ∧ st.mgRh Kt pl κ ℓ = st.mgRh Kt pl κ' ℓ' := by
  have kk : ∀ m, m ≠ st.cname (st.mgKz pl) → m ≠ st.cname (st.mgKb pl) → κ m = κ' m := fun m h₁ h₂ =>
    hκ m (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h₁, h₂⟩)
  obtain ⟨lTr, lTy, lrest⟩ := dat.leaves_off inv
  have names := dat.names_ne inv
  obtain ⟨⟨Fx', hFx, offx⟩, ⟨Fy', hFy, offy⟩, offr⟩ := dat.hosts_off inv
  obtain ⟨memx, memy, memr⟩ := dat.hosts_mem
  have fm : ∀ e ∈ st.blacks.flatten, fringeMat Kt (st.fringes e) κ ℓ = fringeMat Kt (st.fringes e) κ' ℓ' :=
    fun e he => by
      rw [fringeMat_colours _ (fun f hf => (inv.fringe_ok e f hf).1) κ κ' ℓ]
      exact fringeMat_congr_legs _ κ' fun n hn => hℓ n fun h => (dat.legs_off_x inv h).2.2.1 e he hn
  have hw : ∀ L : List D, (∀ e ∈ L, e ∈ st.blacks.flatten ∧ e ≠ st.S.right (st.mgKz pl) ∧
      e ≠ st.S.right (st.mgKb pl)) → st.deco.hostWord Kt L κ ℓ = st.deco.hostWord Kt L κ' ℓ' := fun L hL =>
    Deco.hostWord_congr _ _ L κ κ' ℓ ℓ' fun e he => by
      obtain ⟨h₀, h₁, h₂⟩ := hL e he
      obtain ⟨-, n₁, n₂⟩ := inv.mgName_off h₀ h₁ h₂ (dat.black_kz inv) (dat.black_kb inv)
      exact ⟨fm e h₀, rfl, kk _ n₁ n₂⟩
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · have hrest : (pl.restV.map fun v => st.deco.vertexVal Kt v κ ℓ) =
        pl.restV.map fun v => st.deco.vertexVal Kt v κ' ℓ' := List.map_congr_left fun v hv => by
      obtain ⟨-, -, n₁, n₂⟩ := dat.rest_root inv hv
      show v.tree.val (Kt.strand (st.C.shore v.root)) (κ (st.cname v.root)) κ ℓ =
        v.tree.val (Kt.strand (st.C.shore v.root)) (κ' (st.cname v.root)) κ' ℓ'
      rw [kk _ n₁ n₂, CTree.val_congr_colours _ _ ℓ fun k hk => kk k (lrest v hv k hk).1 (lrest v hv k hk).2]
      exact CTree.val_congr_legs _ _ κ' fun n hn => hℓ n fun h => (dat.legs_off_x inv h).1 v hv hn
    unfold OState.mgPsi
    rw [hrest, kk _ (names.2.2.2.1.symm) names.2.2.2.2.2,
      CForest.val_congr_colours _ _ ℓ fun k hk => kk k (lTr k hk).1 (lTr k hk).2,
      CForest.val_congr_colours _ _ ℓ fun k hk => kk k (lTy k hk).1 (lTy k hk).2,
      CForest.val_congr_legs _ _ κ' fun n hn => hℓ n ((dat.legs_apart inv).2.2 n hn),
      CForest.val_congr_legs pl.Ty _ κ' fun n hn => hℓ n fun h => (dat.legs_off_x inv h).2.1 hn]
  · unfold OState.mgXm
    rw [hFy, List.dropLast_concat,
      hw Fy' fun e he => ⟨memy e (by rw [hFy]; exact List.mem_append_left _ he), offy e he⟩,
      fm _ (memy _ (by rw [hFy]; exact List.mem_append_right _ List.mem_cons_self))]
  · unfold OState.mgYm
    rw [hFx, List.dropLast_concat,
      hw Fx' fun e he => ⟨memx e (by rw [hFx]; exact List.mem_append_left _ he), offx e he⟩,
      fm _ (memx _ (by rw [hFx]; exact List.mem_append_right _ List.mem_cons_self))]
  · unfold OState.mgRh
    congr 1
    refine List.map_congr_left fun ds hds => ?_
    rw [hw ds fun e he => ⟨memr ds hds e he, offr ds hds e he⟩]

include inv dat in
/-- **The other regions and the outer content read neither the deleted corners nor the legs of the disk.** -/
theorem MergeData.Rd_off (κ κ' ℓ ℓ' : ℕ → ℕ)
    (hκ : ∀ m, m ∉ [st.cname (st.mgKz pl), st.cname (st.mgKb pl)] → κ m = κ' m)
    (hℓ : ∀ m, m ∉ pl.a ++ stackFirst pl.ps → ℓ m = ℓ' m) : st.mgRd Kt pl κ ℓ = st.mgRd Kt pl κ' ℓ' := by
  have hmark : ∀ k, k = markOne ∨ k = markTwo → κ k = κ' k := fun k hk => hκ k fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> rcases hk with rfl | rfl
    · exact (inv.cname_mark _ (dat.black_kz inv)).1 h.symm
    · exact (inv.cname_mark _ (dat.black_kz inv)).2 h.symm
    · exact (inv.cname_mark _ (dat.black_kb inv)).1 h.symm
    · exact (inv.cname_mark _ (dat.black_kb inv)).2 h.symm
  have acd : ∀ n, n ∈ pl.a ++ stackFirst pl.ps → n ∈ pl.acd := fun n h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h)
  have hrw : st.mgRW pl ℓ = st.mgRW pl ℓ' := by
    unfold OState.mgRW
    congr 1
    refine List.map_congr_left fun w hw => ?_
    congr 1
    exact List.map_congr_left fun n hn => hℓ n (dat.reading_off_disk inv
      (List.mem_append_left _ (List.mem_map_of_mem hw)) (mem_itemLegs.mp hn))
  have hout : st.frame.outerVal Kt κ ℓ = st.frame.outerVal Kt κ' ℓ' := by
    unfold Frame.outerVal
    congr 1
    · congr 1
      refine List.map_congr_left fun P hP => ?_
      cases P with
      | face L => rfl
      | tree m t =>
          obtain ⟨hm, hleaves, -⟩ := inv.piece_ok m t hP
          show t.val (Kt.strand false) (κ m) κ ℓ = t.val (Kt.strand false) (κ' m) κ' ℓ'
          rw [hmark m hm, CTree.val_congr_colours t _ ℓ fun k hk => hmark k (hleaves k hk)]
          exact CTree.val_congr_legs t _ κ' fun n hn => hℓ n fun h =>
            (dat.legs_off_x inv (acd n h)).2.2.2 m t hP hn
    · congr 1
      refine List.map_congr_left fun n hn => hℓ n fun h => ?_
      obtain ⟨P, hP, hx⟩ := Frame.mem_outerReading (mem_itemLegs.mp hn)
      cases P with
      | face L => exact dat.reading_off_disk inv (List.mem_append_right _ (mem_facePieces hP)) hx h
      | tree m t =>
          have hx' : Sum.inl n ∈ t.items ++ [Sum.inr m] := hx
          rcases List.mem_append.mp hx' with hx' | hx'
          · have hn' : n ∈ t.legs := by
              rw [CTree.legs_eq_items]
              exact mem_itemLegs.mpr hx'
            exact (dat.legs_off_x inv (acd n h)).2.2.2 m t hP hn'
          · simp at hx'
  unfold OState.mgRd
  rw [hrw, hout]

include inv dat in
/-- The outer content does not read the second sides of the stack when the face beyond the stem is inner, and its
trees never do. -/
theorem MergeData.outer_off_beyond (κ ℓ ℓ₁ : ℕ → ℕ) (hv : ∀ n, n ∉ stackSecond pl.ps → ℓ₁ n = ℓ n) :
    (st.pieces.map fun P => pieceVal Kt P κ ℓ₁).prod = (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod ∧
      (st.mgKz pl ∉ (facePieces st.pieces).flatten →
        (itemLegs st.frame.outerReading).map ℓ₁ = (itemLegs st.frame.outerReading).map ℓ) := by
  have dd : ∀ n, n ∈ stackSecond pl.ps → n ∈ pl.acd := fun n h =>
    List.mem_append_right _ (List.mem_append_right _ h)
  refine ⟨?_, fun hz => ?_⟩
  · congr 1
    refine List.map_congr_left fun P hP => ?_
    cases P with
    | face L => rfl
    | tree m t =>
        show t.val (Kt.strand false) (κ m) κ ℓ₁ = t.val (Kt.strand false) (κ m) κ ℓ
        exact CTree.val_congr_legs t _ κ fun n hn => hv n fun h => (dat.legs_off_x inv (dd n h)).2.2.2 m t hP hn
  · refine List.map_congr_left fun n hn => hv n fun h => ?_
    obtain ⟨P, hP, hx⟩ := Frame.mem_outerReading (mem_itemLegs.mp hn)
    cases P with
    | face L =>
        have hLp := mem_facePieces hP
        exact dat.reading_off_beyond inv (List.mem_append_right _ hLp)
          (fun h' => hz (List.mem_flatten.mpr ⟨L, hLp, h'⟩)) hx h
    | tree m t =>
        have hx' : Sum.inl n ∈ t.items ++ [Sum.inr m] := hx
        rcases List.mem_append.mp hx' with hx' | hx'
        · have hn' : n ∈ t.legs := by
            rw [CTree.legs_eq_items]
            exact mem_itemLegs.mpr hx'
          exact (dat.legs_off_x inv (dd n h)).2.2.2 m t hP hn'
        · simp at hx'

include inv dat move in
/-- **The regions after the merge**: the face beyond the stem of the deleted `P` reads the first side of the root
strip of `x` through the old map of the disk, summed over the second sides of the stack. -/
theorem MergeData.region' (κ ℓ : ℕ → ℕ) :
    (st.frameD (move.cut st.C) (st.mgData Kt move)).regionProd ℓ *
      (st.frameD (move.cut st.C) (st.mgData Kt move)).outerVal Kt κ ℓ =
    sumVars (st.frame.ldim Kt) (stackSecond pl.ps)
      (fun ℓ₁ => pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse * st.mgRd Kt pl κ ℓ₁) ℓ := by
  -- the frame after the merge
  have hreg : (st.frameD (move.cut st.C) (st.mgData Kt move)).regionProd ℓ = (pl.restW.map fun w =>
      (if st.mgKz pl ∈ w.ds then st.mgCompose pl Kt (itemLegs (st.deco.reading w.ds))
        (itemLegs ((st.mgDeco pl).reading w.ds)) w.R else w.R)
          ((itemLegs ((st.mgDeco pl).reading w.ds)).map ℓ)).prod := by
    show ((st.frameD (move.cut st.C) (st.mgData Kt move)).whites.map fun w =>
      w.R ((itemLegs ((st.mgDeco pl).reading w.ds)).map ℓ)).prod = _
    rw [dat.frameD_whites inv move]
    unfold OState.mgWhitesD
    rw [List.map_map]
    rfl
  have hout : (st.frameD (move.cut st.C) (st.mgData Kt move)).outerVal Kt κ ℓ =
      (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod *
        st.mgOuterMap pl Kt ((itemLegs (st.mgOuterReading pl)).map ℓ) := by
    show ((st.frameD (move.cut st.C) (st.mgData Kt move)).pieces.map fun P => pieceVal Kt P κ ℓ).prod *
      st.mgOuterMap pl Kt ((itemLegs (st.frameD (move.cut st.C) (st.mgData Kt move)).outerReading).map ℓ) = _
    rw [dat.frameD_pieces inv move, dat.frameD_outerReading inv move]
  have hOV : ∀ ℓ₁, st.frame.outerVal Kt κ ℓ₁ = (st.pieces.map fun P => pieceVal Kt P κ ℓ₁).prod *
      st.outerMap ((itemLegs st.frame.outerReading).map ℓ₁) := fun _ => rfl
  have offW : ∀ w ∈ pl.restW, st.mgKz pl ∉ w.ds → ∀ ℓ₁ : ℕ → ℕ, (∀ n, n ∉ stackSecond pl.ps → ℓ₁ n = ℓ n) →
      w.R ((itemLegs (st.deco.reading w.ds)).map ℓ₁) = w.R ((itemLegs (st.deco.reading w.ds)).map ℓ) :=
    fun w hw hz ℓ₁ hv => congrArg w.R (List.map_congr_left fun n hn => hv n (dat.reading_off_beyond inv
      (dat.rest_mem (List.mem_append_left _ (List.mem_map_of_mem hw))) hz (mem_itemLegs.mp hn)))
  have sameW : ∀ w ∈ pl.restW, st.mgKz pl ∉ w.ds → (if st.mgKz pl ∈ w.ds then st.mgCompose pl Kt
      (itemLegs (st.deco.reading w.ds)) (itemLegs ((st.mgDeco pl).reading w.ds)) w.R else w.R)
        ((itemLegs ((st.mgDeco pl).reading w.ds)).map ℓ) = w.R ((itemLegs (st.deco.reading w.ds)).map ℓ) :=
    fun w hw hz => by
      rw [ite_eq_right hz, inv.mgReading_same (dat.rest_mem (List.mem_append_left _ (List.mem_map_of_mem hw))) hz]
  by_cases hz : st.mgKz pl ∈ (facePieces st.pieces).flatten
  · -- the face beyond the stem is outer
    have hW : ∀ w ∈ pl.restW, st.mgKz pl ∉ w.ds := fun w hw h => (inv.face_parts).2.2.2 _
      (List.mem_flatten.mpr ⟨w.ds, by rw [dat.whites]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hw), h⟩) hz
    have hcomp : st.mgCompose pl Kt (itemLegs st.frame.outerReading) (itemLegs (st.mgOuterReading pl)) st.outerMap
        ((itemLegs (st.mgOuterReading pl)).map ℓ) = sumVars (st.frame.ldim Kt) (stackSecond pl.ps)
          (fun ℓ₁ => pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse *
            st.outerMap ((itemLegs st.frame.outerReading).map ℓ₁)) ℓ :=
      st.mgCompose_apply pl Kt _ _ _ ℓ (dat.outer_beyond inv hz).1 (dat.outer_beyond inv hz).2
    have hRW : st.mgRW pl ℓ = (pl.restW.map fun w => (if st.mgKz pl ∈ w.ds then st.mgCompose pl Kt
        (itemLegs (st.deco.reading w.ds)) (itemLegs ((st.mgDeco pl).reading w.ds)) w.R else w.R)
          ((itemLegs ((st.mgDeco pl).reading w.ds)).map ℓ)).prod := by
      unfold OState.mgRW
      congr 1
      exact List.map_congr_left fun w hw => (sameW w hw (hW w hw)).symm
    rw [hreg, hout, ← hRW]
    unfold OState.mgOuterMap
    rw [ite_eq_left hz, hcomp]
    have e : (fun ℓ₁ => pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse * st.mgRd Kt pl κ ℓ₁) =
        fun ℓ₁ => (st.mgRW pl ℓ₁ * (st.pieces.map fun P => pieceVal Kt P κ ℓ₁).prod) *
          (pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse *
            st.outerMap ((itemLegs st.frame.outerReading).map ℓ₁)) := funext fun ℓ₁ => by
      unfold OState.mgRd
      rw [hOV]
      ring
    have hc : ∀ ℓ₁, Visits (st.frame.ldim Kt) (stackSecond pl.ps) ℓ ℓ₁ →
        st.mgRW pl ℓ₁ * (st.pieces.map fun P => pieceVal Kt P κ ℓ₁).prod =
          st.mgRW pl ℓ * (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod := fun ℓ₁ hv => by
      rw [(dat.outer_off_beyond inv κ ℓ ℓ₁ hv.2).1]
      unfold OState.mgRW
      congr 1
      exact congrArg List.prod (List.map_congr_left fun w hw => offW w hw (hW w hw) ℓ₁ hv.2)
    rw [e, sumVars_mul_off _ _ _ (fun ℓ₁ => st.mgRW pl ℓ₁ * (st.pieces.map fun P => pieceVal Kt P κ ℓ₁).prod) ℓ hc]
    ring
  · -- the face beyond the stem is inner
    have col : st.C.faceColour (st.mgKz pl) = false := by
      have h := dat.white_beyond inv
      change st.C.faceColour (st.S.left (st.S.left⁻¹ (st.mgKz pl))) = false at h
      simpa using h
    obtain ⟨G, hG, hzG⟩ : ∃ G ∈ pl.restW, st.mgKz pl ∈ G.ds := by
      have cover := inv.records.face_cover (st.mgKz pl)
      rw [List.flatten_append, List.flatten_append, List.mem_append, List.mem_append] at cover
      rcases cover with (h | h) | h
      · obtain ⟨L, hL, hzL⟩ := List.mem_flatten.mp h
        rw [(inv.records.blackCycle L hL).2 _ hzL] at col
        exact absurd col (by decide)
      · obtain ⟨L, hL, hzL⟩ := List.mem_flatten.mp h
        rw [dat.whites, List.map_cons] at hL
        rcases List.mem_cons.mp hL with hL | hL
        · exfalso
          have hzB : st.mgKz pl ∈ [pl.d, facePerm st.S pl.d] := by rw [hL] at hzL; exact hzL
          have nd := (dat.cycX inv).nodup
          simp only [List.nodup_cons, List.mem_cons, not_or] at nd
          rcases List.mem_cons.mp hzB with e | e
          · exact nd.1.2.1 e.symm
          · rw [List.mem_singleton] at e
            exact dat.xy_apart inv (z := st.mgKz pl)
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by rw [e]; exact List.mem_cons_self)
        · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hL
          exact ⟨G, hG, hzL⟩
      · exact absurd h hz
    obtain ⟨A, B, hsplit⟩ := List.append_of_mem hG
    have ndW : ((A ++ G :: B).flatMap (·.ds)).Nodup := by
      have h := (inv.face_parts).1
      rw [dat.whites, hsplit, ← List.flatMap_def, List.flatMap_cons] at h
      exact (List.nodup_append.mp h).2.1
    rw [List.flatMap_append, List.flatMap_cons] at ndW
    have hA : ∀ w ∈ A, st.mgKz pl ∉ w.ds := fun w hw h => (List.nodup_append.mp ndW).2.2 _
      (List.mem_flatMap.mpr ⟨w, hw, h⟩) _ (List.mem_append_left _ hzG) rfl
    have hB : ∀ w ∈ B, st.mgKz pl ∉ w.ds := fun w hw h => (List.nodup_append.mp (List.nodup_append.mp ndW).2.1).2.2
      _ hzG _ (List.mem_flatMap.mpr ⟨w, hw, h⟩) rfl
    have memA : ∀ w ∈ A, w ∈ pl.restW := fun w hw => by rw [hsplit]; exact List.mem_append_left _ hw
    have memB : ∀ w ∈ B, w ∈ pl.restW := fun w hw => by
      rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw)
    have hGL : G.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
      dat.rest_mem (List.mem_append_left _ (List.mem_map_of_mem hG))
    obtain ⟨A', B', h₁, h₂⟩ := dat.reading_beyond inv hGL hzG
    have hcomp : st.mgCompose pl Kt (itemLegs (st.deco.reading G.ds)) (itemLegs ((st.mgDeco pl).reading G.ds)) G.R
        ((itemLegs ((st.mgDeco pl).reading G.ds)).map ℓ) = sumVars (st.frame.ldim Kt) (stackSecond pl.ps)
          (fun ℓ₁ => pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse *
            G.R ((itemLegs (st.deco.reading G.ds)).map ℓ₁)) ℓ := by
      refine st.mgCompose_apply pl Kt _ _ _ ℓ (fun n hn => ?_) fun n hn => ?_
      · rw [h₁, itemLegs_append, itemLegs_append, itemLegs_map_inl] at hn
        rw [h₂, itemLegs_append, itemLegs_append, itemLegs_map_inl]
        rcases List.mem_append.mp hn with hn | hn
        · rcases List.mem_append.mp hn with hn | hn
          · exact .inr (List.mem_append_left _ (List.mem_append_left _ hn))
          · exact .inl hn
        · exact .inr (List.mem_append_right _ hn)
      · rw [h₂, itemLegs_append, itemLegs_append, itemLegs_map_inl]
        exact List.mem_append_left _ (List.mem_append_right _ hn)
    set RA : (ℕ → ℕ) → ℂ := fun ℓ₁ => (A.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ₁)).prod with hRA
    set RB : (ℕ → ℕ) → ℂ := fun ℓ₁ => (B.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ₁)).prod with hRB
    have hRW : ∀ ℓ₁, st.mgRW pl ℓ₁ = RA ℓ₁ * (G.R ((itemLegs (st.deco.reading G.ds)).map ℓ₁) * RB ℓ₁) := fun ℓ₁ => by
      unfold OState.mgRW
      rw [hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    have hregI : (st.frameD (move.cut st.C) (st.mgData Kt move)).regionProd ℓ = RA ℓ * (sumVars (st.frame.ldim Kt)
        (stackSecond pl.ps) (fun ℓ₁ => pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse *
          G.R ((itemLegs (st.deco.reading G.ds)).map ℓ₁)) ℓ * RB ℓ) := by
      rw [hreg, hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons, ite_eq_left hzG, hcomp]
      congr 1
      · exact congrArg List.prod (List.map_congr_left fun w hw => sameW w (memA w hw) (hA w hw))
      · congr 1
        exact congrArg List.prod (List.map_congr_left fun w hw => sameW w (memB w hw) (hB w hw))
    have houtI : (st.frameD (move.cut st.C) (st.mgData Kt move)).outerVal Kt κ ℓ = st.frame.outerVal Kt κ ℓ := by
      rw [hout, inv.mgOuterReading_same hz, hOV]
      unfold OState.mgOuterMap
      rw [ite_eq_right hz]
    rw [hregI, houtI]
    have e : (fun ℓ₁ => pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse * st.mgRd Kt pl κ ℓ₁) =
        fun ℓ₁ => (RA ℓ₁ * RB ℓ₁ * st.frame.outerVal Kt κ ℓ₁) *
          (pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse *
            G.R ((itemLegs (st.deco.reading G.ds)).map ℓ₁)) := funext fun ℓ₁ => by
      unfold OState.mgRd
      rw [hRW]
      ring
    have hc : ∀ ℓ₁, Visits (st.frame.ldim Kt) (stackSecond pl.ps) ℓ ℓ₁ →
        RA ℓ₁ * RB ℓ₁ * st.frame.outerVal Kt κ ℓ₁ = RA ℓ * RB ℓ * st.frame.outerVal Kt κ ℓ := fun ℓ₁ hv => by
      have hO := dat.outer_off_beyond inv κ ℓ ℓ₁ hv.2
      rw [hOV, hOV, hO.1, hO.2 hz]
      simp only [hRA, hRB]
      rw [congrArg List.prod (List.map_congr_left fun w hw => offW w (memA w hw) (hA w hw) ℓ₁ hv.2),
        congrArg List.prod (List.map_congr_left fun w hw => offW w (memB w hw) (hB w hw) ℓ₁ hv.2)]
    rw [e, sumVars_mul_off _ _ _ (fun ℓ₁ => RA ℓ₁ * RB ℓ₁ * st.frame.outerVal Kt κ ℓ₁) ℓ hc]
    ring

/-! ### The legs and the names -/

include inv dat in
/-- The legs of the state are a permutation of the other legs followed by the merged legs. -/
theorem MergeData.legs_perm : st.legs.Perm (st.mgOthers pl ++ pl.acd) := by
  obtain ⟨nd, -, sub⟩ := dat.acd_ok inv
  have hmem : ∀ n, n ∈ st.mgOthers pl ↔ n ∈ st.legs ∧ n ∉ pl.acd := fun n => by
    unfold OState.mgOthers
    simp only [List.mem_filter, decide_eq_true_eq]
  refine (List.perm_ext_iff_of_nodup inv.legs_nodup (List.nodup_append.mpr ⟨inv.legs_nodup.filter _, nd,
    fun x hx y hy e => ((hmem x).mp hx).2 (by rw [e]; exact hy)⟩)).mpr fun n => ?_
  constructor
  · intro h
    by_cases h' : n ∈ pl.acd
    · exact List.mem_append_right _ h'
    · exact List.mem_append_left _ ((hmem n).mpr ⟨h, h'⟩)
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact ((hmem n).mp h).1
    · exact sub n h

include inv dat move in
/-- After the merge, the legs are a permutation of the other legs followed by the kept legs. -/
theorem MergeData.legs'_perm :
    (st.frameD (move.cut st.C) (st.mgData Kt move)).legs.Perm (st.mgOthers pl ++ pl.a) := by
  obtain ⟨nd, -, sub⟩ := dat.acd_ok inv
  have nda : pl.a.Nodup := (List.nodup_append.mp nd).1
  have adisj := (dat.legs_apart inv).1
  have hmem : ∀ n, n ∈ st.mgOthers pl ↔ n ∈ st.legs ∧ n ∉ pl.acd := fun n => by
    unfold OState.mgOthers
    simp only [List.mem_filter, decide_eq_true_eq]
  have hmem' : ∀ n, n ∈ st.legs.filter (fun n => n ∉ stackFirst pl.ps ++ stackSecond pl.ps) ↔
      n ∈ st.legs ∧ n ∉ stackFirst pl.ps ++ stackSecond pl.ps := fun n => by
    simp only [List.mem_filter, decide_eq_true_eq]
  show (st.legs.filter fun n => n ∉ stackFirst pl.ps ++ stackSecond pl.ps).Perm _
  refine (List.perm_ext_iff_of_nodup (inv.legs_nodup.filter _) (List.nodup_append.mpr ⟨inv.legs_nodup.filter _,
    nda, fun x hx y hy e => ((hmem x).mp hx).2 (by rw [e]; exact List.mem_append_left _ hy)⟩)).mpr fun n => ?_
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := (hmem' n).mp h
    by_cases ha : n ∈ pl.a
    · exact List.mem_append_right _ ha
    · exact List.mem_append_left _ ((hmem n).mpr ⟨h₁, fun h'' => (List.mem_append.mp h'').elim ha h₂⟩)
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨h₁, h₂⟩ := (hmem n).mp h
      exact (hmem' n).mpr ⟨h₁, fun h'' => h₂ (List.mem_append_right _ h'')⟩
    · exact (hmem' n).mpr ⟨sub n (List.mem_append_left _ h), adisj n h⟩

include inv dat in
/-- The dropped legs of the merge are among the other legs. -/
theorem MergeData.b_others : ∀ m ∈ pl.b, m ∈ st.mgOthers pl := fun m hm => by
  unfold OState.mgOthers
  rw [List.mem_filter, decide_eq_true_eq]
  refine ⟨(dat.legsX_ok inv).2 m ?_, (dat.legs_apart inv).2.1 m hm⟩
  rw [OState.mgX_legs]
  exact List.mem_append_right _ (List.mem_append_right _ hm)

include inv dat in
/-- The corners are a permutation of the two merge corners followed by the remaining corners. -/
theorem MergeData.corners_perm : st.corners.Perm ([st.cname (st.mgKz pl), st.cname (st.mgKb pl)] ++
    ((st.corners.erase (st.cname (st.mgKz pl))).erase (st.cname (st.mgKb pl)))) := by
  have h₁ := inv.cname_mem_corners (dat.black_kz inv)
  have h₂ : st.cname (st.mgKb pl) ∈ st.corners.erase (st.cname (st.mgKz pl)) :=
    (List.mem_erase_of_ne (dat.names_ne inv).2.2.2.2.1.symm).mpr (inv.cname_mem_corners (dat.black_kb inv))
  exact (List.perm_cons_erase h₁).trans ((List.perm_cons_erase h₂).cons _)

include inv dat in
/-- The corner names of `d` and of its face successor remain after erasing the two merged corners. -/
theorem MergeData.names_mem : st.cname pl.d ∈ (st.corners.erase (st.cname (st.mgKz pl))).erase
      (st.cname (st.mgKb pl)) ∧
    st.cname (facePerm st.S pl.d) ∈ (st.corners.erase (st.cname (st.mgKz pl))).erase (st.cname (st.mgKb pl)) := by
  have names := dat.names_ne inv
  exact ⟨(List.mem_erase_of_ne names.2.2.1).mpr ((List.mem_erase_of_ne names.1).mpr
      (inv.cname_mem_corners (dat.black_d inv))),
    (List.mem_erase_of_ne names.2.2.2.2.2).mpr ((List.mem_erase_of_ne names.2.2.2.1.symm).mpr
      (inv.cname_mem_corners (dat.black_e inv)))⟩

/-- The letter indices of a named list read as a word are those of the word. -/
theorem dims_of_read {ltr : ℕ → Letter} {l : List ℕ} {w : Word} (h : l.map ltr = w) :
    l.map (fun m => (ltr m).1) = w.map Prod.fst := by
  rw [← h, List.map_map]
  rfl

end Step

/-! ### The merge as a step -/

section Merge

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} {pl : MergePlan D}

/-- **The merge of a white bigon as a step between frames** (Theorem 14.10, the end of (WB)): the frame of the state and
the frame after the merge at the original addresses. -/
def MergeData.step (inv : StateInv Kt letters decs PM st) (dat : MergeData st pl)
    (move : BigonAt st.S st.OuterP pl.d) :
    BigonMergeStep Kt pl.W (stackWord pl.ps) st.frame (st.frameD (move.cut st.C) (st.mgData Kt move)) where
  kz := st.cname (st.mgKz pl)
  kb := st.cname (st.mgKb pl)
  nx := st.cname pl.d
  ny := st.cname (facePerm st.S pl.d)
  a := pl.a
  b := pl.b
  c := stackFirst pl.ps
  d := stackSecond pl.ps
  others := st.mgOthers pl
  O := pl.O
  Ψ := st.mgPsi Kt pl
  X := st.mgXm Kt pl
  Y := st.mgYm Kt pl
  Rh := st.mgRh Kt pl
  Rd := st.mgRd Kt pl
  corners_perm := dat.corners_perm inv
  corners_nodup := inv.corners_nodup
  nx_mem := (dat.names_mem inv).1
  ny_mem := (dat.names_mem inv).2
  legs_perm := dat.legs_perm inv
  legs_nodup := inv.legs_nodup
  legs'_perm := dat.legs'_perm inv move
  ltr' := fun _ _ => rfl
  b_others := dat.b_others inv
  dims_a := (dims_of_read (dat.readX inv).1).trans (map_fst_dualWord _)
  dims_b := dims_of_read (dat.readX inv).2.1
  dims_c := (dims_of_read (stack_sides_read (dat.readX inv).2.2).1).trans (map_fst_dualWord _)
  dims_d := dims_of_read (stack_sides_read (dat.readX inv).2.2).2
  vert := dat.vert inv
  vert' := dat.vert' inv move
  host := dat.host inv
  host' := dat.host' inv move
  region := dat.region inv
  region' := dat.region' inv move
  off := dat.off inv
  Rd_off := dat.Rd_off inv

/-- **The value of the merge of a white bigon** (Theorem 14.10): the state after the merge has `q`
times the value, when the old map of the disk is natural for the passage of `L` and the passages of the dual letters
are the transposed passages. -/
theorem OState.value_mgNext (inv : StateInv Kt letters decs PM st) (dat : MergeData st pl)
    (move : BigonAt st.S st.OuterP pl.d) (hH : Kt.H.IsHadamard) (ML : MagicBlocks Kt.dim letters Kt.q (Kt.pass false))
    (mate : ∀ s : Bool, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (nat : IsNaturalMap Kt.dim Kt.q (Kt.pass false) pl.W (WordNode.dualWord (stackWord pl.ps)) pl.O) (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (st.mgNext Kt move).value Kt m₁ m₂ := by
  obtain ⟨hwf, -, -⟩ := inv.tree_ok _ dat.memX
  simp only [OState.mgX, CTree.WF, CForest.WF, wf_stackOn] at hwf
  have hV := onWord_stackWord hwf.2.2.2.1.1
  rw [OState.mgNext, OState.onCut_value _ _ _ Kt rfl rfl]
  exact (dat.step inv move).value_eq hH ML hwf.2.2.1 (fun x hx => mate false x (hV x hx)) nat m₁ m₂

end Merge

end SymPlGH.Decision.Even.Open
