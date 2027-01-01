module

public import SymPlGH.Decision.Even.Open.StateMerge
public import SymPlGH.Decision.Even.Open.StateVisitTree

/-!
# The white bigon before the merge

Theorem 14.10, on the open state: the facts of the data of a merge
(`MergeData`) that the merge reads. The disk `[d, φ d]` is a white face; `right (φ d) = left⁻¹ d`; the corners at `d`,
`φ d` and at the two deleted corners are black, those of the disk white (`MergeData.black_d`, …). The darts of `x`
after the deleted `P` start with the corner beyond its stem, those of `y` after the deleted `Q` with a white corner
(`MergeData.dsX_head`, `MergeData.dsY_ne`). The white corners of the disk read `a` and the first sides of the stack at
`x` and nothing at `y`, the corner beyond the stem starts with the second sides of the stack (`MergeData.seg_x₁`,
`MergeData.seg_y₁`, `MergeData.seg_beyond`), so the disk reads `a` then the first sides of the stack
(`MergeData.disk_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- A name splits two lists of items at the same place when the part before it in the first is made of legs and the
part before it in the second does not hold it. -/
theorem eq_of_inr_split {m : ℕ} : ∀ {A A' B B' : List Item}, (∀ x ∈ A, ∃ n, x = Sum.inl n) → Sum.inr m ∉ A' →
    A ++ Sum.inr m :: B = A' ++ Sum.inr m :: B' → A = A' ∧ B = B'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], x :: A', _, _, _, hm, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hm
  | x :: A, [], _, _, hA, _, h => by
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨n, hn⟩ := hA x List.mem_cons_self
      rw [hn] at h
      cases h.1
  | x :: A, y :: A', _, _, hA, hm, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨e₁, e₂⟩ := eq_of_inr_split (fun z hz => hA z (List.mem_cons_of_mem _ hz))
        (fun h' => hm (List.mem_cons_of_mem _ h')) h.2
      exact ⟨by rw [h.1, e₁], e₂⟩

variable {D : Type} [Fintype D] [DecidableEq D]

section Geo

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)

include dat in
/-- The vertex `x` of the merge is a vertex of the state. -/
theorem MergeData.memX : st.mgX pl ∈ st.verts := by rw [dat.verts]; exact List.mem_cons_self

include dat in
/-- The vertex `y` of the merge is a vertex of the state. -/
theorem MergeData.memY : st.mgY pl ∈ st.verts := by
  rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self

include dat in
/-- Every remaining vertex record is a vertex of the state. -/
theorem MergeData.memRest {v : VRec D} (hv : v ∈ pl.restV) : v ∈ st.verts := by
  rw [dat.verts]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)

include dat in
/-- The first black face of the merge is a black face. -/
theorem MergeData.mem_f₁ : st.S.right pl.d :: pl.Fx ∈ st.blacks := by rw [dat.blacks]; exact List.mem_cons_self

include dat in
/-- The second black face of the merge is a black face. -/
theorem MergeData.mem_f₂ : st.S.right (facePerm st.S pl.d) :: pl.Fy ∈ st.blacks := by
  rw [dat.blacks]; exact List.mem_cons_of_mem _ List.mem_cons_self

include dat in
/-- The white bigon of the merge is a white face. -/
theorem MergeData.memB : [pl.d, facePerm st.S pl.d] ∈ st.whites.map (·.ds) := by
  rw [dat.whites]; exact List.mem_cons_self

include inv dat in
/-- **The disk is a white face of two darts.** -/
theorem MergeData.disk_cycle : IsCycleList (facePerm st.S) [pl.d, facePerm st.S pl.d] ∧
    st.C.faceColour pl.d = false ∧ st.C.faceColour (facePerm st.S pl.d) = false := by
  obtain ⟨cyc, col⟩ := inv.records.whiteCycle _ dat.memB
  exact ⟨cyc, col _ List.mem_cons_self, col _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

include inv dat in
/-- The face walk takes `φ d` back to `d`. -/
theorem MergeData.phi_phi : facePerm st.S (facePerm st.S pl.d) = pl.d := by
  have h := (dat.disk_cycle inv).1.2.2 1 (by simp)
  simpa using h

include inv dat in
/-- **The mate of `φ d` is the dart before `d` at `x`.** -/
theorem MergeData.right_phi : st.S.right (facePerm st.S pl.d) = st.S.left⁻¹ pl.d := by
  have h := dat.phi_phi inv
  change st.S.left (st.S.right (facePerm st.S pl.d)) = pl.d at h
  rw [Equiv.Perm.eq_inv_iff_eq]
  exact h

include inv dat in
/-- The record of `x` is a cycle of `left⁻¹` from `d`. -/
theorem MergeData.cycX : IsCycleList st.S.left⁻¹ (pl.d :: st.S.left⁻¹ pl.d :: st.mgKz pl :: pl.dsX) :=
  inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.memX, rfl⟩)

include inv dat in
/-- The record of `y` is a cycle of `left⁻¹` from `φ d`. -/
theorem MergeData.cycY :
    IsCycleList st.S.left⁻¹ (facePerm st.S pl.d :: st.S.right pl.d :: st.mgKb pl :: pl.dsY) :=
  inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.memY, rfl⟩)

include inv dat in
/-- The merge dart is black. -/
theorem MergeData.black_d : st.black pl.d = true := inv.root_black dat.memX

include inv dat in
/-- The face successor of the merge dart is black. -/
theorem MergeData.black_e : st.black (facePerm st.S pl.d) = true := inv.root_black dat.memY

include inv dat in
/-- The darts at `x` alternate in colour. -/
theorem MergeData.alt_x : AltDarts st.black (st.S.left⁻¹ pl.d :: st.mgKz pl :: pl.dsX) := inv.alt_darts dat.memX

include inv dat in
/-- The darts at `y` alternate in colour. -/
theorem MergeData.alt_y : AltDarts st.black (st.S.right pl.d :: st.mgKb pl :: pl.dsY) := inv.alt_darts dat.memY

include inv dat in
/-- The inverse left neighbour of the merge dart is white. -/
theorem MergeData.white_x₁ : st.black (st.S.left⁻¹ pl.d) = false := (dat.alt_x inv).1

include inv dat in
/-- The corner dart `kz` is black. -/
theorem MergeData.black_kz : st.black (st.mgKz pl) = true := (dat.alt_x inv).2.1

include inv dat in
/-- The pair of `d` is white. -/
theorem MergeData.white_y₁ : st.black (st.S.right pl.d) = false := (dat.alt_y inv).1

include inv dat in
/-- The corner dart `kb` is black. -/
theorem MergeData.black_kb : st.black (st.mgKb pl) = true := (dat.alt_y inv).2.1

include inv dat in
/-- **The darts of `x` after the deleted `P` start with the white corner beyond its stem.** -/
theorem MergeData.dsX_head : ∃ rest, pl.dsX = st.mgBeyond pl :: rest := by
  have halt := (dat.alt_x inv).2.2
  have hstep := inv.step_chain dat.memX
  cases h : pl.dsX with
  | nil => rw [h] at halt; exact absurd halt id
  | cons w rest =>
      refine ⟨rest, ?_⟩
      have h' : StepChain (⇑st.S.left⁻¹) (pl.d :: st.S.left⁻¹ pl.d :: st.mgKz pl :: w :: rest) := by
        have := hstep
        unfold OState.mgX at this
        rw [h] at this
        exact this
      rw [h'.2.2.1.symm]
      rfl

include inv in
/-- A white corner holds no corner name. -/
theorem StateInv.seg_no_name {e : D} (he : st.black e = false) {x : D} (hx : st.black x = true) :
    Sum.inr (st.cname x) ∉ st.seg e := by
  intro h
  rcases inv.seg_items e he _ h with ⟨n, hn⟩ | h1 | h1
  · cases hn
  · exact (inv.cname_mark x hx).1 (Sum.inr.inj h1)
  · exact (inv.cname_mark x hx).2 (Sum.inr.inj h1)

include inv dat in
/-- **The tree of `x` read by its corners**, split at the deleted `P`. -/
theorem MergeData.split_x : st.seg (st.S.left⁻¹ pl.d) = (pl.a ++ stackFirst pl.ps).map Sum.inl ∧
    (stackSecond pl.ps).map Sum.inl ++ (pl.Tr.items ++ pl.b.map Sum.inl) =
      (pl.dsX.map st.cornerItems).flatten := by
  have h := inv.items _ dat.memX
  have hc₁ : st.cornerItems (st.S.left⁻¹ pl.d) = st.seg (st.S.left⁻¹ pl.d) := by
    unfold OState.cornerItems
    rw [ite_eq_right (by rw [dat.white_x₁ inv]; decide)]
  have hc₂ : st.cornerItems (st.mgKz pl) = [Sum.inr (st.cname (st.mgKz pl))] := by
    unfold OState.cornerItems
    rw [ite_eq_left (dat.black_kz inv)]
  simp only [OState.mgX, List.map_cons, List.flatten_cons, hc₁, hc₂] at h
  simp only [CTree.items, CForest.items, items_stackOn, stackA_eq, stackB_eq] at h
  have hA : ∀ x ∈ (pl.a.map Sum.inl ++ (stackFirst pl.ps).map Sum.inl : List Item), ∃ n, x = Sum.inl n := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx <;>
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact ⟨n, rfl⟩
  have hm := inv.seg_no_name (dat.white_x₁ inv) (dat.black_kz inv)
  have h' : (pl.a.map Sum.inl ++ (stackFirst pl.ps).map Sum.inl) ++ Sum.inr (st.cname (st.mgKz pl)) ::
      ((stackSecond pl.ps).map Sum.inl ++ (pl.Tr.items ++ pl.b.map Sum.inl)) =
      st.seg (st.S.left⁻¹ pl.d) ++ Sum.inr (st.cname (st.mgKz pl)) :: (pl.dsX.map st.cornerItems).flatten := by
    simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using h
  obtain ⟨e₁, e₂⟩ := eq_of_inr_split hA hm h'
  exact ⟨by rw [← e₁, List.map_append], e₂⟩

include inv dat in
/-- **The tree of `y` read by its corners**: the white corner of the disk at `y` is empty. -/
theorem MergeData.split_y : st.seg (st.S.right pl.d) = [] ∧ pl.Ty.items = (pl.dsY.map st.cornerItems).flatten := by
  have h := inv.items _ dat.memY
  have hc₁ : st.cornerItems (st.S.right pl.d) = st.seg (st.S.right pl.d) := by
    unfold OState.cornerItems
    rw [ite_eq_right (by rw [dat.white_y₁ inv]; decide)]
  have hc₂ : st.cornerItems (st.mgKb pl) = [Sum.inr (st.cname (st.mgKb pl))] := by
    unfold OState.cornerItems
    rw [ite_eq_left (dat.black_kb inv)]
  simp only [OState.mgY, List.map_cons, List.flatten_cons, hc₁, hc₂] at h
  simp only [CTree.items, CForest.items] at h
  have hm := inv.seg_no_name (dat.white_y₁ inv) (dat.black_kb inv)
  have h' : ([] : List Item) ++ Sum.inr (st.cname (st.mgKb pl)) :: pl.Ty.items =
      st.seg (st.S.right pl.d) ++ Sum.inr (st.cname (st.mgKb pl)) :: (pl.dsY.map st.cornerItems).flatten := by
    simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using h
  obtain ⟨e₁, e₂⟩ := eq_of_inr_split (fun x hx => absurd hx List.not_mem_nil) hm h'
  exact ⟨e₁.symm, e₂⟩

include inv dat in
/-- **The white corner beyond the stem starts with the second sides of the stack.** -/
theorem MergeData.seg_beyond : ∃ S, st.seg (st.mgBeyond pl) = (stackSecond pl.ps).map Sum.inl ++ S := by
  obtain ⟨rest, hrest⟩ := dat.dsX_head inv
  have h := (dat.split_x inv).2
  have halt := (dat.alt_x inv).2.2
  rw [hrest] at h halt
  have hc : st.cornerItems (st.mgBeyond pl) = st.seg (st.mgBeyond pl) := by
    unfold OState.cornerItems
    have hw : st.black (st.mgBeyond pl) = false := by
      cases rest with
      | nil => exact halt
      | cons _ _ => exact halt.1
    rw [ite_eq_right (by rw [hw]; decide)]
  rw [List.map_cons, List.flatten_cons, hc] at h
  refine legs_prefix h (fun x hx => by obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact ⟨n, rfl⟩) ?_
  cases rest with
  | nil => exact .inl rfl
  | cons b' rest' =>
      refine .inr ⟨(rest'.map st.cornerItems).flatten, st.cname b', ?_⟩
      have hb : st.black b' = true := halt.2.1
      simp only [List.map_cons, List.flatten_cons]
      unfold OState.cornerItems
      rw [ite_eq_left hb]
      rfl

include inv dat in
/-- **The disk reads the first side of the root strip of `x`, then the first sides of the stack.** -/
theorem MergeData.disk_reading :
    st.deco.reading [pl.d, facePerm st.S pl.d] = (pl.a ++ stackFirst pl.ps).map Sum.inl := by
  have hf₁ : st.deco.fringeLegs (st.S.right pl.d) = [] := by
    show (st.fringes (st.S.right pl.d)).flatMap _ = []
    rw [dat.fringe₁]; rfl
  have hf₂ : st.deco.fringeLegs (st.S.right (facePerm st.S pl.d)) = [] := by
    show (st.fringes (st.S.right (facePerm st.S pl.d))).flatMap _ = []
    rw [dat.fringe₂]; rfl
  show st.deco.chain (facePerm st.S pl.d) [pl.d, facePerm st.S pl.d] = _
  simp only [Deco.chain, Deco.entry, List.nil_append]
  change (st.deco.fringeLegs (st.S.right (facePerm st.S pl.d))).map Sum.inl ++ st.seg (st.S.right pl.d) ++
    ((st.deco.fringeLegs (st.S.right pl.d)).map Sum.inl ++ st.seg (st.S.right (facePerm st.S pl.d))) = _
  rw [hf₁, hf₂, (dat.split_y inv).1, dat.right_phi inv, (dat.split_x inv).1]
  rfl

include inv dat in
/-- The darts of the records of `x`, `y` and the other records are distinct. -/
theorem MergeData.darts_nodup : ((pl.d :: st.S.left⁻¹ pl.d :: st.mgKz pl :: pl.dsX) ++
    ((facePerm st.S pl.d :: st.S.right pl.d :: st.mgKb pl :: pl.dsY) ++
      pl.restV.flatMap fun v => v.root :: v.ds)).Nodup := by
  have h := inv.records.vertNodup
  rw [List.flatMap_map, dat.verts] at h
  simpa only [List.flatMap_cons, OState.mgX, OState.mgY] using h

include inv dat in
/-- A dart of `x` is no dart of `y`. -/
theorem MergeData.xy_apart {z : D} (hx : z ∈ pl.d :: st.S.left⁻¹ pl.d :: st.mgKz pl :: pl.dsX)
    (hy : z ∈ facePerm st.S pl.d :: st.S.right pl.d :: st.mgKb pl :: pl.dsY) : False :=
  (List.nodup_append.mp (dat.darts_nodup inv)).2.2 z hx z (List.mem_append_left _ hy) rfl

include inv dat in
/-- A dart of `x` or `y` is no dart of another record. -/
theorem MergeData.rest_apart {z : D}
    (hz : z ∈ (pl.d :: st.S.left⁻¹ pl.d :: st.mgKz pl :: pl.dsX) ++
      (facePerm st.S pl.d :: st.S.right pl.d :: st.mgKb pl :: pl.dsY))
    (hr : z ∈ pl.restV.flatMap fun v => v.root :: v.ds) : False := by
  have h := dat.darts_nodup inv
  rw [← List.append_assoc] at h
  exact (List.nodup_append.mp h).2.2 z hz z hr rfl

include inv dat in
/-- **The four names of the corners around the disk are distinct.** -/
theorem MergeData.names_ne : st.cname pl.d ≠ st.cname (st.mgKz pl) ∧
    st.cname pl.d ≠ st.cname (facePerm st.S pl.d) ∧ st.cname pl.d ≠ st.cname (st.mgKb pl) ∧
    st.cname (st.mgKz pl) ≠ st.cname (facePerm st.S pl.d) ∧ st.cname (st.mgKz pl) ≠ st.cname (st.mgKb pl) ∧
    st.cname (facePerm st.S pl.d) ≠ st.cname (st.mgKb pl) := by
  have ndX := (dat.cycX inv).nodup
  have ndY := (dat.cycY inv).nodup
  have b₁ := dat.black_d inv
  have b₂ := dat.black_kz inv
  have b₃ := dat.black_e inv
  have b₄ := dat.black_kb inv
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := inv.cname_inj _ _ b₁ b₂ e
    simp only [List.nodup_cons, List.mem_cons, not_or] at ndX
    exact ndX.1.2.1 this
  · have h := inv.cname_inj _ _ b₁ b₃ e
    exact dat.xy_apart inv (z := facePerm st.S pl.d) (by rw [← h]; exact List.mem_cons_self) List.mem_cons_self
  · have h := inv.cname_inj _ _ b₁ b₄ e
    exact dat.xy_apart inv (z := st.mgKb pl) (by rw [← h]; exact List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · have h := inv.cname_inj _ _ b₂ b₃ e
    exact dat.xy_apart inv (z := facePerm st.S pl.d)
      (by rw [← h]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
  · have h := inv.cname_inj _ _ b₂ b₄ e
    exact dat.xy_apart inv (z := st.mgKb pl)
      (by rw [← h]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · have := inv.cname_inj _ _ b₃ b₄ e
    simp only [List.nodup_cons, List.mem_cons, not_or] at ndY
    exact ndY.1.2.1 this

include inv dat in
/-- The darts of `y` lie on the shore `R`. -/
theorem MergeData.shoreY {z : D} (hz : z ∈ st.S.right pl.d :: st.mgKb pl :: pl.dsY) : st.C.shore z = true := by
  have h := inv.shore_of_mem dat.memY hz
  have h' := inv.shore_of_mem dat.memY (List.mem_cons_self (a := st.S.right pl.d))
  rw [h, ← h', st.C.shoreAcrossEdge, dat.shoreX]
  rfl

include inv dat in
/-- The darts of `x` after its root lie on the shore `L`. -/
theorem MergeData.shore_x' {z : D} (hz : z ∈ st.S.left⁻¹ pl.d :: st.mgKz pl :: pl.dsX) : st.C.shore z = false := by
  rw [inv.shore_of_mem dat.memX hz]
  exact dat.shoreX

omit [Fintype D] [DecidableEq D] in
/-- The face walk moves `x` to `y` exactly when `right x = left⁻¹ y`. -/
theorem facePerm_eq_iff {S : PermutationSystem D} (hr : Function.Involutive S.right) {x y : D} :
    facePerm S x = y ↔ x = S.right (S.left⁻¹ y) := by
  constructor
  · intro h
    rw [← h]
    show x = S.right (S.left⁻¹ (S.left (S.right x)))
    rw [show S.left⁻¹ (S.left (S.right x)) = S.right x by simp, hr]
  · rintro rfl
    show S.left (S.right (S.right (S.left⁻¹ y))) = y
    rw [hr]
    simp

include inv dat in
/-- **`F₁` ends with the edge whose corner is the deleted `Q`.** -/
theorem MergeData.shape_f₁ : ∃ Fx', pl.Fx = Fx' ++ [st.S.right (st.mgKb pl)] := by
  have cyc := (inv.records.blackCycle _ dat.mem_f₁).1
  have h := cyc.apply_getLast
  rw [facePerm_eq_iff st.C.pairInvolutive] at h
  cases hF : pl.Fx with
  | nil =>
      exfalso
      simp only [hF, List.getLast_singleton] at h
      have hd : pl.d = st.mgKb pl := by
        have := congrArg st.S.right h
        rw [st.C.pairInvolutive, st.C.pairInvolutive] at this
        exact this
      exact dat.xy_apart inv (z := pl.d) List.mem_cons_self
        (by rw [hd]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | cons f fs =>
      obtain ⟨Fx', g, hg, -, hgl⟩ := exists_last (List.cons_ne_nil f fs)
      refine ⟨Fx', ?_⟩
      rw [hg]
      have hl : (st.S.right pl.d :: f :: fs).getLast (List.cons_ne_nil _ _) = g := by
        rw [List.getLast_cons (List.cons_ne_nil _ _), hgl]
      simp only [hF] at h
      rw [hl] at h
      rw [h]
      rfl

include inv dat in
/-- **`F₂` ends with the edge whose corner is the deleted `P`.** -/
theorem MergeData.shape_f₂ : ∃ Fy', pl.Fy = Fy' ++ [st.S.right (st.mgKz pl)] := by
  have cyc := (inv.records.blackCycle _ dat.mem_f₂).1
  have h := cyc.apply_getLast
  rw [facePerm_eq_iff st.C.pairInvolutive] at h
  have e : st.S.right (st.S.left⁻¹ (st.S.right (facePerm st.S pl.d))) = st.S.right (st.mgKz pl) := by
    rw [dat.right_phi inv]; rfl
  rw [e] at h
  cases hF : pl.Fy with
  | nil =>
      exfalso
      simp only [hF, List.getLast_singleton] at h
      have hd : facePerm st.S pl.d = st.mgKz pl := by
        have := congrArg st.S.right h
        rw [st.C.pairInvolutive, st.C.pairInvolutive] at this
        exact this
      exact dat.xy_apart inv (z := st.mgKz pl) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by rw [← hd]; exact List.mem_cons_self)
  | cons f fs =>
      obtain ⟨Fy', g, hg, -, hgl⟩ := exists_last (List.cons_ne_nil f fs)
      refine ⟨Fy', ?_⟩
      rw [hg]
      have hl : (st.S.right (facePerm st.S pl.d) :: f :: fs).getLast (List.cons_ne_nil _ _) = g := by
        rw [List.getLast_cons (List.cons_ne_nil _ _), hgl]
      simp only [hF] at h
      rw [hl] at h
      rw [h]

/-- The legs of the stack on the stem of a leaf: its first sides, then its second sides. -/
theorem legs_stackOn_leaf (k : ℕ) : ∀ ps : StripStack, (stackOn ps (.leaf k)).legs = stackFirst ps ++ stackSecond ps
  | [] => rfl
  | x :: ps => by
      simp only [stackOn, CTree.legs, legs_stackOn_leaf k ps, stackFirst_cons, stackSecond_cons, List.append_assoc]

/-- The legs of the tree of `x`. -/
theorem OState.mgX_legs (st : OState D) (pl : MergePlan D) : (st.mgX pl).tree.legs =
    pl.a ++ (((stackFirst pl.ps ++ stackSecond pl.ps) ++ pl.Tr.legs) ++ pl.b) := by
  simp only [OState.mgX, CTree.legs, CForest.legs, legs_stackOn_leaf]

include inv dat in
/-- The legs of the tree of `x` are distinct legs of the state. -/
theorem MergeData.legsX_ok : (st.mgX pl).tree.legs.Nodup ∧ ∀ n ∈ (st.mgX pl).tree.legs, n ∈ st.legs := by
  refine ⟨?_, inv.tree_legs dat.memX⟩
  have nd : st.objLegs.Nodup := inv.legs_obj.nodup_iff.mpr inv.legs_nodup
  unfold OState.objLegs at nd
  rw [dat.verts, List.flatMap_cons] at nd
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).1).1

end Geo

/-! ### The surviving darts -/

section Cut

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv in
/-- The faces of the state hold each dart once. -/
theorem StateInv.face_eq {L L' : List D}
    (hL : L ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hL' : L' ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces) {z : D} (hz : z ∈ L) (hz' : z ∈ L') :
    L = L' :=
  eq_of_mem_of_flatten_nodup inv.records.faceNodup hL hL' hz hz'

include inv dat move in
/-- **A dart of a face other than the disk, `F₁` and `F₂` survives.** -/
theorem MergeData.surv_face {L : List D} (hL : L ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces)
    (h₁ : L ≠ st.S.right pl.d :: pl.Fx) (h₂ : L ≠ st.S.right (facePerm st.S pl.d) :: pl.Fy)
    (hB : L ≠ [pl.d, facePerm st.S pl.d]) {z : D} (hz : z ∈ L) : ∃ e, (move.cut st.C).flag e = z := by
  have mB : [pl.d, facePerm st.S pl.d] ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_append_right _ dat.memB)
  have m₁ : st.S.right pl.d :: pl.Fx ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_append_left _ dat.mem_f₁)
  have m₂ : st.S.right (facePerm st.S pl.d) :: pl.Fy ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_append_left _ dat.mem_f₂)
  refine (move.cut_flag_iff st.C z).mpr ⟨fun e => hB ?_, fun e => hB ?_, fun e => h₁ ?_, fun e => h₂ ?_⟩
  · exact inv.face_eq hL mB hz (by rw [e]; exact List.mem_cons_self)
  · exact inv.face_eq hL mB hz (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  · exact inv.face_eq hL m₁ hz (by rw [e]; exact List.mem_cons_self)
  · exact inv.face_eq hL m₂ hz (by rw [e]; exact List.mem_cons_self)

include inv in
/-- The three families of faces hold each dart once, and are apart. -/
theorem StateInv.face_parts : (st.whites.map (·.ds)).flatten.Nodup ∧
    (∀ z ∈ st.blacks.flatten, z ∉ (st.whites.map (·.ds)).flatten) ∧
    (∀ z ∈ st.blacks.flatten, z ∉ (facePieces st.pieces).flatten) ∧
    ∀ z ∈ (st.whites.map (·.ds)).flatten, z ∉ (facePieces st.pieces).flatten := by
  have h := inv.records.faceNodup
  rw [List.flatten_append, List.flatten_append] at h
  obtain ⟨h₁, -, h₃⟩ := List.nodup_append.mp h
  obtain ⟨-, h₂, h₄⟩ := List.nodup_append.mp h₁
  refine ⟨h₂, fun z hz hz' => h₄ z hz z hz' rfl, fun z hz hz' => h₃ z (List.mem_append_left _ hz) z hz' rfl,
    fun z hz hz' => h₃ z (List.mem_append_right _ hz) z hz' rfl⟩

include inv dat move in
/-- The darts of `x` after the disk survive. -/
theorem MergeData.surv_x {z : D} (hz : z ∈ st.mgKz pl :: pl.dsX) : ∃ e, (move.cut st.C).flag e = z := by
  have nd := (dat.cycX inv).nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  have hxz : z ∈ pl.d :: st.S.left⁻¹ pl.d :: st.mgKz pl :: pl.dsX :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
  refine (move.cut_flag_iff st.C z).mpr ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e] at hz
    rcases List.mem_cons.mp hz with h | h
    · exact nd.1.2.1 h
    · exact nd.1.2.2 h
  · exact dat.xy_apart inv hxz (by rw [e]; exact List.mem_cons_self)
  · exact dat.xy_apart inv hxz (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [e, dat.right_phi inv] at hz
    rcases List.mem_cons.mp hz with h | h
    · exact nd.2.1.1 h
    · exact nd.2.1.2 h

include inv dat move in
/-- The darts of `y` after the disk survive. -/
theorem MergeData.surv_y {z : D} (hz : z ∈ st.mgKb pl :: pl.dsY) : ∃ e, (move.cut st.C).flag e = z := by
  have nd := (dat.cycY inv).nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  have hyz : z ∈ facePerm st.S pl.d :: st.S.right pl.d :: st.mgKb pl :: pl.dsY :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
  refine (move.cut_flag_iff st.C z).mpr ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact dat.xy_apart inv (by rw [e]; exact List.mem_cons_self) hyz
  · rw [e] at hz
    rcases List.mem_cons.mp hz with h | h
    · exact nd.1.2.1 h
    · exact nd.1.2.2 h
  · rw [e] at hz
    rcases List.mem_cons.mp hz with h | h
    · exact nd.2.1.1 h
    · exact nd.2.1.2 h
  · rw [dat.right_phi inv] at e
    exact dat.xy_apart inv (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self) hyz

include inv dat move in
/-- The darts of the other records survive. -/
theorem MergeData.surv_rest {v : VRec D} (hv : v ∈ pl.restV) {z : D} (hz : z ∈ v.root :: v.ds) :
    ∃ e, (move.cut st.C).flag e = z := by
  have hr : z ∈ pl.restV.flatMap fun v => v.root :: v.ds := List.mem_flatMap.mpr ⟨v, hv, hz⟩
  refine (move.cut_flag_iff st.C z).mpr ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact dat.rest_apart inv (List.mem_append_left _ (by rw [e]; exact List.mem_cons_self)) hr
  · exact dat.rest_apart inv (List.mem_append_right _ (by rw [e]; exact List.mem_cons_self)) hr
  · exact dat.rest_apart inv
      (List.mem_append_right _ (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)) hr
  · rw [dat.right_phi inv] at e
    exact dat.rest_apart inv
      (List.mem_append_left _ (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)) hr

include inv dat in
/-- `F₁` and `F₂` are distinct, and distinct from the other black faces. -/
theorem MergeData.blacks_apart : st.S.right pl.d :: pl.Fx ≠ st.S.right (facePerm st.S pl.d) :: pl.Fy ∧
    st.S.right pl.d :: pl.Fx ∉ pl.restB ∧ st.S.right (facePerm st.S pl.d) :: pl.Fy ∉ pl.restB := by
  have nd := inv.blacks_unique.1
  rw [dat.blacks] at nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  exact ⟨nd.1.1, nd.1.2, nd.2.1⟩

end Cut

end SymPlGH.Decision.Even.Open
