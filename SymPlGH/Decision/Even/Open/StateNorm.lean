module

public import SymPlGH.Decision.Even.Open.StateCut

/-!
# Normalising the records of a state

Theorem 42.1 and Section 14: the records of a state list its vertices and faces in no
particular order and from no particular dart; a move reads them in the order of its identity. Reordering the
records, and listing a face from another dart, keep the value and the invariant of the state
(`OState.value_withRecords`, `StateInv.withRecords`):

* a black face listed from another dart has the same host trace (the trace is cyclic);
* a white face `L₁ ++ L₂` listed as `L₂ ++ L₁` reads the two blocks of its reading in the other order
  (`Deco.reading_append`, `Deco.reading_swap`); its region map is read through the exchange of the two blocks of legs
  (`WRec.rotate`), which keeps it a plane map (the rotation of plane maps).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source

variable {D : Type}

namespace Deco

variable (dc : Deco D)

/-- The entries of the darts `L₂` in the reading of the face listed as `L₁ ++ L₂`. -/
def headBlock (L₁ L₂ : List D) : List Item :=
  match (L₁ ++ L₂).getLast? with
  | none => []
  | some g => dc.chain (L₁.getLast?.getD g) L₂

/-- The entries of the darts `L₁` in the reading of the face listed as `L₁ ++ L₂`. -/
def tailBlock (L₁ L₂ : List D) : List Item :=
  match (L₁ ++ L₂).getLast? with
  | none => []
  | some g => dc.chain g L₁

/-- **The reading of a face listed as `L₁ ++ L₂`**: the entries of `L₂`, then those of `L₁`. -/
theorem reading_append (L₁ L₂ : List D) : dc.reading (L₁ ++ L₂) = dc.headBlock L₁ L₂ ++ dc.tailBlock L₁ L₂ := by
  unfold reading headBlock tailBlock
  cases (L₁ ++ L₂).getLast? with
  | none => rfl
  | some g => exact dc.chain_append g L₁ L₂

/-- **The same face listed as `L₂ ++ L₁`** reads the two blocks in the other order. -/
theorem reading_swap (L₁ L₂ : List D) : dc.reading (L₂ ++ L₁) = dc.tailBlock L₁ L₂ ++ dc.headBlock L₁ L₂ := by
  rcases L₁.eq_nil_or_concat with rfl | ⟨L₁', g₁, rfl⟩
  · simp only [List.append_nil, List.nil_append, tailBlock, headBlock, reading, List.getLast?_nil,
      Option.getD_none]
    cases L₂.getLast? <;> rfl
  rw [List.concat_eq_append]
  rcases L₂.eq_nil_or_concat with rfl | ⟨L₂', g₂, rfl⟩
  · simp only [List.append_nil, List.nil_append, tailBlock, headBlock, reading]
    rw [List.getLast?_concat]
    dsimp only
    rw [chain_nil, List.append_nil]
  rw [List.concat_eq_append]
  have e₁ : (L₂' ++ [g₂] ++ (L₁' ++ [g₁])).getLast? = some g₁ := by
    rw [← List.append_assoc, List.getLast?_concat]
  have e₂ : (L₁' ++ [g₁] ++ (L₂' ++ [g₂])).getLast? = some g₂ := by
    rw [← List.append_assoc, List.getLast?_concat]
  unfold reading tailBlock headBlock
  rw [e₁, e₂]
  dsimp only
  rw [dc.chain_append g₁ (L₂' ++ [g₂]) (L₁' ++ [g₁]), List.getLast?_concat, List.getLast?_concat]
  rfl

end Deco

/-- **A white face listed from its dart number `k`**: the darts `drop k ++ take k`, the region map read through the
exchange of the two blocks of legs of the reading. -/
def WRec.rotate (dc : Deco D) (w : WRec D) (k : ℕ) : WRec D :=
  ⟨w.ds.drop k ++ w.ds.take k, fun l =>
    w.R (l.drop (itemLegs (dc.tailBlock (w.ds.take k) (w.ds.drop k))).length ++
      l.take (itemLegs (dc.tailBlock (w.ds.take k) (w.ds.drop k))).length)⟩

/-- Rotating a white record rotates its darts. -/
theorem WRec.rotate_ds_eq (dc : Deco D) (w : WRec D) (k : ℕ) :
    ∃ j, (w.rotate dc k).ds = w.ds.rotate j := by
  by_cases hk : k ≤ w.ds.length
  · exact ⟨k, (List.rotate_eq_drop_append_take hk).symm⟩
  · refine ⟨0, ?_⟩
    have : w.ds.length ≤ k := by omega
    simp only [WRec.rotate, List.drop_eq_nil_of_le this, List.take_of_length_le this, List.nil_append,
      List.rotate_zero]

/-- Rotating a white face record permutes its darts. -/
theorem WRec.rotate_ds_perm (dc : Deco D) (w : WRec D) (k : ℕ) : (w.rotate dc k).ds.Perm w.ds := by
  obtain ⟨j, e⟩ := w.rotate_ds_eq dc k
  rw [e]
  exact List.rotate_perm _ _

/-- **The reading of a rotated white face** exchanges the two blocks of the old reading. -/
theorem WRec.reading_rotate (dc : Deco D) (w : WRec D) (k : ℕ) :
    dc.reading w.ds = dc.headBlock (w.ds.take k) (w.ds.drop k) ++ dc.tailBlock (w.ds.take k) (w.ds.drop k) ∧
      dc.reading (w.rotate dc k).ds =
        dc.tailBlock (w.ds.take k) (w.ds.drop k) ++ dc.headBlock (w.ds.take k) (w.ds.drop k) := by
  refine ⟨?_, dc.reading_swap _ _⟩
  conv_lhs => rw [← List.take_append_drop k w.ds]
  exact dc.reading_append _ _

/-- **The region map of a rotated white face reads the old map on the rotated legs.** -/
theorem WRec.rotate_region (dc : Deco D) (w : WRec D) (k : ℕ) (ℓ : ℕ → ℕ) :
    (w.rotate dc k).R ((itemLegs (dc.reading (w.rotate dc k).ds)).map ℓ) =
      w.R ((itemLegs (dc.reading w.ds)).map ℓ) := by
  obtain ⟨e₁, e₂⟩ := w.reading_rotate dc k
  rw [e₂, e₁]
  simp only [WRec.rotate, itemLegs_append, List.map_append]
  have hl : ((itemLegs (dc.tailBlock (w.ds.take k) (w.ds.drop k))).map ℓ).length =
      (itemLegs (dc.tailBlock (w.ds.take k) (w.ds.drop k))).length := List.length_map _
  rw [← hl, List.drop_left, List.take_left]

/-- **The rotated white face keeps a plane region map.** -/
theorem WRec.rotate_mem {Kt : OpenKit} (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (ltr : ℕ → Letter)
    (dc : Deco D) (w : WRec D) (k : ℕ) (h : PM.mem ((itemLegs (dc.reading w.ds)).map ltr) w.R) :
    PM.mem ((itemLegs (dc.reading (w.rotate dc k).ds)).map ltr) (w.rotate dc k).R := by
  obtain ⟨e₁, e₂⟩ := w.reading_rotate dc k
  rw [e₁, itemLegs_append, List.map_append] at h
  rw [e₂, itemLegs_append, List.map_append]
  have rot := PM.rot h
  simp only [List.length_map] at rot
  exact rot

/-- If `f x` is a permutation of `g x` for each `x`, the flattened images are permutations of each
    other. -/
theorem flatten_map_perm_of_forall {α : Type} {l : List α} {f g : α → List D}
    (h : ∀ x ∈ l, (f x).Perm (g x)) : (l.map f).flatten.Perm (l.map g).flatten := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (h x List.mem_cons_self).append (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

variable [Fintype D] [DecidableEq D]

namespace OState

/-- The state with other records of the vertices, the black faces and the inner white faces. -/
def withRecords (st : OState D) (verts : List (VRec D)) (blacks : List (List D)) (whites : List (WRec D)) :
    OState D :=
  { st with verts := verts, blacks := blacks, whites := whites }

variable (st : OState D)

/-- **Normalised records keep the value**: the vertex records reordered, the black faces reordered and listed from
other darts, the white faces reordered and listed from other darts with their region maps read accordingly. -/
theorem value_withRecords (Kt : OpenKit) {verts : List (VRec D)} {blacks : List (List D)} {whites : List (WRec D)}
    (hv : verts.Perm st.verts) (kb : List D → ℕ) (hb : blacks.Perm (st.blacks.map fun L => L.rotate (kb L)))
    (kw : WRec D → ℕ) (hw : whites.Perm (st.whites.map fun w => w.rotate st.deco (kw w))) (m₁ m₂ : ℕ) :
    (st.withRecords verts blacks whites).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  have integrand : ∀ κ ℓ, (st.withRecords verts blacks whites).frame.integrand Kt κ ℓ = st.frame.integrand Kt κ ℓ := by
    intro κ ℓ
    have lhs : (st.withRecords verts blacks whites).frame.integrand Kt κ ℓ =
        (verts.map fun v => st.deco.vertexVal Kt v κ ℓ).prod *
          (blacks.map fun ds => Matrix.trace (st.deco.hostWord Kt ds κ ℓ)).prod *
          (whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod * st.frame.outerVal Kt κ ℓ := rfl
    have rhs : st.frame.integrand Kt κ ℓ =
        (st.verts.map fun v => st.deco.vertexVal Kt v κ ℓ).prod *
          (st.blacks.map fun ds => Matrix.trace (st.deco.hostWord Kt ds κ ℓ)).prod *
          (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod * st.frame.outerVal Kt κ ℓ := rfl
    have hB : ((st.blacks.map fun L => L.rotate (kb L)).map fun ds => Matrix.trace (st.deco.hostWord Kt ds κ ℓ)).prod =
        (st.blacks.map fun ds => Matrix.trace (st.deco.hostWord Kt ds κ ℓ)).prod := by
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun L _ => ?_
      simp only [Function.comp_apply, Deco.hostWord]
      exact trace_map_prod_rotate _ L (kb L)
    have hC : ((st.whites.map fun w => w.rotate st.deco (kw w)).map
          fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod =
        (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod := by
      rw [List.map_map]
      congr 1
      exact List.map_congr_left fun w _ => w.rotate_region st.deco (kw w) ℓ
    rw [lhs, rhs, (hv.map _).prod_eq, (hb.map _).prod_eq, (hw.map _).prod_eq, hB, hC]
  simp only [value, Frame.value]
  exact sumVars_congr _ _ _ _ _ fun κ => sumVars_congr _ _ _ _ _ fun ℓ => integrand κ ℓ

end OState

/-- **Normalised records keep the invariant** of the state (with the reordering and rotations of
`OState.value_withRecords`). -/
theorem StateInv.withRecords {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {st : OState D} (inv : StateInv Kt letters decs PM st)
    {verts : List (VRec D)} {blacks : List (List D)} {whites : List (WRec D)}
    (hv : verts.Perm st.verts) (kb : List D → ℕ) (hb : blacks.Perm (st.blacks.map fun L => L.rotate (kb L)))
    (kw : WRec D → ℕ) (hw : whites.Perm (st.whites.map fun w => w.rotate st.deco (kw w))) :
    StateInv Kt letters decs PM (st.withRecords verts blacks whites) := by
  have blackPerm : blacks.flatten.Perm st.blacks.flatten :=
    hb.flatten.trans (flatten_map_rotate_perm st.blacks kb)
  have markedSame : (st.withRecords verts blacks whites).markedP = st.markedP := by
    funext d
    apply propext
    simp only [OState.markedP, OState.withRecords]
    exact ⟨fun ⟨v, h, rest⟩ => ⟨v, hv.mem_iff.mp h, rest⟩, fun ⟨v, h, rest⟩ => ⟨v, hv.mem_iff.mpr h, rest⟩⟩
  refine ⟨?_, inv.cname_inj, inv.cname_mark, inv.corners.trans (blackPerm.map _).symm,
    fun v h => inv.items v (hv.mem_iff.mp h), inv.seg_items, fun v h => inv.tree_ok v (hv.mem_iff.mp h),
    (hv.flatMap_right _).nodup_iff.mpr inv.leaves_nodup, fun v h => inv.marks_left v (hv.mem_iff.mp h),
    inv.fringe_ok, inv.piece_ok, inv.legs_nodup, ?_, ?_, ?_, inv.pieces_shape, inv.outer_ok, ?_⟩
  · refine RecInv.of_rotations inv.records (fun v' h => ?_) (fun v' h => ?_) (fun L' h => ?_) (fun L' h => ?_)
      (fun L' h => ⟨L', h, 0, (List.rotate_zero L').symm⟩) ((hv.map _).flatMap_right _) ?_
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact ⟨(x.root, x.ds), List.mem_map.mpr ⟨x, hv.mem_iff.mp hx, rfl⟩, 0, (List.rotate_zero _).symm⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact inv.records.rootBlack _ (List.mem_map.mpr ⟨x, hv.mem_iff.mp hx, rfl⟩)
    · obtain ⟨L, hL, rfl⟩ := List.mem_map.mp (hb.mem_iff.mp h)
      exact ⟨L, hL, kb L, rfl⟩
    · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp h
      obtain ⟨w, hw₀, rfl⟩ := List.mem_map.mp (hw.mem_iff.mp hw')
      obtain ⟨j, e⟩ := w.rotate_ds_eq st.deco (kw w)
      exact ⟨w.ds, List.mem_map.mpr ⟨w, hw₀, rfl⟩, j, e⟩
    · simp only [List.flatten_append]
      refine (blackPerm.append ?_).append (List.Perm.refl _)
      refine ((hw.map WRec.ds).flatten).trans ?_
      rw [List.map_map]
      exact flatten_map_perm_of_forall fun w _ => w.rotate_ds_perm st.deco (kw w)
  · refine List.Perm.trans ?_ inv.legs_obj
    exact ((hv.flatMap_right _).append (blackPerm.flatMap_right _)).append (List.Perm.refl _)
  · intro w' hw'
    obtain ⟨w, hw₀, rfl⟩ := List.mem_map.mp (hw.mem_iff.mp hw')
    exact w.rotate_mem PM st.ltr st.deco (kw w) (inv.region_mem w hw₀)
  · intro w' hw'
    obtain ⟨w, hw₀, rfl⟩ := List.mem_map.mp (hw.mem_iff.mp hw')
    obtain ⟨e₁, e₂⟩ := w.reading_rotate st.deco (kw w)
    have old := inv.inner_marks w hw₀
    rw [e₁] at old
    change Sum.inr markOne ∉ st.deco.reading (w.rotate st.deco (kw w)).ds ∧
      Sum.inr markTwo ∉ st.deco.reading (w.rotate st.deco (kw w)).ds
    rw [e₂]
    simp only [List.mem_append, not_or] at old ⊢
    exact ⟨⟨old.1.2, old.1.1⟩, ⟨old.2.2, old.2.1⟩⟩
  · rw [markedSame]
    exact inv.sel

end SymPlGH.Decision.Even.Open
