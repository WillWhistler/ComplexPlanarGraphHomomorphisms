module

public import SymPlGH.Decision.Even.Open.StateLeafRead

/-!
# The value of the move of a folded white petal

Lemma 14.11 (the unshaded leaf with repeated host: by the corner law the
coefficient on the interior input `ψ` is `Σ_i (s_{ix} ⊗ P_i)(1 ⊗ F)(ψ)(1 ⊗ P_x) = (1 ⊗ F)(Σ_i (s_{ix} ⊗ h^Y_{xi})ψ)
(1 ⊗ P_x)`; the interval stays once as a fringe, the two hub incidences become one, and the leaf disappears), on
the open state: the frame of the state and the frame after the move at the original addresses form a step of the
folded white petal (`LeafData.step`), so that the move keeps the value (`OState.value_lpNext`) when the map of the
petal is natural for the passage of the hub and its vacuum satisfies the emission law.

* `LeafData.off`, `LeafData.Rd_off`: the other factors read neither the removed corner names nor the removed or new
  legs; the other regions and the outer content read the second sides of the stack only in the face beyond the stem
  of `P_i`.
* `LeafData.region'`: after the move the face beyond the stem of `P_i` reads the renamed interval and the legs of the
  decoder through `c · L`, summed over the second sides of the stack.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The first sides of the stack are legs of the tree of the hub. -/
theorem OState.lp_first_mem_H (st : OState D) (pl : LeafPlan D) {m : ℕ} (hm : m ∈ stackFirst pl.ps) :
    m ∈ (st.lpH pl).tree.legs := by
  rw [OState.lpH_legs]
  exact List.mem_append_left _ (List.mem_append_left _ hm)

section Apart

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- A fringe leg is no leg of a detached tree. -/
theorem StateInv.fringe_leg_not_detached {e : D} (he : e ∈ st.blacks.flatten) {n : ℕ}
    (hn : n ∈ st.deco.fringeLegs e) {m : ℕ} {t : CTree} (ht : Piece.tree m t ∈ st.pieces) (hnt : n ∈ t.legs) :
    False := by
  have nd := inv.objLegs_nodup
  unfold OState.objLegs at nd
  exact (List.nodup_append.mp nd).2.2 n (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hn⟩)) n
    (List.mem_flatMap.mpr ⟨t, mem_treePieces ht, hnt⟩) rfl

variable {pl : LeafPlan D} (dat : LeafData Kt decs st pl)

include inv dat in
/-- The record of the hub and that of `u` are not among the other records. -/
theorem LeafData.records_ne : st.lpH pl ∉ pl.restV ∧ st.lpU pl ∉ pl.restV := by
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  obtain ⟨n₁, nd₁⟩ := List.nodup_cons.mp nd
  exact ⟨fun h => n₁ (List.mem_cons_of_mem _ h), (List.nodup_cons.mp nd₁).1⟩

include inv dat in
/-- `d` is no dart of the hub. -/
theorem LeafData.d_not_H : pl.d ∉ (st.lpH pl).ds := fun h => st.lp_shore_ne pl (dat.shore_hub inv h)

include inv dat in
/-- The legs of the tree of the hub are distinct. -/
theorem LeafData.legsH_nodup : (st.lpH pl).tree.legs.Nodup := by
  have nd : st.objLegs.Nodup := inv.legs_obj.nodup_iff.mpr inv.legs_nodup
  unfold OState.objLegs at nd
  rw [dat.verts, List.flatMap_cons] at nd
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).1).1

include inv dat in
/-- **The leaves of the other children of the hub** are neither `P_i` nor the corner of `u`. -/
theorem LeafData.th_leaves {k : ℕ} (hk : k ∈ (CForest.ofList pl.Th).leaves) :
    k ≠ st.cname (st.lpKi pl) ∧ k ≠ st.cname pl.d := by
  have e : (st.lpH pl).tree.leaves = st.cname (st.lpKi pl) :: (CForest.ofList pl.Th).leaves := by
    simp only [OState.lpH, CTree.leaves, CForest.ofList, CForest.leaves, leaves_stackOn, List.singleton_append]
  have hkH : k ∈ (st.lpH pl).tree.leaves := by
    rw [e]
    exact List.mem_cons_of_mem _ hk
  have hnd := inv.leaves_nodup
  rw [dat.verts, List.flatMap_cons] at hnd
  have ndH := (List.nodup_append.mp hnd).1
  rw [e] at ndH
  exact ⟨fun h => (List.nodup_cons.mp ndH).1 (h ▸ hk), inv.leaf_ne dat.mem_h hkH (dat.black_d inv) (dat.d_not_H inv)⟩

include inv dat in
/-- **The other records hold neither `P_i` nor `d`.** -/
theorem LeafData.rest_apart {v : VRec D} (hv : v ∈ pl.restV) :
    st.lpKi pl ∉ v.root :: v.ds ∧ pl.d ∉ v.root :: v.ds := by
  have hvm := dat.memRest hv
  obtain ⟨nH, nU⟩ := dat.records_ne inv
  refine ⟨fun h => nH ?_, fun h => nU ?_⟩
  · rw [← inv.record_unique v hvm _ dat.mem_h (by simpa [recordHas] using h) (by simp [recordHas, OState.lpH])]
    exact hv
  · rw [← inv.record_unique v hvm _ dat.memU (by simpa [recordHas] using h) (by simp [recordHas, OState.lpU])]
    exact hv

include inv dat in
/-- **The leaves of the other records** are neither `P_i` nor the corner of `u`. -/
theorem LeafData.rest_leaves {v : VRec D} (hv : v ∈ pl.restV) {k : ℕ} (hk : k ∈ v.tree.leaves) :
    k ≠ st.cname (st.lpKi pl) ∧ k ≠ st.cname pl.d := by
  obtain ⟨h₁, h₂⟩ := dat.rest_apart inv hv
  exact ⟨inv.leaf_ne (dat.memRest hv) hk (dat.black_ki inv) fun h => h₁ (List.mem_cons_of_mem _ h),
    inv.leaf_ne (dat.memRest hv) hk (dat.black_d inv) fun h => h₂ (List.mem_cons_of_mem _ h)⟩

include inv dat in
/-- The root names of the other records are neither those of `P_i` nor of the corner of `u`. -/
theorem LeafData.rest_names {v : VRec D} (hv : v ∈ pl.restV) :
    st.cname v.root ≠ st.cname (st.lpKi pl) ∧ st.cname v.root ≠ st.cname pl.d := by
  obtain ⟨h₁, h₂⟩ := dat.rest_apart inv hv
  have hb := inv.root_black (dat.memRest hv)
  exact ⟨fun e => h₁ (by rw [← inv.cname_inj _ _ hb (dat.black_ki inv) e]; exact List.mem_cons_self),
    fun e => h₂ (by rw [← inv.cname_inj _ _ hb (dat.black_d inv) e]; exact List.mem_cons_self)⟩

include inv dat in
/-- **The corners read by the hosts other than those of `u` and `P_i`** have names other than theirs. -/
theorem LeafData.name_off {e : D} (he : e ∈ st.blacks.flatten) (h₁ : e ≠ st.S.right pl.d)
    (h₂ : e ≠ st.S.right (st.lpKi pl)) :
    st.cname (st.S.right e) ≠ st.cname (st.lpKi pl) ∧ st.cname (st.S.right e) ≠ st.cname pl.d := by
  have hr := inv.right_black (List.mem_flatten.mp he)
  refine ⟨fun h => h₂ ?_, fun h => h₁ ?_⟩
  · rw [← inv.cname_inj _ _ hr (dat.black_ki inv) h, st.C.pairInvolutive]
  · rw [← inv.cname_inj _ _ hr (dat.black_d inv) h, st.C.pairInvolutive]

include inv dat in
/-- **The legs of the other children of the hub** are none of the legs the move removes or adds. -/
theorem LeafData.th_off {m : ℕ} (hm : m ∈ (CForest.ofList pl.Th).legs) :
    m ∉ stackSecond pl.ps ++ (stackFirst pl.ps ++ (intervalLegs (st.lpInterval pl) ++ (pl.y' ++ pl.n))) := by
  have hmH : m ∈ (st.lpH pl).tree.legs := by
    rw [OState.lpH_legs]
    exact List.mem_append_right _ hm
  have ndH := dat.legsH_nodup inv
  rw [OState.lpH_legs] at ndH
  have apart := (List.nodup_append.mp ndH).2.2
  intro h
  rcases List.mem_append.mp h with h | h
  · exact apart m (List.mem_append_right _ h) m hm rfl
  rcases List.mem_append.mp h with h | h
  · exact apart m (List.mem_append_left _ h) m hm rfl
  rcases List.mem_append.mp h with h | h
  · rw [OState.lpInterval_legs] at h
    rcases List.mem_append.mp h with h | h
    · exact inv.tree_leg_not_fringe dat.mem_h hmH dat.edges_black.1 h
    rcases List.mem_append.mp h with h | h
    · exact st.lpH_ne_U pl (inv.tree_leg_unique dat.mem_h dat.memU hmH h)
    · exact inv.tree_leg_not_fringe dat.mem_h hmH dat.edges_black.2 h
  · exact dat.fresh m h (inv.tree_legs dat.mem_h m hmH)

include inv dat in
/-- **The legs of the other records** are none of the legs the move removes or adds. -/
theorem LeafData.rest_tree_off {v : VRec D} (hv : v ∈ pl.restV) {m : ℕ} (hm : m ∈ v.tree.legs) :
    m ∉ stackSecond pl.ps ++ (stackFirst pl.ps ++ (intervalLegs (st.lpInterval pl) ++ (pl.y' ++ pl.n))) := by
  have hvm := dat.memRest hv
  obtain ⟨nH, nU⟩ := dat.records_ne inv
  intro h
  rcases List.mem_append.mp h with h | h
  · exact nH (by rw [← inv.tree_leg_unique hvm dat.mem_h hm (st.lp_second_mem_H pl h)]; exact hv)
  rcases List.mem_append.mp h with h | h
  · exact nH (by rw [← inv.tree_leg_unique hvm dat.mem_h hm (st.lp_first_mem_H pl h)]; exact hv)
  rcases List.mem_append.mp h with h | h
  · rw [OState.lpInterval_legs] at h
    rcases List.mem_append.mp h with h | h
    · exact inv.tree_leg_not_fringe hvm hm dat.edges_black.1 h
    rcases List.mem_append.mp h with h | h
    · exact nU (by rw [← inv.tree_leg_unique hvm dat.memU hm h]; exact hv)
    · exact inv.tree_leg_not_fringe hvm hm dat.edges_black.2 h
  · exact dat.fresh m h (inv.tree_legs hvm m hm)

include inv dat in
/-- **The fringe legs of a black dart other than the edges of `u`** are none of the legs the move removes or adds. -/
theorem LeafData.fringe_off {e : D} (he : e ∈ st.blacks.flatten) (h₁ : e ≠ st.S.right pl.d)
    (h₂ : e ≠ st.S.left pl.d) {m : ℕ} (hm : m ∈ st.deco.fringeLegs e) :
    m ∉ stackSecond pl.ps ++ (stackFirst pl.ps ++ (intervalLegs (st.lpInterval pl) ++ (pl.y' ++ pl.n))) := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact inv.tree_leg_not_fringe dat.mem_h (st.lp_second_mem_H pl h) he hm
  rcases List.mem_append.mp h with h | h
  · exact inv.tree_leg_not_fringe dat.mem_h (st.lp_first_mem_H pl h) he hm
  rcases List.mem_append.mp h with h | h
  · rw [OState.lpInterval_legs] at h
    rcases List.mem_append.mp h with h | h
    · exact h₁ ((inv.fringe_legs_ok).2 _ he _ dat.edges_black.1 m hm h)
    rcases List.mem_append.mp h with h | h
    · exact inv.tree_leg_not_fringe dat.memU h he hm
    · exact h₂ ((inv.fringe_legs_ok).2 _ he _ dat.edges_black.2 m hm h)
  · exact dat.fresh m h (inv.fringe_legs he m hm)

include inv dat in
/-- The darts of the other black faces are not darts of `F`. -/
theorem LeafData.restB_notF {ds : List D} (hds : ds ∈ pl.restB) {e : D} (he : e ∈ ds)
    (heF : e ∈ st.S.right pl.d :: st.S.left pl.d :: pl.Fr) : False := by
  have hb : ds ∈ st.blacks := by rw [dat.blacks]; exact List.mem_cons_of_mem _ hds
  have hnd := (inv.blacks_unique).1
  rw [dat.blacks] at hnd
  have := (inv.blacks_unique).2 ds hb _ dat.memF he heF
  exact (List.nodup_cons.mp hnd).1 (this ▸ hds)

end Apart

/-! ### The other factors -/

section Off

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)

include inv dat in
/-- **The other vertex trees, the rest of `F` and the other hosts read neither the removed corner names nor the
removed or new legs.** -/
theorem LeafData.off (κ κ' ℓ ℓ' : ℕ → ℕ)
    (hκ : ∀ m, m ∉ [st.cname (st.lpKi pl), st.cname pl.d] → κ m = κ' m)
    (hℓ : ∀ m, m ∉ stackSecond pl.ps ++ (stackFirst pl.ps ++ (intervalLegs (st.lpInterval pl) ++ (pl.y' ++ pl.n))) →
      ℓ m = ℓ' m) :
    st.lpPsi Kt pl κ ℓ = st.lpPsi Kt pl κ' ℓ' ∧ st.lpX₁ Kt pl κ ℓ = st.lpX₁ Kt pl κ' ℓ' ∧
      st.lpRh Kt pl κ ℓ = st.lpRh Kt pl κ' ℓ' := by
  have kk : ∀ m, m ≠ st.cname (st.lpKi pl) → m ≠ st.cname pl.d → κ m = κ' m := fun m h₁ h₂ =>
    hκ m (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h₁, h₂⟩)
  have names := dat.names_ne inv
  have fm : ∀ e ∈ st.blacks.flatten, e ≠ st.S.right pl.d → e ≠ st.S.left pl.d →
      fringeMat Kt (st.fringes e) κ ℓ = fringeMat Kt (st.fringes e) κ' ℓ' := fun e he h₁ h₂ => by
    rw [fringeMat_colours _ (fun f hf => (inv.fringe_ok e f hf).1) κ κ' ℓ]
    exact fringeMat_congr_legs _ κ' fun n hn => hℓ n (dat.fringe_off inv he h₁ h₂ hn)
  have hw : ∀ L : List D, (∀ e ∈ L, e ∈ st.blacks.flatten ∧ e ≠ st.S.right pl.d ∧ e ≠ st.S.left pl.d ∧
      e ≠ st.S.right (st.lpKi pl)) → st.deco.hostWord Kt L κ ℓ = st.deco.hostWord Kt L κ' ℓ' := fun L hL =>
    Deco.hostWord_congr _ _ L κ κ' ℓ ℓ' fun e he => by
      obtain ⟨h₀, h₁, h₂, h₃⟩ := hL e he
      obtain ⟨n₁, n₂⟩ := dat.name_off inv h₀ h₁ h₃
      exact ⟨fm e h₀ h₁ h₂, rfl, kk _ n₁ n₂⟩
  have inF : ∀ e ∈ st.S.right pl.d :: st.S.left pl.d :: pl.Fr, e ∈ st.blacks.flatten := fun e he =>
    List.mem_flatten.mpr ⟨_, dat.memF, he⟩
  refine ⟨?_, ?_, ?_⟩
  · have hrest : (pl.restV.map fun v => st.deco.vertexVal Kt v κ ℓ) =
        pl.restV.map fun v => st.deco.vertexVal Kt v κ' ℓ' := List.map_congr_left fun v hv => by
      obtain ⟨n₁, n₂⟩ := dat.rest_names inv hv
      show v.tree.val (Kt.strand (st.C.shore v.root)) (κ (st.cname v.root)) κ ℓ =
        v.tree.val (Kt.strand (st.C.shore v.root)) (κ' (st.cname v.root)) κ' ℓ'
      rw [kk _ n₁ n₂, CTree.val_congr_colours _ _ ℓ fun k hk =>
        kk k (dat.rest_leaves inv hv hk).1 (dat.rest_leaves inv hv hk).2]
      exact CTree.val_congr_legs _ _ κ' fun n hn => hℓ n (dat.rest_tree_off inv hv hn)
    unfold OState.lpPsi
    rw [hrest, kk _ names.2.1 names.2.2,
      CForest.val_congr_colours _ _ ℓ fun k hk => kk k (dat.th_leaves inv hk).1 (dat.th_leaves inv hk).2,
      CForest.val_congr_legs _ _ κ' fun n hn => hℓ n (dat.th_off inv hn)]
  · obtain ⟨Fr', hFr⟩ := dat.shapeF inv
    have ndF := (inv.records.blackCycle _ dat.memF).1.nodup
    rw [hFr] at ndF
    have nd₁ := List.nodup_cons.mp ndF
    have nd₂ := List.nodup_cons.mp nd₁.2
    have nd₃ := List.nodup_append.mp nd₂.2
    have hFr' : ∀ e ∈ Fr', e ∈ st.blacks.flatten ∧ e ≠ st.S.right pl.d ∧ e ≠ st.S.left pl.d ∧
        e ≠ st.S.right (st.lpKi pl) := fun e he =>
      ⟨inF e (by rw [hFr]; simp [he]), fun h => nd₁.1 (by rw [← h]; simp [he]),
        fun h => nd₂.1 (by rw [← h]; simp [he]), nd₃.2.2 e he _ (List.mem_singleton_self _)⟩
    have hki : st.S.right (st.lpKi pl) ∈ st.blacks.flatten ∧ st.S.right (st.lpKi pl) ≠ st.S.right pl.d ∧
        st.S.right (st.lpKi pl) ≠ st.S.left pl.d :=
      ⟨inF _ (by rw [hFr]; simp), fun h => nd₁.1 (by rw [← h]; simp), fun h => nd₂.1 (by rw [← h]; simp)⟩
    unfold OState.lpX₁
    rw [hFr, List.dropLast_concat, hw Fr' hFr', fm _ hki.1 hki.2.1 hki.2.2]
  · unfold OState.lpRh
    congr 1
    refine List.map_congr_left fun ds hds => ?_
    have hb : ds ∈ st.blacks := by rw [dat.blacks]; exact List.mem_cons_of_mem _ hds
    rw [hw ds fun e he => ⟨List.mem_flatten.mpr ⟨ds, hb, he⟩,
      fun h => dat.restB_notF inv hds he (by rw [h]; exact List.mem_cons_self),
      fun h => dat.restB_notF inv hds he (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self),
      fun h => dat.restB_notF inv hds he (by
        rw [h]
        obtain ⟨Fr', hFr⟩ := dat.shapeF inv
        rw [hFr]
        simp)⟩]

include inv dat in
/-- **The other regions and the outer content read neither the removed corner names nor the legs of the petal nor the
new legs.** -/
theorem LeafData.Rd_off (κ κ' ℓ ℓ' : ℕ → ℕ)
    (hκ : ∀ m, m ∉ [st.cname (st.lpKi pl), st.cname pl.d] → κ m = κ' m)
    (hℓ : ∀ m, m ∉ stackFirst pl.ps ++ (intervalLegs (st.lpInterval pl) ++ (pl.y' ++ pl.n)) → ℓ m = ℓ' m) :
    st.lpRd Kt pl κ ℓ = st.lpRd Kt pl κ' ℓ' := by
  have hmark : ∀ k, k = markOne ∨ k = markTwo → κ k = κ' k := fun k hk => hκ k fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> rcases hk with rfl | rfl
    · exact (inv.cname_mark _ (dat.black_ki inv)).1 h.symm
    · exact (inv.cname_mark _ (dat.black_ki inv)).2 h.symm
    · exact (inv.cname_mark _ (dat.black_d inv)).1 h.symm
    · exact (inv.cname_mark _ (dat.black_d inv)).2 h.symm
  have offR : ∀ {L : List D}, L ∈ pl.restW.map (·.ds) ++ facePieces st.pieces →
      ∀ n ∈ itemLegs (st.deco.reading L), ℓ n = ℓ' n := fun hL n hn => hℓ n fun h => by
    rcases List.mem_append.mp h with h | h
    · exact dat.reading_off_petal inv hL hn (List.mem_append_left _ h)
    rcases List.mem_append.mp h with h | h
    · exact dat.reading_off_petal inv hL hn (List.mem_append_right _ h)
    · exact dat.fresh n h (inv.reading_legs (dat.rest_mem hL) n hn)
  have offT : ∀ {m : ℕ} {t : CTree}, Piece.tree m t ∈ st.pieces → ∀ n ∈ t.legs, ℓ n = ℓ' n := fun ht n hn =>
    hℓ n fun h => by
      rcases List.mem_append.mp h with h | h
      · exact inv.tree_leg_not_piece dat.mem_h (st.lp_first_mem_H pl h) ht hn
      rcases List.mem_append.mp h with h | h
      · rw [OState.lpInterval_legs] at h
        rcases List.mem_append.mp h with h | h
        · exact inv.fringe_leg_not_detached dat.edges_black.1 h ht hn
        rcases List.mem_append.mp h with h | h
        · exact inv.tree_leg_not_piece dat.memU h ht hn
        · exact inv.fringe_leg_not_detached dat.edges_black.2 h ht hn
      · exact dat.fresh n h (inv.piece_legs ht n hn)
  have hrw : st.lpRW pl ℓ = st.lpRW pl ℓ' := by
    unfold OState.lpRW
    congr 1
    refine List.map_congr_left fun w hw => ?_
    congr 1
    exact List.map_congr_left fun n hn => offR (List.mem_append_left _ (List.mem_map_of_mem hw)) n hn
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
          exact CTree.val_congr_legs t _ κ' fun n hn => offT hP n hn
    · congr 1
      refine List.map_congr_left fun n hn => ?_
      obtain ⟨P, hP, hx⟩ := Frame.mem_outerReading (mem_itemLegs.mp hn)
      cases P with
      | face L => exact offR (List.mem_append_right _ (mem_facePieces hP)) n (mem_itemLegs.mpr hx)
      | tree m t =>
          have hx' : Sum.inl n ∈ t.items ++ [Sum.inr m] := hx
          rcases List.mem_append.mp hx' with hx' | hx'
          · have hn' : n ∈ t.legs := by
              rw [CTree.legs_eq_items]
              exact mem_itemLegs.mpr hx'
            exact offT hP n hn'
          · simp at hx'
  unfold OState.lpRd
  rw [hrw, hout]

end Off

/-! ### The regions after the move -/

section Region

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)
  (move : LeafAt st.S st.OuterP st.markedP pl.d)

include inv dat move in
/-- **The regions after the move**: the face beyond the stem of `P_i` reads the renamed interval and the legs of the
decoder through `c · L`, summed over the second sides of the stack. -/
theorem LeafData.region' (κ ℓ : ℕ → ℕ) :
    (st.frameD (move.cut st.C) (st.lpData Kt move)).regionProd ℓ *
      (st.frameD (move.cut st.C) (st.lpData Kt move)).outerVal Kt κ ℓ =
    sumVars (st.frame.ldim Kt) (stackSecond pl.ps)
      (fun ℓ₁ => pl.c * pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁) (pl.n.map ℓ₁) *
        st.lpRd Kt pl κ ℓ₁) ℓ := by
  -- the frame after the move
  have hreg : (st.frameD (move.cut st.C) (st.lpData Kt move)).regionProd ℓ = (pl.restW.map fun w =>
      (if st.lpKi pl ∈ w.ds then st.lpCompose pl Kt (itemLegs (st.deco.reading w.ds))
        (itemLegs ((st.lpDeco pl).reading w.ds)) w.R else w.R)
          ((itemLegs ((st.lpDeco pl).reading w.ds)).map ℓ)).prod := by
    show ((st.frameD (move.cut st.C) (st.lpData Kt move)).whites.map fun w =>
      w.R ((itemLegs ((st.lpDeco pl).reading w.ds)).map ℓ)).prod = _
    rw [dat.frameD_whites inv move]
    unfold OState.lpWhitesD
    rw [List.map_map]
    rfl
  have hout : (st.frameD (move.cut st.C) (st.lpData Kt move)).outerVal Kt κ ℓ =
      (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod *
        st.lpOuterMap pl Kt ((itemLegs (st.lpOuterReading pl)).map ℓ) := by
    show ((st.frameD (move.cut st.C) (st.lpData Kt move)).pieces.map fun P => pieceVal Kt P κ ℓ).prod *
      st.lpOuterMap pl Kt ((itemLegs (st.frameD (move.cut st.C) (st.lpData Kt move)).outerReading).map ℓ) = _
    rw [dat.frameD_pieces inv move, dat.frameD_outerReading inv move]
  have hOV : ∀ ℓ₁, st.frame.outerVal Kt κ ℓ₁ = (st.pieces.map fun P => pieceVal Kt P κ ℓ₁).prod *
      st.outerMap ((itemLegs st.frame.outerReading).map ℓ₁) := fun _ => rfl
  have offW : ∀ w ∈ pl.restW, st.lpKi pl ∉ w.ds → ∀ ℓ₁ : ℕ → ℕ, (∀ n, n ∉ stackSecond pl.ps → ℓ₁ n = ℓ n) →
      w.R ((itemLegs (st.deco.reading w.ds)).map ℓ₁) = w.R ((itemLegs (st.deco.reading w.ds)).map ℓ) :=
    fun w hw hk ℓ₁ hv => congrArg w.R (List.map_congr_left fun n hn => hv n (dat.reading_off_beyond inv
      (dat.rest_mem (List.mem_append_left _ (List.mem_map_of_mem hw))) hk (mem_itemLegs.mp hn)))
  have sameW : ∀ w ∈ pl.restW, st.lpKi pl ∉ w.ds → (if st.lpKi pl ∈ w.ds then st.lpCompose pl Kt
      (itemLegs (st.deco.reading w.ds)) (itemLegs ((st.lpDeco pl).reading w.ds)) w.R else w.R)
        ((itemLegs ((st.lpDeco pl).reading w.ds)).map ℓ) = w.R ((itemLegs (st.deco.reading w.ds)).map ℓ) :=
    fun w hw hk => by
      rw [ite_eq_right hk, inv.lpReading_same (dat.rest_mem (List.mem_append_left _ (List.mem_map_of_mem hw))) hk]
  by_cases hk : st.lpKi pl ∈ (facePieces st.pieces).flatten
  · -- the face beyond the stem is outer
    have hW : ∀ w ∈ pl.restW, st.lpKi pl ∉ w.ds := fun w hw h => (inv.face_parts).2.2.2 _
      (List.mem_flatten.mpr ⟨w.ds, by rw [dat.whites]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hw), h⟩) hk
    have hcomp : st.lpCompose pl Kt (itemLegs st.frame.outerReading) (itemLegs (st.lpOuterReading pl)) st.outerMap
        ((itemLegs (st.lpOuterReading pl)).map ℓ) = sumVars (st.frame.ldim Kt) (stackSecond pl.ps)
          (fun ℓ₁ => pl.c * pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁) (pl.n.map ℓ₁) *
            st.outerMap ((itemLegs st.frame.outerReading).map ℓ₁)) ℓ :=
      st.lpCompose_apply pl Kt _ _ _ ℓ (dat.outer_beyond inv hk).1 (dat.outer_beyond inv hk).2
    have hRW : st.lpRW pl ℓ = (pl.restW.map fun w => (if st.lpKi pl ∈ w.ds then st.lpCompose pl Kt
        (itemLegs (st.deco.reading w.ds)) (itemLegs ((st.lpDeco pl).reading w.ds)) w.R else w.R)
          ((itemLegs ((st.lpDeco pl).reading w.ds)).map ℓ)).prod := by
      unfold OState.lpRW
      congr 1
      exact List.map_congr_left fun w hw => (sameW w hw (hW w hw)).symm
    rw [hreg, hout, ← hRW]
    unfold OState.lpOuterMap
    rw [ite_eq_left hk, hcomp]
    have e : (fun ℓ₁ => pl.c * pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁) (pl.n.map ℓ₁) *
        st.lpRd Kt pl κ ℓ₁) = fun ℓ₁ => (st.lpRW pl ℓ₁ * (st.pieces.map fun P => pieceVal Kt P κ ℓ₁).prod) *
          (pl.c * pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁) (pl.n.map ℓ₁) *
            st.outerMap ((itemLegs st.frame.outerReading).map ℓ₁)) := funext fun ℓ₁ => by
      unfold OState.lpRd
      rw [hOV]
      ring
    have hc : ∀ ℓ₁, Visits (st.frame.ldim Kt) (stackSecond pl.ps) ℓ ℓ₁ →
        st.lpRW pl ℓ₁ * (st.pieces.map fun P => pieceVal Kt P κ ℓ₁).prod =
          st.lpRW pl ℓ * (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod := fun ℓ₁ hv => by
      rw [(dat.outer_off_beyond inv κ ℓ ℓ₁ hv.2).1]
      unfold OState.lpRW
      congr 1
      exact congrArg List.prod (List.map_congr_left fun w hw => offW w hw (hW w hw) ℓ₁ hv.2)
    rw [e, sumVars_mul_off _ _ _ (fun ℓ₁ => st.lpRW pl ℓ₁ * (st.pieces.map fun P => pieceVal Kt P κ ℓ₁).prod) ℓ hc]
    ring
  · -- the face beyond the stem is inner
    have col : st.C.faceColour (st.lpKi pl) = false := by
      have h := dat.white_kb inv
      change st.C.faceColour (st.S.left (st.S.left⁻¹ (st.lpKi pl))) = false at h
      simpa using h
    obtain ⟨G, hG, hkG⟩ : ∃ G ∈ pl.restW, st.lpKi pl ∈ G.ds := by
      have cover := inv.records.face_cover (st.lpKi pl)
      rw [List.flatten_append, List.flatten_append, List.mem_append, List.mem_append] at cover
      rcases cover with (h | h) | h
      · obtain ⟨L, hL, hkL⟩ := List.mem_flatten.mp h
        rw [(inv.records.blackCycle L hL).2 _ hkL] at col
        exact absurd col (by decide)
      · obtain ⟨L, hL, hkL⟩ := List.mem_flatten.mp h
        rw [dat.whites, List.map_cons] at hL
        rcases List.mem_cons.mp hL with hL | hL
        · exfalso
          rw [hL] at hkL
          have hnd := (dat.cyc_h inv).nodup
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
          rcases List.mem_cons.mp hkL with e | e
          · exact hnd.1.2.1 e.symm
          · rw [List.mem_singleton] at e
            have h := dat.shore_ki inv
            rw [e] at h
            exact st.lp_shore_ne pl h
        · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hL
          exact ⟨G, hG, hkL⟩
      · exact absurd h hk
    obtain ⟨A, B, hsplit⟩ := List.append_of_mem hG
    have ndW : ((A ++ G :: B).flatMap (·.ds)).Nodup := by
      have h := (inv.face_parts).1
      rw [dat.whites, hsplit, ← List.flatMap_def, List.flatMap_cons] at h
      exact (List.nodup_append.mp h).2.1
    rw [List.flatMap_append, List.flatMap_cons] at ndW
    have hA : ∀ w ∈ A, st.lpKi pl ∉ w.ds := fun w hw h => (List.nodup_append.mp ndW).2.2 _
      (List.mem_flatMap.mpr ⟨w, hw, h⟩) _ (List.mem_append_left _ hkG) rfl
    have hB : ∀ w ∈ B, st.lpKi pl ∉ w.ds := fun w hw h => (List.nodup_append.mp (List.nodup_append.mp ndW).2.1).2.2
      _ hkG _ (List.mem_flatMap.mpr ⟨w, hw, h⟩) rfl
    have memA : ∀ w ∈ A, w ∈ pl.restW := fun w hw => by rw [hsplit]; exact List.mem_append_left _ hw
    have memB : ∀ w ∈ B, w ∈ pl.restW := fun w hw => by
      rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw)
    have hGL : G.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
      dat.rest_mem (List.mem_append_left _ (List.mem_map_of_mem hG))
    obtain ⟨A', B', h₁, h₂⟩ := dat.reading_beyond inv hGL hkG
    have hcomp : st.lpCompose pl Kt (itemLegs (st.deco.reading G.ds)) (itemLegs ((st.lpDeco pl).reading G.ds)) G.R
        ((itemLegs ((st.lpDeco pl).reading G.ds)).map ℓ) = sumVars (st.frame.ldim Kt) (stackSecond pl.ps)
          (fun ℓ₁ => pl.c * pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁) (pl.n.map ℓ₁) *
            G.R ((itemLegs (st.deco.reading G.ds)).map ℓ₁)) ℓ := by
      refine st.lpCompose_apply pl Kt _ _ _ ℓ (fun n hn => ?_) fun n hn => ?_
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
    have hRW : ∀ ℓ₁, st.lpRW pl ℓ₁ = RA ℓ₁ * (G.R ((itemLegs (st.deco.reading G.ds)).map ℓ₁) * RB ℓ₁) := fun ℓ₁ => by
      unfold OState.lpRW
      rw [hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    have hregI : (st.frameD (move.cut st.C) (st.lpData Kt move)).regionProd ℓ = RA ℓ * (sumVars (st.frame.ldim Kt)
        (stackSecond pl.ps) (fun ℓ₁ => pl.c * pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁)
          (pl.n.map ℓ₁) * G.R ((itemLegs (st.deco.reading G.ds)).map ℓ₁)) ℓ * RB ℓ) := by
      rw [hreg, hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons, ite_eq_left hkG, hcomp]
      congr 1
      · exact congrArg List.prod (List.map_congr_left fun w hw => sameW w (memA w hw) (hA w hw))
      · congr 1
        exact congrArg List.prod (List.map_congr_left fun w hw => sameW w (memB w hw) (hB w hw))
    have houtI : (st.frameD (move.cut st.C) (st.lpData Kt move)).outerVal Kt κ ℓ = st.frame.outerVal Kt κ ℓ := by
      rw [hout, inv.lpOuterReading_same hk, hOV]
      unfold OState.lpOuterMap
      rw [ite_eq_right hk]
    rw [hregI, houtI]
    have e : (fun ℓ₁ => pl.c * pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁) (pl.n.map ℓ₁) *
        st.lpRd Kt pl κ ℓ₁) = fun ℓ₁ => (RA ℓ₁ * RB ℓ₁ * st.frame.outerVal Kt κ ℓ₁) *
          (pl.c * pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁) (pl.n.map ℓ₁) *
            G.R ((itemLegs (st.deco.reading G.ds)).map ℓ₁)) := funext fun ℓ₁ => by
      unfold OState.lpRd
      rw [hRW]
      ring
    have hc : ∀ ℓ₁, Visits (st.frame.ldim Kt) (stackSecond pl.ps) ℓ ℓ₁ →
        RA ℓ₁ * RB ℓ₁ * st.frame.outerVal Kt κ ℓ₁ = RA ℓ * RB ℓ * st.frame.outerVal Kt κ ℓ := fun ℓ₁ hv => by
      have hO := dat.outer_off_beyond inv κ ℓ ℓ₁ hv.2
      rw [hOV, hOV, hO.1, hO.2 hk]
      simp only [hRA, hRB]
      rw [congrArg List.prod (List.map_congr_left fun w hw => offW w (memA w hw) (hA w hw) ℓ₁ hv.2),
        congrArg List.prod (List.map_congr_left fun w hw => offW w (memB w hw) (hB w hw) ℓ₁ hv.2)]
    rw [e, sumVars_mul_off _ _ _ (fun ℓ₁ => RA ℓ₁ * RB ℓ₁ * st.frame.outerVal Kt κ ℓ₁) ℓ hc]
    ring

include inv dat in
/-- The legs after the move are distinct. -/
theorem LeafData.legs'_nodup : (st.lpOthers pl ++ (pl.y' ++ pl.n)).Nodup := by
  refine List.nodup_append.mpr ⟨inv.legs_nodup.filter _, dat.nodup, fun x hx y hy e => ?_⟩
  rw [e] at hx
  exact dat.fresh y hy (List.mem_filter.mp hx).1

end Region

/-! ### The move as a step -/

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} {pl : LeafPlan D}

/-- **The move of a folded white petal as a step between frames** (for Lemma 14.11): the frame of the
state and the frame after the move at the original addresses, the hub of the shore of `P_j`, the stack of `P_i` of
the word `stackWord`, the term of the petal reading the current `Aw`. -/
def LeafData.step (inv : StateInv Kt letters decs PM st) (dat : LeafData Kt decs st pl)
    (move : LeafAt st.S st.OuterP st.markedP pl.d) (hn : pl.n.map (fun m => (st.ltr m).1) = pl.Aw.map Prod.fst) :
    WhiteLeafStep Kt (st.lpS pl) (stackWord pl.ps) pl.Aw st.frame
      (st.frameD (move.cut st.C) (st.lpData Kt move)) where
  ki := st.cname (st.lpKi pl)
  ku := st.cname pl.d
  nj := st.cname (st.lpR₂ pl)
  su := st.C.shore pl.d
  Tu := pl.Tu
  I₁ := st.fringes (st.S.right pl.d)
  I₂ := st.fringes (st.S.left pl.d)
  a := stackFirst pl.ps
  b := stackSecond pl.ps
  y' := pl.y'
  n := pl.n
  others := st.lpOthers pl
  L := pl.L
  ω := pl.ω
  c := pl.c
  dec := pl.dec
  Ψ := st.lpPsi Kt pl
  X₀ := fun _ _ => 1
  X₁ := st.lpX₁ Kt pl
  Rh := st.lpRh Kt pl
  Rd := st.lpRd Kt pl
  corners_perm := dat.corners_perm inv
  corners_nodup := inv.corners_nodup
  nj_mem := dat.nj_mem inv
  legs_perm := dat.legs_perm inv
  legs_nodup := inv.legs_nodup
  legs'_perm := List.Perm.refl _
  legs'_nodup := dat.legs'_nodup inv
  ltr_others := fun _ _ => rfl
  fresh := fun m hm h => dat.fresh m h (dat.del_legs inv m (List.mem_append_left _ hm))
  dims_a := (dat.dims_ab inv).1
  dims_b := (dat.dims_ab inv).2
  dims_y := dat.dims_y inv
  dims_y' := dat.dims_y'
  dims_n := hn
  vert := dat.vert inv
  vert' := dat.vert' inv move
  host := dat.host inv
  host' := dat.host' inv move
  region := dat.region inv
  region' := dat.region' inv move
  off := fun κ κ' ℓ ℓ' hκ hℓ => by
    obtain ⟨h₁, h₂, h₃⟩ := dat.off inv κ κ' ℓ ℓ' hκ hℓ
    exact ⟨h₁, rfl, h₂, h₃⟩
  Rd_off := dat.Rd_off inv

/-- **The move of a folded white petal keeps the value** (for Lemma 14.11): when the map `L` of the term of the
petal is natural for the passage of the hub on the word of the first sides of the stack and the interval, the vacuum
`ω` satisfies the emission law with the decoder `dec` read by the hub after the move, and the new legs `n` have the
dimensions of the current. -/
theorem OState.value_lpNext (inv : StateInv Kt letters decs PM st) (dat : LeafData Kt decs st pl)
    (move : LeafAt st.S st.OuterP st.markedP pl.d) (laws : KitLaws Kt letters decs)
    (hn : pl.n.map (fun m => (st.ltr m).1) = pl.Aw.map Prod.fst)
    (nat_l : IsNaturalMap Kt.dim Kt.q (Kt.pass (st.lpS pl)) pl.Aw
      (WordNode.dualWord (stackWord pl.ps) ++ intervalWord Kt (st.lpInterval pl)) pl.L)
    (emit : ∀ x < Kt.q, ∀ m', Valid Kt.dim pl.Aw m' →
      sumOver Kt.dim pl.Aw (fun m => wordBlock Kt.q (Kt.pass (st.lpS pl)) pl.Aw x x m' m * pl.ω m) =
        pl.c * pl.dec x m')
    (m₁ m₂ : ℕ) : st.value Kt m₁ m₂ = (st.lpNext Kt move).value Kt m₁ m₂ := by
  have ok := dat.interval_ok inv
  obtain ⟨wf, -⟩ := inv.stack_first dat.mem_h
  have hV := onWord_stackWord wf
  rw [OState.lpNext, OState.onCut_value _ _ _ Kt rfl rfl]
  exact (dat.step inv move hn).value_eq laws.hadamard laws.q_ne (letters := letters)
    (fun z hz => laws.mate (st.lpS pl) z (hV z hz)) (fun f hf => ⟨(ok f hf).1, (ok f hf).2.1⟩)
    (leavesPass_of_ok laws (st.lpS pl) _ fun f hf => ⟨(ok f hf).1, (ok f hf).2.1, (ok f hf).2.2.2⟩) nat_l emit m₁ m₂

end Step

end SymPlGH.Decision.Even.Open
