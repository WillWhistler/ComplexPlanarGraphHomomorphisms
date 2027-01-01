module

public import SymPlGH.Decision.Even.Open.StateLeafTrees

/-!
# The regions after the move of a folded white petal

Lemma 14.11 (the map `L` is kept in place, its gathered vacuum replaced by a leg of the fixed cup
`coev_N`, the other leg feeding the decoder) and Theorem 42.1 (in a folded emission the old body
`√d_Q (J ⊗ 1_{N^∨})(1_B ⊗ coev_N)` is natural and allowed), on the open state: the map of the face beyond the stem of
`P_i` after the move is its old map with the block of the second sides of the stack contracted with the emitted state
`c · L` (`LeafPlan.EmitMem`) on the dual of that block, the renamed interval and the legs of the decoder
(`OState.lpCompose_mem`); so every inner region map after the move is plane (`LeafData.lp_region_mem`), and the inner
faces read no mark (`LeafData.lp_inner_marks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The emitted state of the move is plane** (Lemma 14.11, the unshaded leaf with repeated host; Theorem 42.1, the
folded
emission): `c · L` read on the dual of the word of the stack of `P_i`, the renamed interval and the legs of the
decoder. -/
def LeafPlan.EmitMem (pl : LeafPlan D) (st : OState D) (Kt : OpenKit)
    (PM : PlaneMaps Kt.dim ℂ) : Prop :=
  PM.mem (WordNode.dualWord (stackWord pl.ps) ++ st.legWord (pl.y' ++ pl.n)) fun l =>
    pl.c * pl.L (l.take ((stackWord pl.ps).length + pl.y'.length))
      (l.drop ((stackWord pl.ps).length + pl.y'.length))

/-- **The map reading the term is plane**: the old map of the face beyond the stem of `P_i`, its block of the second
sides of the stack contracted with the emitted state on the dual of that block, the renamed interval and the legs of
the decoder (`compose_mem`). -/
theorem OState.lpCompose_mem (st : OState D) (pl : LeafPlan D) (Kt : OpenKit) (PM : PlaneMaps Kt.dim ℂ)
    {A B : List ℕ} {R : List ℕ → ℂ} (hR : PM.mem (st.legWord (A ++ stackSecond pl.ps ++ B)) R)
    (hE : pl.EmitMem st Kt PM) (hread : StackRead st.ltr pl.ps) (hnd : (A ++ (pl.y' ++ pl.n) ++ B).Nodup)
    (hdd : (stackSecond pl.ps).Nodup) (hdisj : ∀ m ∈ stackSecond pl.ps, m ∉ A ++ (pl.y' ++ pl.n) ++ B) :
    PM.mem (st.legWord (A ++ (pl.y' ++ pl.n) ++ B))
      (st.lpCompose pl Kt (A ++ stackSecond pl.ps ++ B) (A ++ (pl.y' ++ pl.n) ++ B) R) := by
  obtain ⟨-, hd⟩ := stack_sides_read hread
  have lw : ∀ l₁ l₂ : List ℕ, st.legWord (l₁ ++ l₂) = st.legWord l₁ ++ st.legWord l₂ := fun l₁ l₂ =>
    List.map_append
  have hld : st.legWord (stackSecond pl.ps) = stackWord pl.ps := hd
  have lenb : (stackSecond pl.ps).length = (stackWord pl.ps).length := by
    have := congrArg List.length hd
    rwa [List.length_map] at this
  have hR' : PM.mem (st.legWord A ++ stackWord pl.ps ++ st.legWord B) R := PM.cast hR (by rw [lw, lw, hld])
  have hcomp := compose_mem PM hR' hE
  refine PM.ext (PM.cast hcomp (by simp only [OState.legWord, List.map_append, List.append_assoc])) fun l hl => ?_
  have hlen : l.length = A.length + ((pl.y'.length + pl.n.length) + B.length) := by
    rw [← hl.length_eq]
    simp [OState.legWord]
    omega
  obtain ⟨lA, rest, rfl, hlA⟩ : ∃ lA rest, l = lA ++ rest ∧ lA.length = A.length :=
    ⟨l.take A.length, l.drop A.length, (List.take_append_drop _ _).symm, by simp; omega⟩
  obtain ⟨ly, rest', rfl, hly⟩ : ∃ ly rest', rest = ly ++ rest' ∧ ly.length = pl.y'.length :=
    ⟨rest.take pl.y'.length, rest.drop pl.y'.length, (List.take_append_drop _ _).symm, by
      simp only [List.length_append] at hlen; simp; omega⟩
  obtain ⟨ln, lB, rfl, hln⟩ : ∃ ln lB, rest' = ln ++ lB ∧ ln.length = pl.n.length :=
    ⟨rest'.take pl.n.length, rest'.drop pl.n.length, (List.take_append_drop _ _).symm, by
      simp only [List.length_append] at hlen; simp; omega⟩
  have hlB : lB.length = B.length := by simp only [List.length_append] at hlen; omega
  -- the assignment of the legs after the move
  set base := assign (fun _ => 0) (A ++ (pl.y' ++ pl.n) ++ B) (lA ++ (ly ++ (ln ++ lB))) with hbase
  have hmap := map_assign (fun _ => 0) (A ++ (pl.y' ++ pl.n) ++ B) (lA ++ (ly ++ (ln ++ lB))) hnd
    (by simp; omega)
  rw [← hbase, List.map_append, List.map_append, List.map_append, List.append_assoc, List.append_assoc] at hmap
  obtain ⟨hA, hr₁⟩ := List.append_inj hmap (by simp [hlA])
  obtain ⟨hy, hr₂⟩ := List.append_inj hr₁ (by simp [hly])
  obtain ⟨hn, hB⟩ := List.append_inj hr₂ (by simp [hln])
  -- the side of the map reading the term: a sum over the assignments of the word of the stack
  have hdims : (stackSecond pl.ps).map (fun m => (st.ltr m).1) = (stackWord pl.ps).map Prod.fst := by
    rw [← hd, List.map_map]
    rfl
  have rhs : st.lpCompose pl Kt (A ++ stackSecond pl.ps ++ B) (A ++ (pl.y' ++ pl.n) ++ B) R
      (lA ++ (ly ++ (ln ++ lB))) =
      sumOver Kt.dim (stackWord pl.ps) (fun δ => pl.c * pl.L (δ.reverse ++ ly) ln * R (lA ++ δ ++ lB)) := by
    unfold OState.lpCompose
    rw [ite_eq_left (by simp; omega), ← hbase,
      ← sumVars_block Kt.dim st.ltr (stackSecond pl.ps) hdd (stackWord pl.ps) hdims
      (fun δ => pl.c * pl.L (δ.reverse ++ ly) ln * R (lA ++ δ ++ lB)) base]
    refine sumVars_congr_on _ _ _ _ _ fun ℓ₁ hv => ?_
    have off : ∀ L : List ℕ, (∀ m ∈ L, m ∈ A ++ (pl.y' ++ pl.n) ++ B) → L.map ℓ₁ = L.map base := fun L hL =>
      List.map_congr_left fun m hm => hv.2 m fun h => hdisj m h (hL m hm)
    have hA' : A.map ℓ₁ = lA := by
      rw [off A fun m hm => List.mem_append_left _ (List.mem_append_left _ hm), hA]
    have hy' : pl.y'.map ℓ₁ = ly := by
      rw [off pl.y' fun m hm => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hm)), hy]
    have hn' : pl.n.map ℓ₁ = ln := by
      rw [off pl.n fun m hm => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hm)), hn]
    have hB' : B.map ℓ₁ = lB := by
      rw [off B fun m hm => List.mem_append_right _ hm, hB]
    simp only [List.map_append, hA', hy', hn', hB']
  rw [rhs]
  -- the side of the composite: the emitted state inserted after the block and capped against it
  rw [List.take_left' (by simp [OState.legWord, hlA]), List.drop_left' (by simp [OState.legWord, hlA])]
  refine sumOver_congr Kt.dim _ fun δ hδ => ?_
  have hδl : δ.length = (stackWord pl.ps).length := hδ.length_eq.symm
  have hz : (st.legWord (pl.y' ++ pl.n)).length = ly.length + ln.length := by
    simp [OState.legWord, hly, hln]
  have e₁ : (ly ++ (ln ++ lB)).drop (st.legWord (pl.y' ++ pl.n)).length = lB := by
    rw [← List.append_assoc]
    exact List.drop_left' (by rw [hz, List.length_append])
  have e₂ : (ly ++ (ln ++ lB)).take (st.legWord (pl.y' ++ pl.n)).length = ly ++ ln := by
    rw [← List.append_assoc]
    exact List.take_left' (by rw [hz, List.length_append])
  have e₃ : (δ.reverse ++ (ly ++ ln)).take ((stackWord pl.ps).length + pl.y'.length) = δ.reverse ++ ly := by
    rw [← List.append_assoc]
    exact List.take_left' (by rw [List.length_append, List.length_reverse, hδl, hly])
  have e₄ : (δ.reverse ++ (ly ++ ln)).drop ((stackWord pl.ps).length + pl.y'.length) = ln := by
    rw [← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, List.length_reverse, hδl, hly])
  rw [e₁, e₂, e₃, e₄]
  ring

section Regions

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)
  (move : LeafAt st.S st.OuterP st.markedP pl.d)

include inv dat move in
/-- The reading of an inner white face after the move, at the original addresses. -/
theorem LeafData.lp_reading {w : WRec D} (hw : w ∈ pl.restW) :
    (st.lpNext Kt move).deco.reading (pullList (move.cut st.C).flag w.ds) = (st.lpDeco pl).reading w.ds := by
  rw [OState.lpNext, OState.onCut_reading _ _ _ rfl, pullList_map_of_surv _ fun x hx =>
    dat.surv_restFaces inv move (List.mem_append_left _ (List.mem_map_of_mem hw)) hx]
  rfl

include inv dat in
/-- **The legs read by the face beyond the stem after the move are distinct and apart from the second sides of the
stack.** -/
theorem LeafData.beyond_legs {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) {A B : List Item}
    (h₁ : st.deco.reading L = A ++ (stackSecond pl.ps).map Sum.inl ++ B) :
    (itemLegs A ++ (pl.y' ++ pl.n) ++ itemLegs B).Nodup ∧ (stackSecond pl.ps).Nodup ∧
      ∀ m ∈ stackSecond pl.ps, m ∉ itemLegs A ++ (pl.y' ++ pl.n) ++ itemLegs B := by
  have nd := inv.reading_legs_nodup hL
  rw [h₁, itemLegs_append, itemLegs_append, itemLegs_map_inl] at nd
  have legsL := inv.reading_legs hL
  rw [h₁, itemLegs_append, itemLegs_append, itemLegs_map_inl] at legsL
  have ndb : (stackSecond pl.ps).Nodup := (List.nodup_append.mp (dat.del_nodup inv)).1
  have ndAB := List.nodup_append.mp nd
  have ndA := List.nodup_append.mp ndAB.1
  have offN : ∀ m ∈ itemLegs A ++ itemLegs B, m ∉ pl.y' ++ pl.n := fun m hm h => by
    refine dat.fresh m h (legsL m ?_)
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_left _ (List.mem_append_left _ hm)
    · exact List.mem_append_right _ hm
  refine ⟨?_, ndb, fun m hm h => ?_⟩
  · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨ndA.1, dat.nodup, fun x hx y hy e =>
      offN x (List.mem_append_left _ hx) (by rw [e]; exact hy)⟩, ndAB.2.1, fun x hx y hy e => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact ndAB.2.2 x (List.mem_append_left _ hx) y hy e
    · exact offN y (List.mem_append_right _ hy) (by rw [← e]; exact hx)
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ndA.2.2 m h m hm rfl
      · exact dat.fresh m h (dat.del_legs inv m (List.mem_append_left _ hm))
    · exact ndAB.2.2 m (List.mem_append_right _ hm) m h rfl

include inv dat move in
/-- **The inner region maps after the move are plane**, when the emitted state is. -/
theorem LeafData.lp_region_mem (hE : pl.EmitMem st Kt PM) : ∀ w ∈ (st.lpNext Kt move).whites,
    PM.mem ((st.lpNext Kt move).legWord (itemLegs ((st.lpNext Kt move).deco.reading w.ds))) w.R := by
  intro w' hw'
  change w' ∈ (st.lpWhitesD pl Kt).map (fun w => (⟨pullList (move.cut st.C).flag w.ds, w.R⟩ : WRec _)) at hw'
  obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp hw'
  unfold OState.lpWhitesD at hw₁
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw₁
  dsimp only
  change PM.mem (st.legWord (itemLegs ((st.lpNext Kt move).deco.reading (pullList (move.cut st.C).flag w.ds)))) _
  rw [dat.lp_reading inv move hw]
  have hwS : w ∈ st.whites := by rw [dat.whites]; exact List.mem_cons_of_mem _ hw
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_left _ (List.mem_map_of_mem hwS)
  by_cases hk : st.lpKi pl ∈ w.ds
  · rw [ite_eq_left hk]
    obtain ⟨A, B, h₁, h₂⟩ := dat.reading_beyond inv hL hk
    obtain ⟨hnd, hdd, hdisj⟩ := dat.beyond_legs inv hL h₁
    rw [h₂, h₁]
    simp only [itemLegs_append, itemLegs_map_inl]
    refine st.lpCompose_mem pl Kt PM ?_ hE (inv.stack_first dat.mem_h).2 hnd hdd hdisj
    have := inv.region_mem w hwS
    rw [h₁] at this
    simpa only [itemLegs_append, itemLegs_map_inl] using this
  · rw [ite_eq_right hk, inv.lpReading_same hL hk]
    exact inv.region_mem w hwS

include inv dat move in
/-- **The inner white faces after the move read no mark.** -/
theorem LeafData.lp_inner_marks : ∀ w ∈ (st.lpNext Kt move).whites,
    Sum.inr markOne ∉ (st.lpNext Kt move).deco.reading w.ds ∧
      Sum.inr markTwo ∉ (st.lpNext Kt move).deco.reading w.ds := by
  intro w' hw'
  change w' ∈ (st.lpWhitesD pl Kt).map (fun w => (⟨pullList (move.cut st.C).flag w.ds, w.R⟩ : WRec _)) at hw'
  obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp hw'
  unfold OState.lpWhitesD at hw₁
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw₁
  dsimp only
  rw [dat.lp_reading inv move hw]
  have hwS : w ∈ st.whites := by rw [dat.whites]; exact List.mem_cons_of_mem _ hw
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_left _ (List.mem_map_of_mem hwS)
  have old := inv.inner_marks w hwS
  by_cases hk : st.lpKi pl ∈ w.ds
  · obtain ⟨A, B, h₁, h₂⟩ := dat.reading_beyond inv hL hk
    rw [h₁] at old
    rw [h₂]
    exact ⟨inr_not_mem_replace old.1 (inr_not_mem_map_inl _ _), inr_not_mem_replace old.2 (inr_not_mem_map_inl _ _)⟩
  · rw [inv.lpReading_same hL hk]
    exact old

end Regions

end SymPlGH.Decision.Even.Open
