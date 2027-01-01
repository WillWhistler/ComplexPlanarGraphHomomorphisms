module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafRest
public import SymPlGH.Paper.Section14RecordMoveShadedLeafSetup
public import SymPlGH.Paper.Section14RecordMoveShadedTreesFinal
public import SymPlGH.Paper.Section14RecordMoveM2DenotesFringes
public import SymPlGH.Paper.Section14RecordMoveM2DenotesGhosts

/-!
# The vertex records after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

Away from the final digon the library's state after the black leaf petal has the record of the hub first, then the
other records read on the surviving darts (`SLCase.Valid.next_verts`): the record of the leaf loses all its darts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

/-! ## Lists with two marked places -/

theorem eraseIdx_eq_filter_sl {α : Type} (p : α → Bool) :
    ∀ (l : List α) (j : ℕ), (∀ k (hk : k < l.length), p l[k] = false ↔ k = j) → l.eraseIdx j = l.filter p
  | [], _, _ => rfl
  | a :: l, 0, h => by
    have ha : p a = false := (h 0 (by simp)).2 rfl
    have hl : ∀ x ∈ l, p x = true := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have := h (k + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      cases hp : p l[k] <;> simp_all
    simp only [List.eraseIdx_cons_zero, List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
    exact (List.filter_eq_self.mpr hl).symm
  | a :: l, j + 1, h => by
    have ha : p a = true := by
      have := h 0 (by simp)
      simp only [List.getElem_cons_zero] at this
      cases hp : p a <;> simp_all
    simp only [List.eraseIdx_cons_succ, List.filter_cons, ha, ↓reduceIte]
    congr 1
    refine eraseIdx_eq_filter_sl p l j fun k hk => ?_
    have := h (k + 1) (by simp; omega)
    simpa using this

theorem set_perm_filter_sl {α : Type} (p : α → Bool) (x : α) :
    ∀ (l : List α) (i : ℕ), i < l.length → (∀ k (hk : k < l.length), p l[k] = false ↔ k = i) →
      (l.set i x).Perm (x :: l.filter p)
  | [], _, hi, _ => absurd hi (by simp)
  | a :: l, 0, _, h => by
    have ha : p a = false := (h 0 (by simp)).2 rfl
    have hl : ∀ y ∈ l, p y = true := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      have := h (k + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      cases hp : p l[k] <;> simp_all
    simp only [List.set_cons_zero, List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
    rw [List.filter_eq_self.mpr hl]
  | a :: l, i + 1, hi, h => by
    have ha : p a = true := by
      have := h 0 (by simp)
      simp only [List.getElem_cons_zero] at this
      cases hp : p a <;> simp_all
    simp only [List.set_cons_succ, List.filter_cons, ha, ↓reduceIte]
    have ih := set_perm_filter_sl p x l i (by simpa using hi) fun k hk => by
      have := h (k + 1) (by simp; omega)
      simpa using this
    exact (ih.cons a).trans (List.Perm.swap x a _)

/-- **A list with one place replaced and another removed** is, up to order, the new entry and the entries off the
two places. -/
theorem set_eraseIdx_perm_sl {α : Type} (p : α → Bool) (x : α) :
    ∀ (l : List α) (i j : ℕ), i < l.length → j < l.length → i ≠ j →
      (∀ k (hk : k < l.length), p l[k] = false ↔ k = i ∨ k = j) →
      ((l.set i x).eraseIdx j).Perm (x :: l.filter p)
  | [], _, _, hi, _, _, _ => absurd hi (by simp)
  | a :: l, 0, 0, _, _, hij, _ => absurd rfl hij
  | a :: l, 0, j + 1, _, hj, _, h => by
    have ha : p a = false := (h 0 (by simp)).2 (.inl rfl)
    simp only [List.set_cons_zero, List.eraseIdx_cons_succ, List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
    rw [eraseIdx_eq_filter_sl p l j fun k hk => by
      have := h (k + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]; omega]
  | a :: l, i + 1, 0, hi, _, _, h => by
    have ha : p a = false := (h 0 (by simp)).2 (.inr rfl)
    simp only [List.set_cons_succ, List.eraseIdx_cons_zero, List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
    exact set_perm_filter_sl p x l i (by simpa using hi) fun k hk => by
      have := h (k + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]; omega
  | a :: l, i + 1, j + 1, hi, hj, hij, h => by
    have ha : p a = true := by
      have := h 0 (by simp)
      simp only [List.getElem_cons_zero] at this
      cases hp : p a <;> simp_all
    simp only [List.set_cons_succ, List.eraseIdx_cons_succ, List.filter_cons, ha, ↓reduceIte]
    have ih := set_eraseIdx_perm_sl p x l i j (by simpa using hi) (by simpa using hj) (by omega) fun k hk => by
      have := h (k + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]; omega
    exact (ih.cons a).trans (List.Perm.swap x a _)

/-! ## The records of the library's state -/

section State

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {D : Type} [Fintype D] [DecidableEq D] {st : OState D}

/-- A record whose root survives a cut is read on the cut. -/
theorem pullTo_of_root_sl {E : Type} (f : E ↪ D) (v : VRec D) (a : E) (ha : f a = v.root) :
    v.pullTo f = some ⟨a, pullList f v.ds, v.tree⟩ := by
  unfold VRec.pullTo
  rw [← ha, pullList_cons_image]

/-- **The normalized lifted state of a case keeps the invariant of the state.** -/
theorem SLCase.Valid.stateInv (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds])
    {c : D} (spot : LiftSpot st ds c) {y : D} (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y) {k : SLCase D}
    (h : SLCase.Valid Kt st c y k) : StateInv Kt letters decs PM k.S₀ := by
  have hst := OState.openInv_liftAt hu hp spot
  have mv := spot.leafAt hu move hcd
  have key : ∀ s : Bool, StateInv Kt letters decs PM ((st.liftAt c).blNorm y s) := fun s =>
    hst.inv.blNorm (by rw [mv.colour_blE (st.liftAt c).C s]; exact hb)
  cases h <;> exact key _

/-- The record of the hub before the cut: `x` when the leaf lies on the shore `R`, `y` when on `L`. -/
def SLCase.hubRec (Kt : OpenKit) (k : SLCase D) : VRec D :=
  if k.s then k.S₀.bbX' k.pl Kt else k.S₀.bbY' k.pl Kt

/-- **The records of the library's state after the move, away from the final digon**: the record of the hub, read on
the surviving darts, then the other records read on them; every dart of the other records survives. -/
theorem SLCase.Valid.next_verts {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (inv : StateInv Kt letters decs PM k.S₀)
    (hdeg : st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y) :
    ∃ a, (k.next Kt).verts = a :: k.pl.restV.filterMap (VRec.pullTo (k.move₁.cut k.S₀.C).flag) ∧
      (SLCase.hubRec Kt k).pullTo (k.move₁.cut k.S₀.C).flag = some a ∧
      (k.move₁.cut k.S₀.C).flag a.root = (SLCase.hubRec Kt k).root ∧
      ∀ v ∈ k.pl.restV, ∀ z ∈ v.root :: v.ds, ∃ e, (k.move₁.cut k.S₀.C).flag e = z := by
  have hv : ∀ (S₀ : OState D) (pl : BBPlan D) (s : Bool)
      (m : LeafAt S₀.S S₀.OuterP S₀.markedP (S₀.blU pl s)) (ws : List (WRec D)) (ps : List (Piece D))
      (om : List ℕ → ℂ),
      (SLCase.next Kt ⟨S₀, pl, s, m, ws, ps, om⟩).verts =
        (S₀.bbX' pl Kt :: S₀.bbY' pl Kt :: pl.restV).filterMap (VRec.pullTo (m.cut S₀.C).flag) :=
    fun _ _ _ _ _ _ _ => rfl
  have bd : ∀ (S₀ : OState D) (pl : BBPlan D) (m : LeafAt S₀.S S₀.OuterP S₀.markedP (S₀.blU pl false))
      (ws : List (WRec D)) (ps : List (Piece D)) (om : List ℕ → ℂ), StateInv Kt letters decs PM S₀ →
      BDCore S₀ pl → ∃ a, (SLCase.next Kt ⟨S₀, pl, false, m, ws, ps, om⟩).verts =
        a :: pl.restV.filterMap (VRec.pullTo (m.cut S₀.C).flag) ∧
        (S₀.bbY' pl Kt).pullTo (m.cut S₀.C).flag = some a ∧ (m.cut S₀.C).flag a.root = (S₀.bbY' pl Kt).root ∧
        ∀ v ∈ pl.restV, ∀ z ∈ v.root :: v.ds, ∃ e, (m.cut S₀.C).flag e = z := by
    intro S₀ pl m ws ps om inv dat
    have hK := dat.toBL.leafCut inv m
    have hx : (S₀.bbX' pl Kt).pullTo (m.cut S₀.C).flag = none := by
      have e : pullList (m.cut S₀.C).flag ((S₀.bbX' pl Kt).root :: (S₀.bbX' pl Kt).ds) = [] := dat.pull_x inv hK
      unfold VRec.pullTo
      rw [e]
    obtain ⟨a₀, ha₀⟩ := dat.toYBig.surv_y inv hK List.mem_cons_self
    refine ⟨_, ?_, pullTo_of_root_sl _ _ a₀ ha₀, ha₀, fun v hv z hz => dat.toEnds.surv_rest inv hK hv hz⟩
    rw [hv, List.filterMap_cons_none hx, List.filterMap_cons_some (pullTo_of_root_sl _ _ a₀ ha₀)]
  have ly : ∀ (S₀ : OState D) (pl : BBPlan D) (m : LeafAt S₀.S S₀.OuterP S₀.markedP (S₀.blU pl true))
      (ws : List (WRec D)) (ps : List (Piece D)) (om : List ℕ → ℂ), StateInv Kt letters decs PM S₀ →
      LYCore S₀ pl → ∃ a, (SLCase.next Kt ⟨S₀, pl, true, m, ws, ps, om⟩).verts =
        a :: pl.restV.filterMap (VRec.pullTo (m.cut S₀.C).flag) ∧
        (S₀.bbX' pl Kt).pullTo (m.cut S₀.C).flag = some a ∧ (m.cut S₀.C).flag a.root = (S₀.bbX' pl Kt).root ∧
        ∀ v ∈ pl.restV, ∀ z ∈ v.root :: v.ds, ∃ e, (m.cut S₀.C).flag e = z := by
    intro S₀ pl m ws ps om inv dat
    have hK := dat.toBL.leafCut inv m
    obtain ⟨a₀, ha₀⟩ := dat.toXBig.surv_x inv hK List.mem_cons_self
    refine ⟨_, ?_, pullTo_of_root_sl _ _ a₀ ha₀, ha₀, fun v hv z hz => dat.toEnds.surv_rest inv hK hv hz⟩
    rw [hv, List.filterMap_cons_some (pullTo_of_root_sl _ _ a₀ ha₀), List.filterMap_cons_none (dat.pullTo_y inv hK)]
  cases h with
  | lx pl he fresh move₁ dat => exact bd _ _ _ _ _ _ inv dat.toBDCore
  | lxo pl he fresh move₁ dat w L hWo => exact bd _ _ _ _ _ _ inv dat
  | ly pl he fresh move₁ dat => exact ly _ _ _ _ _ _ inv dat.toLYCore
  | lyo pl he fresh move₁ dat w L hWo => exact ly _ _ _ _ _ _ inv dat
  | lyd pl he fresh move₁ dat =>
    exfalso
    apply hdeg
    have hS : ((st.liftAt c).blNorm y true).S = st.S := rfl
    have hrx := dat.rx_eq inv
    unfold OState.bbRx OState.bbH₂ at hrx
    have hy : st.S.right y = ((st.liftAt c).blNorm y true).bbRe₂ pl := by
      rw [← he]; rfl
    rw [hy]
    have h2 := congrArg (fun z => st.S.left (st.S.left z)) hrx
    simp only [hS] at h2
    change st.S.left (st.S.left (st.S.left⁻¹ (st.S.left⁻¹ _))) = _ at h2
    simp only [Equiv.apply_symm_apply, Equiv.Perm.inv_def] at h2
    exact h2.symm

end State

/-! ## The vertex trees of the record off the two ends -/

section Record

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {D : Type} [Fintype D] [DecidableEq D] {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}

/-- **The entries of the vertex trees off the two ends of the bigon at `d`.** -/
def slRestP (r : Record) (d : ℕ) (w : ℕ × RTree) : Bool :=
  !decide (r.graph.SameCycle r.graph.L w.1 (r.graph.sbE₁ d)) &&
    !decide (r.graph.SameCycle r.graph.L w.1 (r.graph.sbE₂ d))

theorem uinv_verts_nodup_sl (hu : UInv Kt letters decs PM st) : st.verts.Nodup := by
  have flat : (st.verts.map fun v => v.root :: v.ds).flatten.Nodup := by
    have h := hu.records.vertNodup
    rw [List.flatMap_def, List.map_map] at h
    exact h
  have lists : (st.verts.map fun v => v.root :: v.ds).Nodup := by
    refine nodup_of_flatten_nodup flat fun L hL => ?_
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hL
    exact List.cons_ne_nil _ _
  exact lists.of_map _

/-- **The entry of the vertex trees at the root of a state record is on the cycle of a dart** exactly when the
record holds the dart. -/
theorem sl_sameCycle_iff (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {v : VRec D}
    (hv : v ∈ st.verts) {i : ℕ} (hi : (e v.root).val = i) (z : D) :
    r.graph.SameCycle r.graph.L i (e z).val ↔ z ∈ v.root :: v.ds := by
  obtain ⟨-, ⟨hL, -⟩, -⟩ := hd
  subst hi
  constructor
  · intro h
    have hf : ∀ z, r.graph.L (e z).val = (e (st.S.left z)).val := fun z => (hL z).symm
    exact uinv_mem_vert_of_sameCycle hu hv (sameCycle_of_read' e hf h)
  · intro h
    have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
      hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
    exact sameCycle_code_of_left e hL (Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self h))

/-- **Only the entry that the move finds at a dart is on the cycle of the dart.** -/
theorem sl_findIdx_unique (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (z : D) (i : ℕ)
    (hi : i < r.vertexTrees.length) :
    r.graph.SameCycle r.graph.L r.vertexTrees[i].1 (e z).val ↔
      i = r.vertexTrees.findIdx fun w => decide (r.graph.SameCycle r.graph.L w.1 (e z).val) := by
  set p : ℕ × RTree → Bool := fun w => decide (r.graph.SameCycle r.graph.L w.1 (e z).val) with hp
  constructor
  · intro h
    have hd' := hd
    obtain ⟨-, ⟨-, -, -, -, -, ⟨vs, hvs, hF⟩, -⟩, -⟩ := hd'
    have hlen := hF.length_eq
    have hex : ∃ w ∈ r.vertexTrees, p w = true := ⟨_, List.getElem_mem hi, by simpa [hp] using h⟩
    have hlt : r.vertexTrees.findIdx p < r.vertexTrees.length := List.findIdx_lt_length_of_exists hex
    have hpw : p r.vertexTrees[r.vertexTrees.findIdx p] = true := List.findIdx_getElem (w := hlt)
    have mem : ∀ m (hm : m < r.vertexTrees.length), r.graph.SameCycle r.graph.L r.vertexTrees[m].1 (e z).val →
        z ∈ (vs[m]'(hlen ▸ hm)).root :: (vs[m]'(hlen ▸ hm)).ds := by
      intro m hm hs
      have hR := (List.forall₂_iff_get.mp hF).2 m (hlen ▸ hm) hm
      simp only [List.get_eq_getElem] at hR
      exact (sl_sameCycle_iff hd hu (hvs.mem_iff.mp (List.getElem_mem _)) hR.1 z).mp hs
    have h₁ := mem i hi h
    have h₂ := mem _ hlt (by simpa [hp] using hpw)
    have heq := uinv_vert_unique hu (hvs.mem_iff.mp (List.getElem_mem _)) (hvs.mem_iff.mp (List.getElem_mem _)) h₁ h₂
    exact ((hvs.nodup_iff.mpr (uinv_verts_nodup_sl hu)).getElem_inj_iff).mp heq
  · intro h
    have hlt : r.vertexTrees.findIdx p < r.vertexTrees.length := h ▸ hi
    have hpw : p r.vertexTrees[r.vertexTrees.findIdx p] = true := List.findIdx_getElem (w := hlt)
    subst h
    simpa [hp] using hpw

/-- **The entries off the two ends of the bigon are those at the places other than `ix` and `iy`.** -/
theorem sl_restP_iff (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {y : D}
    (ha : Applies r .shadedLeaf (e y).val) (i : ℕ) (hi : i < r.vertexTrees.length) :
    slRestP r (e y).val r.vertexTrees[i] = false ↔ i = (r.sbParts (e y).val).ix ∨ i = (r.sbParts (e y).val).iy := by
  obtain ⟨y', y₁, -, -, -, -, -, he₁, -, -⟩ := sl_bigon_of_applies hd hu ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have he₂ : r.graph.sbE₂ (e y).val = (e (facePerm st.S y₁)).val := by
    rw [sb_enum_face hL hR, he₁]; rfl
  have hx := sl_findIdx_unique hd hu y₁ i hi
  have hy := sl_findIdx_unique hd hu (facePerm st.S y₁) i hi
  rw [he₁] at hx
  rw [← he₂] at hy
  unfold slRestP
  show _ ↔ i = r.vertexTrees.findIdx (fun v => decide (r.graph.SameCycle r.graph.L v.1 (r.graph.sbE₁ (e y).val))) ∨
    i = r.vertexTrees.findIdx (fun v => decide (r.graph.SameCycle r.graph.L v.1 (r.graph.sbE₂ (e y).val)))
  rw [← hx, ← hy]
  simp only [Bool.and_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq]

/-- **A state record is off the two ends of the bigon exactly when its entry is.** -/
theorem sl_restP_state (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {y : D}
    (ha : Applies r .shadedLeaf (e y).val) (s : Bool) {v : VRec D} (hv : v ∈ st.verts) (w : ℕ × RTree)
    (hw : (e v.root).val = w.1) :
    (!recordHas (blE st.S y s) v && !recordHas (facePerm st.S (blE st.S y s)) v) = slRestP r (e y).val w := by
  obtain ⟨y', y₁, hy, hyd, -, -, -, he₁, -, hcase⟩ := sl_bigon_of_applies hd hu ha
  have hyy : y' = y := e.injective (Fin.ext hyd)
  subst hyy
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have hfy : facePerm st.S y' = st.S.right (st.S.left y') := hy.2.2.1
  have hff : facePerm st.S (facePerm st.S y') = y' := by
    rw [hfy]
    show st.S.left (st.S.right (st.S.right (st.S.left y'))) = y'
    rw [st.C.pairInvolutive]; exact hy.1.second_to_first
  have he₂ : r.graph.sbE₂ (e y').val = (e (facePerm st.S y₁)).val := by
    rw [sb_enum_face hL hR, he₁]; rfl
  have hc : ∀ z, decide (r.graph.SameCycle r.graph.L w.1 (e z).val) = recordHas z v := by
    intro z
    unfold recordHas
    exact Bool.eq_iff_iff.mpr (by simpa using sl_sameCycle_iff hd hu hv hw z)
  unfold slRestP
  rw [← he₁, he₂, hc, hc]
  have hb : blE st.S y' s = if s then facePerm st.S y' else y' := by
    unfold blE; rw [hfy]
  rw [hb]
  rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, hff] <;>
    exact Bool.and_comm _ _

/-- **A vertex tree of a state record stands for the same tree after the move**, on any extension of the program
and the naming after the move: its legs are no legs of the hanging trees of the bigon. -/
theorem sl_vert_keep (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) {y : D}
    (ha : Applies r .shadedLeaf (e y).val) {v : VRec D} (hv : v ∈ st.verts) {w : ℕ × RTree}
    (hw : w ∈ r.vertexTrees) {sd : Bool} (hm : CTree.Matches Kt sd v.tree (w.2.toCTree r.program nm))
    (zpx zpy zLx zLy : List ℕ) (more : WordProgram) :
    w.2.toCTree (r.program ++ more) (slNaming r (e y).val nm zpx zpy zLx zLy) = w.2.toCTree r.program nm := by
  obtain ⟨y', y₁, -, hyd, -, -, -, he₁, -, -⟩ := sl_bigon_of_applies hd hu ha
  have hyy : y' = y := e.injective (Fin.ext hyd)
  subst hyy
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, hC, -⟩, -⟩ := hd'
  have hF : ∀ v, (e (facePerm st.S v)).val = r.graph.F (e v) := sb_enum_face hL hR
  have hJ : (r.sbParts (e y').val).J = (r.stretches.lookup (e (facePerm st.S y₁)).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₂ (e y').val)).getD [] = _
    rw [hF, he₁]; rfl
  have hI' : (r.sbParts (e y').val).I = (r.stretches.lookup (e y₁).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₁ (e y').val)).getD [] = _
    rw [he₁]
  have hJI : stretchLegs r.program nm ((r.sbParts (e y').val).J ++ (r.sbParts (e y').val).I) =
      st.deco.fringeLegs (facePerm st.S y₁) ++ st.deco.fringeLegs y₁ := by
    rw [stretchLegs_append, hJ, hI', stretchLegs_lookup hd, stretchLegs_lookup hd]
  have hwt : w.2 ∈ r.trees := by
    unfold Record.trees
    exact List.mem_append_left _ (List.mem_map_of_mem hw)
  refine sl_toCTree_keep (hI := hrun) (d := (e y').val) (nm := nm) (zpx := zpx) (zpy := zpy) (zLx := zLx)
    (zLy := zLy) more hwt fun n hn hnJI => ?_
  have hnv : n ∈ v.tree.legs := by
    rw [CTree.legs_eq_items, hm.1.1, ← CTree.legs_eq_items]; exact hn
  rw [hJI] at hnJI
  have side : ∀ z : D, n ∈ st.deco.fringeLegs z → False := by
    intro z hz
    by_cases hb : z ∈ st.blacks.flatten
    · exact vert_fringe_disjoint hu hv hb hnv hz
    · have hw' : st.C.faceColour z = false := by
        cases hcol : st.C.faceColour z
        · rfl
        · exact absurd ((mem_blacks_iff_m2d hu _).mpr hcol) hb
      rw [deco_fringeLegs_m2d, show st.fringes z = [] from fringes_nil_of_white hd hrun hw'] at hz
      simp at hz
  rcases List.mem_append.mp hnJI with h₁ | h₁
  · exact side _ h₁
  · exact side _ h₁

/-- **The dart `e₁` of the plan is the dart of the bigon that the record numbers `sbE₁`**, and the shore of the tip
is the shore of the case. -/
theorem SLCase.Valid.e₁_enum {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (ha : Applies r .shadedLeaf (e y).val) :
    (e k.pl.e₁).val = r.graph.sbE₁ (e y).val ∧ k.s = st.C.shore y := by
  obtain ⟨y', y₁, hy, hyd, -, -, hsh₁, he₁, -, hcase⟩ := sl_bigon_of_applies hd hu ha
  have hyy : y' = y := e.injective (Fin.ext hyd)
  subst hyy
  have hfy : facePerm st.S y' = st.S.right (st.S.left y') := hy.2.2.1
  have hff : facePerm st.S (facePerm st.S y') = y' := by
    rw [hfy]
    show st.S.left (st.S.right (st.S.right (st.S.left y'))) = y'
    rw [st.C.pairInvolutive]; exact hy.1.second_to_first
  have hshf : st.C.shore (facePerm st.S y') = !st.C.shore y' := by
    rw [hfy, st.C.shoreAcrossEdge, st.C.shoreAtVertex]
  have lx : ∀ e₁ : D, e₁ = y' → st.C.shore e₁ = false → (e e₁).val = r.graph.sbE₁ (e y').val ∧ false = st.C.shore y' := by
    intro e₁ h₁ h₂
    subst h₁
    rcases hcase with ⟨-, rfl⟩ | ⟨hs, -⟩
    · exact ⟨he₁, h₂.symm⟩
    · rw [h₂] at hs; exact absurd hs (by decide)
  have ly : ∀ e₁ : D, facePerm st.S e₁ = y' → st.C.shore e₁ = false →
      (e e₁).val = r.graph.sbE₁ (e y').val ∧ true = st.C.shore y' := by
    intro e₁ h₁ h₂
    have h₃ : facePerm st.S y' = e₁ := (facePerm st.S).injective (by rw [hff, h₁])
    subst h₃
    have hs : st.C.shore y' = true := by rw [hshf] at h₂; simpa using h₂
    rcases hcase with ⟨hs', -⟩ | ⟨-, rfl⟩
    · rw [hs] at hs'; exact absurd hs' (by decide)
    · exact ⟨he₁, hs.symm⟩
  cases h with
  | lx pl he fresh move₁ dat => exact lx pl.e₁ he dat.shoreX
  | lxo pl he fresh move₁ dat w L hWo => exact lx pl.e₁ he dat.shoreX
  | ly pl he fresh move₁ dat => exact ly pl.e₁ he dat.shoreX
  | lyo pl he fresh move₁ dat w L hWo => exact ly pl.e₁ he dat.shoreX
  | lyd pl he fresh move₁ dat => exact ly pl.e₁ he dat.shoreX

theorem sbRerootAt_root (c : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ) : (sbRerootAt c b v r').1.1 = r' := by
  unfold sbRerootAt
  split_ifs with h
  · exact h
  · rfl

/-- **The root of the hub is numbered by the root of its re-rooted entry**, and the side of the leaf read on the
record is the shore of the case. -/
theorem SLCase.Valid.hub_root {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (ha : Applies r .shadedLeaf (e y).val) :
    (e (SLCase.hubRec Kt k).root).val =
      (if r.graph.slSide (e y).val then (r.sbParts (e y).val).vx else (r.sbParts (e y).val).vy).1.1 ∧
      r.graph.slSide (e y).val = k.s := by
  obtain ⟨he1, hs⟩ := SLCase.Valid.e₁_enum h hd hu ha
  have hS₀ := (SLCase.Valid.base h).1
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, hSh, -⟩, -⟩ := hd'
  have hside : r.graph.slSide (e y).val = k.s := by
    rw [hs, hSh]; rfl
  refine ⟨?_, hside⟩
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  rw [hside]
  unfold SLCase.hubRec
  cases k.s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (r.sbParts (e y).val).vy.1.1 = _ from sbRerootAt_root _ _ _ _]
    show (e (k.S₀.S.left⁻¹ (k.S₀.S.left⁻¹ (k.S₀.S.right k.pl.e₁)))).val = _
    rw [hS₀, ← hLinv, ← hLinv, hR, he1]
    rfl
  · simp only [↓reduceIte]
    rw [show (r.sbParts (e y).val).vx.1.1 = _ from sbRerootAt_root _ _ _ _]
    show (e (k.S₀.S.left⁻¹ (k.S₀.S.left⁻¹ (k.S₀.S.right (facePerm k.S₀.S k.pl.e₁))))).val = _
    rw [hS₀, ← hLinv, ← hLinv, hR, hF, he1]
    rfl

/-! ## The records after the move -/

/-- **The records of the state after the shaded doubled leaf, away from the final digon**: the record of the hub
first, with the root and darts of the library's record of the hub and a tree that cleans like it without dead strips;
then, in some order, records matching the entries of the vertex trees off the two ends of the bigon, renumbered, under
any extension of the program and the naming after the move. -/
theorem SLCase.Valid.final_split {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) (hcl : st.Clean)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (hdeg : st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y)
    (zpx zpy zLx zLy : List ℕ) (more : WordProgram) (e' : k.Dart ≃ Fin (ubCode r.graph (e y)).count)
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph (e y)) (e ((k.move₁.cut k.S₀.C).flag z))) :
    ∃ a u rest, (SLCase.hubRec Kt k).pullTo (k.move₁.cut k.S₀.C).flag = some a ∧
      (k.move₁.cut k.S₀.C).flag a.root = (SLCase.hubRec Kt k).root ∧ (k.final Kt).verts = u :: rest ∧ u.root = a.root ∧ u.ds = a.ds ∧
      u.tree.clean = (CTree.clearDead a.tree.stripMarks).clean ∧
      ∃ vs : List (VRec k.Dart), vs.Perm rest ∧ List.Forall₂ (fun (v : VRec k.Dart) (w : ℕ × RTree) =>
        (e' v.root).val = w.1 ∧ CTree.Matches Kt ((k.final Kt).C.shore v.root) v.tree
          (w.2.toCTree (r.program ++ more) (slNaming r (e y).val nm zpx zpy zLx zLy))) vs
        ((r.vertexTrees.filter (slRestP r (e y).val)).map fun w => (rankBelow (ubKeep r.graph (e y)) w.1, w.2)) := by
  have inv := SLCase.Valid.stateInv hu hp spot hb move hcd h
  obtain ⟨a, hnv, hpa, hra, hsurv⟩ := SLCase.Valid.next_verts h inv hdeg
  have hrest := SLCase.Valid.restV hu h
  set F := (k.move₁.cut k.S₀.C).flag with hFdef
  set lv : VRec D → VRec D := fun v => if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v with hlv
  set sf : VRec k.Dart → VRec k.Dart := fun v => ⟨v.root, v.ds, CTree.stripMarks v.tree⟩ with hsf
  set P : VRec D → Bool := fun v => !recordHas (blE st.S y k.s) v &&
    !recordHas (facePerm st.S (blE st.S y k.s)) v with hP
  have hsv : (k.next Kt).strip.verts = sf a :: (k.pl.restV.filterMap (VRec.pullTo F)).map sf := by
    show (k.next Kt).verts.map sf = _
    rw [hnv]; rfl
  have hfc := final_verts_clean Kt (k.next Kt).strip
  have hvc := clean₃_verts_clean Kt (k.next Kt).strip
  rw [hsv] at hfc hvc
  obtain ⟨u, rest, hu₁, hrestF, e₁⟩ := List.forall₂_cons_left_iff.mp hfc
  have hfin : (k.final Kt).verts = u :: rest := e₁
  have hvc' : List.Forall₂ VClean ((k.pl.restV.filterMap (VRec.pullTo F)).map sf) rest := by
    have : (k.next Kt).strip.clean₃ Kt = k.final Kt := rfl
    rw [this, hfin] at hvc
    exact (List.forall₂_cons.mp hvc).2
  refine ⟨a, u, rest, hpa, hra, hfin, hu₁.1.symm, hu₁.2.1.symm, hu₁.2.2, ?_⟩
  -- the other records
  have hd₀ := hd
  obtain ⟨-, ⟨-, -, -, -, -, ⟨vs₀, hvs₀, hF₀⟩, -⟩, -⟩ := hd₀
  have hF₂ := forall₂_filter_m2d P (slRestP r (e y).val) hF₀ fun v hv w hvw =>
    sl_restP_state hd hu ha k.s (hvs₀.mem_iff.mp hv) w hvw.1
  have hF₃ := forall₂_imp_mem_m2d hF₂ fun v hv w hw hvw => by
    obtain ⟨hv₁, hv₂⟩ := List.mem_filter.mp hv
    obtain ⟨hw₁, -⟩ := List.mem_filter.mp hw
    exact And.intro hvw (And.intro (hvs₀.mem_iff.mp hv₁) (And.intro hv₂ hw₁))
  have hperm : (((vs₀.filter P).map lv).filterMap (VRec.pullTo F)).map sf |>.Perm
      ((k.pl.restV.filterMap (VRec.pullTo F)).map sf) := by
    rw [hrest]
    exact (((hvs₀.filter P).map lv).filterMap _).map _
  have hmemR : ∀ v ∈ st.verts, P v = true → lv v ∈ k.pl.restV := fun v hv hPv => by
    rw [hrest]; exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hv, hPv⟩)
  have hR₁ : List.Forall₂ (fun (x : VRec k.Dart) (w : ℕ × RTree) => (e' x.root).val = w.1 ∧ x.tree.NoGhostStrip ∧
      CTree.Matches Kt ((k.final Kt).C.shore x.root) x.tree
        (w.2.toCTree (r.program ++ more) (slNaming r (e y).val nm zpx zpy zLx zLy)))
      ((((vs₀.filter P).map lv).filterMap (VRec.pullTo F)).map sf)
      ((r.vertexTrees.filter (slRestP r (e y).val)).map fun w => (rankBelow (ubKeep r.graph (e y)) w.1, w.2)) := by
    revert hF₃
    generalize vs₀.filter P = A
    generalize r.vertexTrees.filter (slRestP r (e y).val) = Bs
    intro hF₃
    induction hF₃ with
    | nil => exact .nil
    | @cons v w A Bs hvw _ ih =>
      obtain ⟨⟨hroot, hm⟩, hv, hPv, hw⟩ := hvw
      have hlr : (lv v).root = v.root := by simp only [hlv]; split_ifs <;> rfl
      obtain ⟨y', hy'⟩ := hsurv (lv v) (hmemR v hv hPv) (lv v).root List.mem_cons_self
      rw [hlr] at hy'
      have hpull := pullTo_of_root_sl F (lv v) y' (by rw [hy', hlr])
      simp only [List.map_cons, List.filterMap_cons_some hpull]
      refine .cons ⟨?_, ?_, ?_⟩ ih
      · show (e' y').val = rankBelow (ubKeep r.graph (e y)) w.1
        rw [he', ← hroot]
        exact congrArg _ (congrArg Fin.val (congrArg e hy'))
      · show ((lv v).tree).stripMarks.NoGhostStrip
        have n₁ : markOne ∉ v.tree.leaves := fun h => uinv_leaf_ne_mark hu hv h (Or.inl rfl) rfl
        have n₂ : markTwo ∉ v.tree.leaves := fun h => uinv_leaf_ne_mark hu hv h (Or.inr rfl) rfl
        simp only [hlv]
        split_ifs
        · have hbl : st.black (st.S.left c) = true := by
            have h₁ : st.black (st.S.left c) = !st.black c := by
              unfold OState.black; exact st.C.colour_at_next_vertex (st.S.left c)
            rw [h₁, spot.white]; rfl
          have hk := hu.cname_mark (st.S.left c) hbl
          exact noGhostStrip_liftStrip st v c n₁ n₂ hk.1 hk.2 (hcl.2 v hv)
        · rw [CTree.stripMarks_of_not n₁ n₂]; exact hcl.2 v hv
      · have hs : (k.final Kt).C.shore y' = st.C.shore v.root := by
          rw [(SLCase.final_kept (Kt := Kt) k).2.1, ← hy']
          show (k.move₁.cut k.S₀.C).colouring.shore y' = _
          rw [(k.move₁.cut k.S₀.C).shore y', (SLCase.Valid.base h).2.1]
        show CTree.Matches Kt ((k.final Kt).C.shore y') ((lv v).tree).stripMarks _
        rw [hs, sl_vert_keep hd hu hrun ha hv hw hm zpx zpy zLx zLy more]
        exact hm.of_clean (lift_strip_clean hu spot hv)
  obtain ⟨vs, hvs, hVc⟩ := _root_.SymPlGH.Paper.Section14Record.perm_forall₂ hperm hvc'
  refine ⟨vs, hvs, forall₂_comp_m2d ?_ hR₁ hVc⟩
  intro x w v hx hxv
  obtain ⟨h₁, h₂, h₃⟩ := hx
  obtain ⟨hr, -, hcln⟩ := hxv
  obtain ⟨hcl', -⟩ := hcln h₂
  refine ⟨by rw [hr]; exact h₁, ?_⟩
  rw [hr]
  exact h₃.of_clean hcl'

theorem forall₂_flip_sl {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → List.Forall₂ (flip R) m l
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h t => .cons h (forall₂_flip_sl t)

theorem forall₂_perm_right_sl {α β : Type} {R : α → β → Prop} {l : List α} {m m' : List β}
    (h : List.Forall₂ R l m) (hp : m.Perm m') : ∃ l', l'.Perm l ∧ List.Forall₂ R l' m' := by
  have hf : List.Forall₂ (flip R) m l := forall₂_flip_sl h
  obtain ⟨l', hl', hF⟩ := _root_.SymPlGH.Paper.Section14Record.perm_forall₂ hp.symm hf
  exact ⟨l', hl', forall₂_flip_sl (R := flip R) hF⟩

/-- **The vertex records of the state after the shaded doubled leaf match the vertex trees of the record after the
move**, away from the final digon, once the record of the hub matches the new tree of the hub. -/
theorem SLCase.Valid.final_verts {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) (hcl : st.Clean)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (hdeg : st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y)
    (zpx zpy zLx zLy : List ℕ) (more : WordProgram) (e' : k.Dart ≃ Fin (ubCode r.graph (e y)).count)
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph (e y)) (e ((k.move₁.cut k.S₀.C).flag z)))
    (hhub : ∀ (a : VRec k.Dart) (T : CTree), (SLCase.hubRec Kt k).pullTo (k.move₁.cut k.S₀.C).flag = some a →
      T.clean = (CTree.clearDead a.tree.stripMarks).clean → ∀ sd : Bool,
      CTree.Matches Kt sd T ((r.slHubTree (e y).val).toCTree (r.program ++ more)
        (slNaming r (e y).val nm zpx zpy zLx zLy))) :
    ∃ vs : List (VRec k.Dart), vs.Perm (k.final Kt).verts ∧ List.Forall₂ (fun (v : VRec k.Dart) (w : ℕ × RTree) =>
      (e' v.root).val = w.1 ∧ CTree.Matches Kt ((k.final Kt).C.shore v.root) v.tree
        (w.2.toCTree (r.program ++ more) (slNaming r (e y).val nm zpx zpy zLx zLy))) vs
      (((r.vertexTrees.set (if r.graph.slSide (e y).val then (r.sbParts (e y).val).ix else (r.sbParts (e y).val).iy)
        ((if r.graph.slSide (e y).val then (r.sbParts (e y).val).vx else (r.sbParts (e y).val).vy).1.1,
          r.slHubTree (e y).val)).eraseIdx
            (if r.graph.slSide (e y).val then (r.sbParts (e y).val).iy else (r.sbParts (e y).val).ix)).map
              fun v => (rankBelow (ubKeep r.graph (e y)) v.1, v.2)) := by
  obtain ⟨a, u, rest, hpa, hra, hfin, hur, -, hut, vs, hvs, hF⟩ :=
    SLCase.Valid.final_split h hd hu hrun hcl hp spot hb move hcd ha hdeg zpx zpy zLx zLy more e' he'
  obtain ⟨hroot, -⟩ := SLCase.Valid.hub_root h hd hu ha
  have sh := slShape_of_denotes hd hu hrun ha
  set X : ℕ × RTree := ((if r.graph.slSide (e y).val then (r.sbParts (e y).val).vx else
    (r.sbParts (e y).val).vy).1.1, r.slHubTree (e y).val) with hX
  set rk : ℕ × RTree → ℕ × RTree := fun v => (rankBelow (ubKeep r.graph (e y)) v.1, v.2) with hrk
  have hperm : ((r.vertexTrees.set (if r.graph.slSide (e y).val then (r.sbParts (e y).val).ix else
      (r.sbParts (e y).val).iy) X).eraseIdx (if r.graph.slSide (e y).val then (r.sbParts (e y).val).iy else
        (r.sbParts (e y).val).ix)).Perm (X :: r.vertexTrees.filter (slRestP r (e y).val)) := by
    have hiff := sl_restP_iff hd hu ha
    cases r.graph.slSide (e y).val
    · exact set_eraseIdx_perm_sl _ X _ _ _ sh.iy_lt sh.ix_lt (Ne.symm sh.ix_ne) fun i hi => by
        rw [hiff i hi]; exact Or.comm
    · exact set_eraseIdx_perm_sl _ X _ _ _ sh.ix_lt sh.iy_lt sh.ix_ne fun i hi => hiff i hi
  have hcons : List.Forall₂ (fun (v : VRec k.Dart) (w : ℕ × RTree) =>
      (e' v.root).val = w.1 ∧ CTree.Matches Kt ((k.final Kt).C.shore v.root) v.tree
        (w.2.toCTree (r.program ++ more) (slNaming r (e y).val nm zpx zpy zLx zLy))) (u :: vs)
      (rk X :: (r.vertexTrees.filter (slRestP r (e y).val)).map rk) := by
    refine .cons ⟨?_, hhub a u.tree hpa hut _⟩ hF
    rw [he', hur, hra]
    exact congrArg _ hroot
  obtain ⟨vs', hvs', hF'⟩ := forall₂_perm_right_sl hcons (by
    have := (hperm.map rk).symm
    simpa only [List.map_cons] using this)
  exact ⟨vs', hvs'.trans (by rw [hfin]; exact hvs.cons u), hF'⟩

end Record

end SymPlGH.Paper.Section14Record
