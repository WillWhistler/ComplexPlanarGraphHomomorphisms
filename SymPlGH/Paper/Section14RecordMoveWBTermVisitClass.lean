module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOldEntry

/-!
# The unshaded bigon on records: the sides of the visits read in a face (Theorem 14.10, `The diagram`)

Every side of a visit read in a face after the visit is a side of a cup of that face (`WBVisitKeys.faceCups`), except
the entering side of the first visit and the leaving side of the last (`VisitCtx.enter_class`,
`VisitCtx.leave_class`). The visits have distinct keys (`visit_key_inj`), and the record's visits in host order are
distinct (`VisitCtx.visits_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Keys of the visits -/

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- The key of the crossing of a visit. -/
def visitKey : Visit → ℕ
  | .corner x => V.cornerKey x
  | .fringe e j => V.fringeKey r e j

/-- A visit whose dart numbers lie below the count. -/
def visitOk : Visit → Prop
  | .corner x => x < r.graph.count
  | .fringe e _ => e < r.graph.count

theorem enterOf_key (z : Visit) : (V.enterOf r z).key = V.visitKey r z := by cases z <;> rfl
theorem leaveOf_key (z : Visit) : (V.leaveOf r z).key = V.visitKey r z := by cases z <;> rfl

/-- **The keys of the visits are distinct.** -/
theorem visitKey_inj {z z' : Visit} (hz : visitOk r z) (hz' : visitOk r z')
    (h : V.visitKey r z = V.visitKey r z') : z = z' := by
  cases z with
  | corner x =>
    cases z' with
    | corner x' => simp only [visitKey, cornerKey] at h; congr 1; omega
    | fringe e j =>
      exfalso
      simp only [visitKey, visitOk, cornerKey, fringeKey] at h hz
      have : r.graph.count ≤ r.graph.count * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  | fringe e j =>
    cases z' with
    | corner x' =>
      exfalso
      simp only [visitKey, visitOk, cornerKey, fringeKey] at h hz'
      have : r.graph.count ≤ r.graph.count * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    | fringe e' j' =>
      simp only [visitKey, visitOk, fringeKey] at h hz hz'
      have h' : r.graph.count * (j + 1) + e = r.graph.count * (j' + 1) + e' := by omega
      have hm := congrArg (· % r.graph.count) h'
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hz'] at hm
      subst hm
      have : r.graph.count * (j + 1) = r.graph.count * (j' + 1) := by omega
      have := Nat.eq_of_mul_eq_mul_left (by omega) this
      congr 1; omega

theorem enterOf_inj {z z' : Visit} (hz : visitOk r z) (hz' : visitOk r z')
    (h : (V.enterOf r z).ks = (V.enterOf r z').ks) : z = z' :=
  V.visitKey_inj r hz hz' (by rw [← V.enterOf_key, ← V.enterOf_key]; exact congrArg Prod.fst h)

theorem leaveOf_inj {z z' : Visit} (hz : visitOk r z) (hz' : visitOk r z')
    (h : (V.leaveOf r z).ks = (V.leaveOf r z').ks) : z = z' :=
  V.visitKey_inj r hz hz' (by rw [← V.leaveOf_key, ← V.leaveOf_key]; exact congrArg Prod.fst h)

/-- **An entering side is never a leaving side.** -/
theorem enterOf_ne_leaveOf {z z' : Visit} (hz : visitOk r z) (hz' : visitOk r z') :
    (V.enterOf r z).ks ≠ (V.leaveOf r z').ks := by
  intro h
  have hk : z = z' := V.visitKey_inj r hz hz' (by rw [← V.enterOf_key, ← V.leaveOf_key]; exact congrArg Prod.fst h)
  subst hk
  cases z with
  | corner x =>
    simp only [enterOf, leaveOf, enterItem, leaveItem, RItem.ks, Prod.mk.injEq, Option.some.injEq] at h
    cases hr : isRoot r x <;> simp [hr] at h
  | fringe e j => simp [enterOf, leaveOf, RItem.ks] at h

/-- The keys of the visits lie above the base. -/
theorem visitKey_ge (z : Visit) : V.b ≤ V.visitKey r z := by
  cases z <;> simp [visitKey, cornerKey, fringeKey] <;> omega

end WBVisitKeys

/-- The cups of consecutive visits are cups of the run. -/
theorem tagCups_of_index (r : Record) (V : WBVisitKeys) : ∀ (l : List (ℕ × Visit)) (k : ℕ), k + 1 < l.length →
    ∃ a b, l[k]? = some a ∧ l[k + 1]? = some b ∧ (b.1, (V.leaveOf r a.2, V.enterOf r b.2)) ∈ V.tagCups r l
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: l, 0, _ => ⟨a, b, rfl, rfl, by simp [WBVisitKeys.tagCups]⟩
  | a :: b :: l, k + 1, h => by
    obtain ⟨a', b', h₁, h₂, hm⟩ := tagCups_of_index r V (b :: l) k (by simp at h ⊢; omega)
    refine ⟨a', b', by simpa using h₁, by simpa using h₂, ?_⟩
    unfold WBVisitKeys.tagCups
    exact List.mem_cons_of_mem _ hm

theorem inCups_of_mem {C : List (RItem × RItem)} {cp : RItem × RItem} (h : cp ∈ C) :
    WBVisitKeys.inCups C cp.1 = true ∧ WBVisitKeys.inCups C cp.2 = true :=
  ⟨List.any_eq_true.mpr ⟨cp, h, by simp⟩, List.any_eq_true.mpr ⟨cp, h, by simp⟩⟩

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

theorem visits_ok {p : ℕ × Visit} (hp : p ∈ V.visitTagged r) : WBVisitKeys.visitOk r p.2 := by
  rw [c.visitTagged_eq] at hp
  obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hp
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  unfold stateGroup at hz
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hz; exact (e y).isLt
  · split at hz
    · simp only [List.mem_singleton] at hz; subst hz; exact (e _).isLt
    · simp at hz

/-- **The visits of the record in host order are distinct.** -/
theorem visits_nodup : ((V.visitTagged r).map Prod.snd).Nodup := by
  rw [c.visitTagged_eq, List.map_flatMap]
  simp only [List.map_map, Function.comp_def, List.map_id']
  have hnd := c.vf.hostCycle.nodup
  refine List.nodup_flatMap.mpr ⟨fun y _ => ?_, hnd.pairwise_of_forall_ne fun y hy y' hy' hne => ?_⟩
  · unfold stateGroup
    refine List.nodup_append.mpr ⟨(List.nodup_range).map fun a b h => by cases h; rfl, ?_, ?_⟩
    · split <;> simp
    · intro a ha b hb hab
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      split at hb
      · simp only [List.mem_singleton] at hb; subst hb; cases hab
      · simp at hb
  · intro z hz hz'
    unfold stateGroup at hz hz'
    rcases List.mem_append.mp hz with hz | hz <;> rcases List.mem_append.mp hz' with hz' | hz'
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hz
      obtain ⟨j', -, h⟩ := List.mem_map.mp hz'
      simp only [Visit.fringe.injEq] at h
      exact hne (e.injective (Fin.ext h.1.symm))
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hz
      split at hz' <;> simp at hz'
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hz'
      split at hz <;> simp at hz
    · split at hz
      · split at hz'
        · simp only [List.mem_singleton] at hz hz'
          rw [hz] at hz'
          simp only [Visit.corner.injEq] at hz'
          have := e.injective (Fin.ext hz')
          exact hne (by rw [← t.C.pairInvolutive y, ← t.C.pairInvolutive y', this])
        · simp at hz'
      · simp at hz

/-- **A cup of consecutive visits lies in a face** across the edge of the later visit. -/
theorem faceCups_mem {f : List ℕ × List (List RItem) × ℕ} {p : ℕ × (RItem × RItem)}
    (hp : p ∈ V.tagCups r (V.visitTagged r)) {y : Dt} (hy : p.1 = (e y).val)
    (hyD : t.S.right y ∈ dartsOf e f.1) : p.2 ∈ V.faceCups r f := by
  unfold WBVisitKeys.faceCups
  refine List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
  refine List.any_eq_true.mpr ⟨(e (t.S.right y)).val, (visit_mem_dartsOf e f.1 _).mp hyD, ?_⟩
  rw [c.R_enum, t.C.pairInvolutive, hy]; simp

/-- **The walk back from the dart after the last visit of `ya`** reaches the edge `yb` of the next visit, across the
ghost roots of the edges between. -/
theorem chain_next {pre mid post : List Dt} {ya yb : Dt} (hL : pl.L = pre ++ ya :: mid ++ yb :: post)
    (hmid : ∀ x ∈ mid, stateGroup t r e pl.csd x = []) {P : Dt}
    (hFP : (facePerm t.S)⁻¹ P = t.S.right (facePerm t.S ya)) :
    ((facePerm t.S)⁻¹ ^ (mid.length + 1)) P = t.S.right yb := by
  set F := facePerm t.S with hF
  have hmidL : ∀ x ∈ mid, x ∈ pl.L := fun x hx => by rw [hL]; simp [hx]
  set M := mid ++ [yb] with hM
  have hLM : pl.L = pre ++ ya :: M ++ post := by rw [hL, hM]; simp
  have hsucc : ∀ s (hs : s ≤ mid.length), F ((ya :: M)[s]'(by simp [hM]; omega)) = M[s]'(by simp [hM]; omega) := by
    intro s hs
    have hcl := c.vf.hostCycle
    have hlen : pre.length + s + 1 < pl.L.length := by rw [hLM]; simp [hM]; omega
    have := SymPlGH.Decision.Even.Open.IsCycleList.getElem_succ hcl (pre.length + s) hlen
    have e₁ : pl.L[pre.length + s]'(by omega) = (ya :: M)[s]'(by simp [hM]; omega) := by
      simp only [hLM, List.append_assoc]
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem_append_left (by simp [hM]; omega)]
    have e₂ : pl.L[pre.length + s + 1]'hlen = M[s]'(by simp [hM]; omega) := by
      simp only [hLM, List.append_assoc]
      rw [List.getElem_append_right (by omega)]
      simp only [show pre.length + s + 1 - pre.length = s + 1 by omega]
      rw [List.getElem_append_left (by simp [hM]; omega)]
      simp
    rw [← e₁, ← e₂]
    exact this
  have hgm : ∀ s (hs : s < mid.length), ∃ v ∈ t.verts, v.root = t.S.right (mid[s]) ∧ v.tree = .copy .nil := by
    intro s hs
    have hx : mid[s] ∈ mid := List.getElem_mem hs
    have hcs : pl.csd (t.S.right mid[s]) = none := by
      have := hmid _ hx
      unfold stateGroup at this
      cases h : pl.csd (t.S.right mid[s]) with
      | none => rfl
      | some _ => simp [h] at this
    exact c.ghost_of_unvisited (hmidL _ hx) (c.right_ne_q hL (List.mem_cons_of_mem _ hx)) hcs
  have hchain : ∀ s (hs : s ≤ mid.length), (F⁻¹ ^ (s + 1)) P = t.S.right (M[s]'(by simp [hM]; omega)) := by
    intro s hs
    induction s with
    | zero =>
      rw [zero_add, pow_one, hFP]
      congr 1
      exact hsucc 0 (Nat.zero_le _)
    | succ s ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have hMs : M[s]'(by simp [hM]; omega) = mid[s]'(by omega) := by
        simp only [hM]; rw [List.getElem_append_left]
      obtain ⟨v, hv, hvr, hvt⟩ := hgm s (by omega)
      obtain ⟨hl, -⟩ := c.ghost_shape hv hvt
      rw [hvr] at hl
      rw [hMs, facePerm_inv_apply, hl]
      congr 1
      have := hsucc (s + 1) hs
      simp only [List.getElem_cons_succ] at this
      rw [hMs] at this
      exact this
  rw [hchain mid.length le_rfl]; simp [hM]

/-- The dart where the last visit of an edge other than the last is read last, one step back. -/
theorem leaveDart_step {pre mid post : List Dt} {ya yb : Dt} (hL : pl.L = pre ++ ya :: mid ++ yb :: post) :
    (facePerm t.S)⁻¹ (if (pl.csd (t.S.right ya)).isSome then t.S.left (t.S.left (t.S.right ya)) else t.S.right ya) =
      t.S.right (facePerm t.S ya) := by
  have hya : ya ∈ pl.L := by rw [hL]; simp
  split
  · rw [facePerm_inv_apply, Equiv.Perm.mul_apply]; simp
  · next hcs =>
    have hcs' : pl.csd (t.S.right ya) = none := by simpa using hcs
    obtain ⟨v, hv, hvr, hvt⟩ := c.ghost_of_unvisited hya (c.right_ne_q hL List.mem_cons_self) hcs'
    obtain ⟨hl, -⟩ := c.ghost_shape hv hvt
    rw [hvr] at hl
    rw [facePerm_inv_apply, hl]
    rfl

/-- **The entering side of a visit other than the first, read at the far end of its edge, is a cup side.** -/
theorem enter_class {f : List ℕ × List (List RItem) × ℕ} {k : ℕ} {y : Dt} {z : Visit}
    (hk : (V.visitTagged r)[k]? = some ((e y).val, z)) (hk1 : 1 ≤ k) (hyD : t.S.right y ∈ dartsOf e f.1) :
    WBVisitKeys.inCups (V.faceCups r f) (V.enterOf r z) = true := by
  have hlen : k < (V.visitTagged r).length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
  obtain ⟨a, b, ha, hb, hm⟩ := tagCups_of_index r V (V.visitTagged r) (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, hk, Option.some.injEq] at hb
  subst hb
  exact (inCups_of_mem (c.faceCups_mem hm rfl hyD)).2

/-- **The leaving side of a hanging tree other than the last visit is a cup side.** -/
theorem leave_class_fringe {f : List ℕ × List (List RItem) × ℕ}
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) {k j : ℕ} {y : Dt}
    (hk : (V.visitTagged r)[k]? = some ((e y).val, Visit.fringe (e y).val j))
    (hk1 : k + 1 < (V.visitTagged r).length) (hyD : t.S.right y ∈ dartsOf e f.1) :
    WBVisitKeys.inCups (V.faceCups r f) (V.leaveOf r (Visit.fringe (e y).val j)) = true := by
  obtain ⟨a, b, ha, hb, hm⟩ := tagCups_of_index r V (V.visitTagged r) k hk1
  rw [hk, Option.some.injEq] at ha
  subst ha
  have hk1' := hk1
  rw [c.visitTagged_eq] at hk hk1' hb
  rcases consecutive_flatMap (fun y => (stateGroup t r e pl.csd y).map fun z => ((e y).val, z)) pl.L k hk1' with
    ⟨y', hy', j', hj', e₁, e₂⟩ | ⟨pre, ya, mid, yb, post, hL, hmid, e₁, e₂⟩
  · rw [hk] at e₁; rw [hb] at e₂
    simp only [List.getElem?_map] at e₁ e₂
    obtain ⟨z₁, hz₁, hz₁e⟩ := Option.map_eq_some_iff.mp e₁.symm
    simp only [Prod.mk.injEq] at hz₁e
    have hyy : y' = y := e.injective (Fin.ext hz₁e.1)
    subst hyy
    obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp e₂.symm
    exact (inCups_of_mem (c.faceCups_mem hm rfl hyD)).1
  · rw [hk] at e₁; rw [hb] at e₂
    simp only [List.getLast?_map, List.head?_map] at e₁ e₂
    obtain ⟨z₁, hz₁, hz₁e⟩ := Option.map_eq_some_iff.mp e₁.symm
    simp only [Prod.mk.injEq] at hz₁e
    have hyy : ya = y := e.injective (Fin.ext hz₁e.1)
    subst hyy
    obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp e₂.symm
    -- the last visit of `ya` is the hanging tree, so its corner is not visited
    rw [stateGroup_getLast?] at hz₁
    have hcs : (pl.csd (t.S.right ya)).isSome = false := by
      cases h : (pl.csd (t.S.right ya)).isSome
      · rfl
      · rw [if_pos h] at hz₁; simp [hz₁e.2] at hz₁
    have hstep := c.leaveDart_step hL
    rw [hcs] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    have hmid' : ∀ x ∈ mid, stateGroup t r e pl.csd x = [] := fun x hx => by
      simpa using hmid x hx
    have hQ := c.chain_next hL hmid' hstep
    have hQD : t.S.right yb ∈ dartsOf e f.1 := by
      rw [← hQ]; exact IsCycleList.inv_pow_mem hcyc hyD _
    exact (inCups_of_mem (c.faceCups_mem hm rfl hQD)).1

/-- **The leaving side of a corner other than the last visit is a cup side**, read two steps around its vertex. -/
theorem leave_class_corner {f : List ℕ × List (List RItem) × ℕ}
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) {k : ℕ} {x : Dt}
    (hk : (V.visitTagged r)[k]? = some ((e (t.S.right x)).val, Visit.corner (e x).val))
    (hk1 : k + 1 < (V.visitTagged r).length) (hxD : t.S.left (t.S.left x) ∈ dartsOf e f.1) :
    WBVisitKeys.inCups (V.faceCups r f) (V.leaveOf r (Visit.corner (e x).val)) = true := by
  obtain ⟨a, b, ha, hb, hm⟩ := tagCups_of_index r V (V.visitTagged r) k hk1
  rw [hk, Option.some.injEq] at ha
  subst ha
  have hk1' := hk1
  rw [c.visitTagged_eq] at hk hk1' hb
  rcases consecutive_flatMap (fun y => (stateGroup t r e pl.csd y).map fun z => ((e y).val, z)) pl.L k hk1' with
    ⟨y', hy', j', hj', e₁, e₂⟩ | ⟨pre, ya, mid, yb, post, hL, hmid, e₁, e₂⟩
  · -- a corner is the last visit of its edge
    exfalso
    rw [hk] at e₁
    simp only [List.getElem?_map] at e₁ e₂
    obtain ⟨z₁, hz₁, hz₁e⟩ := Option.map_eq_some_iff.mp e₁.symm
    simp only [Prod.mk.injEq] at hz₁e
    simp only [List.length_map] at hj'
    rcases Nat.lt_or_ge j' (t.fringes y').length with hlt | hge
    · rw [stateGroup_getElem?_fringe t r e pl.csd y' hlt] at hz₁
      simp [hz₁e.2] at hz₁
    · have hlen : (stateGroup t r e pl.csd y').length ≤ (t.fringes y').length + 1 := by
        unfold stateGroup; split <;> simp
      omega
  · rw [hk] at e₁; rw [hb] at e₂
    simp only [List.getLast?_map, List.head?_map] at e₁ e₂
    obtain ⟨z₁, hz₁, hz₁e⟩ := Option.map_eq_some_iff.mp e₁.symm
    simp only [Prod.mk.injEq] at hz₁e
    have hyy : ya = t.S.right x := e.injective (Fin.ext hz₁e.1)
    obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp e₂.symm
    rw [stateGroup_getLast?] at hz₁
    have hcs : (pl.csd (t.S.right ya)).isSome = true := by
      cases h : (pl.csd (t.S.right ya)).isSome
      · rw [if_neg (by simp [h])] at hz₁
        split at hz₁
        · simp [hz₁e.2] at hz₁
        · cases hz₁
      · rfl
    have hstep := c.leaveDart_step hL
    rw [hcs] at hstep
    simp only [↓reduceIte] at hstep
    have hmid' : ∀ x ∈ mid, stateGroup t r e pl.csd x = [] := fun x hx => by
      simpa using hmid x hx
    have hQ := c.chain_next hL hmid' hstep
    rw [hyy, t.C.pairInvolutive] at hQ
    have hQD : t.S.right yb ∈ dartsOf e f.1 := by
      rw [← hQ]; exact IsCycleList.inv_pow_mem hcyc hxD _
    exact (inCups_of_mem (c.faceCups_mem hm rfl hQD)).1

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
