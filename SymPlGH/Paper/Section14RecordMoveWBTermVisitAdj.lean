module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitFaceFn

/-!
# The unshaded bigon on records: the two sides of each cup are read side by side (Theorem 14.10, `The diagram`)

In the context of the visit, the leaving side of each visit and the entering side of the next are read one right
after the other in the face across the edge of the later visit (`VisitCtx.cup_adj`): along an edge inside the stretch,
from the last hanging tree to the corner at the end of the edge inside one entry, and otherwise from the end of one
entry to the start of the next nonempty one, the entries between being those of ghost roots, which read nothing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

theorem visit_mem_dartsOf {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (l : List ℕ) (x : Dt) :
    x ∈ dartsOf e l ↔ (e x).val ∈ l := by
  simp only [dartsOf, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · next hlt =>
      simp only [Option.some.injEq] at h
      subst h
      simpa using hi
    · simp at h
  · intro h
    exact ⟨(e x).val, h, by simp⟩

/-- The cups of a run of tagged visits are those of consecutive visits. -/
theorem tagCups_mem_index (r : Record) (V : WBVisitKeys) : ∀ (l : List (ℕ × Visit)) {p : ℕ × (RItem × RItem)},
    p ∈ V.tagCups r l → ∃ k a b, l[k]? = some a ∧ l[k + 1]? = some b ∧ p = (b.1, (V.leaveOf r a.2, V.enterOf r b.2))
  | [], _, h => by simp [WBVisitKeys.tagCups] at h
  | [_], _, h => by simp [WBVisitKeys.tagCups] at h
  | a :: b :: l, p, h => by
    unfold WBVisitKeys.tagCups at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, a, b, rfl, rfl, rfl⟩
    · obtain ⟨k, a', b', h₁, h₂, rfl⟩ := tagCups_mem_index r V (b :: l) h
      exact ⟨k + 1, a', b', by simpa using h₁, by simpa using h₂, rfl⟩

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Group

variable (st : OState Dt) (r : Record) (e : Dt ≃ Fin r.graph.count) (csd : Dt → Option (List ℕ × List ℕ)) (y : Dt)

theorem stateGroup_getElem?_fringe {j : ℕ} (hj : j < (st.fringes y).length) :
    (stateGroup st r e csd y)[j]? = some (Visit.fringe (e y).val j) := by
  unfold stateGroup
  rw [List.getElem?_append_left (by simpa using hj)]
  simp [hj]

theorem stateGroup_getElem?_corner :
    (stateGroup st r e csd y)[(st.fringes y).length]? =
      if (csd (st.S.right y)).isSome then some (Visit.corner (e (st.S.right y)).val) else none := by
  unfold stateGroup
  rw [List.getElem?_append_right (by simp)]
  split <;> simp

theorem stateGroup_getElem?_none {j : ℕ} (hj : (st.fringes y).length < j) : (stateGroup st r e csd y)[j]? = none := by
  unfold stateGroup
  rw [List.getElem?_append_right (by simp; omega)]
  split <;> simp <;> omega

theorem stateGroup_head? : (stateGroup st r e csd y).head? =
    if 0 < (st.fringes y).length then some (Visit.fringe (e y).val 0)
    else if (csd (st.S.right y)).isSome then some (Visit.corner (e (st.S.right y)).val) else none := by
  rw [List.head?_eq_getElem?]
  split
  · exact stateGroup_getElem?_fringe st r e csd y (by assumption)
  · have h0 : (st.fringes y).length = 0 := by omega
    have := stateGroup_getElem?_corner st r e csd y
    rw [h0] at this
    exact this

theorem stateGroup_getLast? : (stateGroup st r e csd y).getLast? =
    if (csd (st.S.right y)).isSome then some (Visit.corner (e (st.S.right y)).val)
    else if 0 < (st.fringes y).length then some (Visit.fringe (e y).val ((st.fringes y).length - 1)) else none := by
  unfold stateGroup
  split
  · simp
  · next h =>
    simp only [h, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    split
    · next hm =>
      rw [List.getLast?_eq_getElem?]
      simp [hm]
    · next hm =>
      have : (st.fringes y).length = 0 := by omega
      simp [this]

end Group

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

theorem stretch_len (y : Dt) : (WBVisitKeys.stretch r (e y).val).length = (t.fringes y).length :=
  (c.den_fringes y).length_eq.symm

theorem host_mem {y : Dt} (hy : y ∈ pl.L) : (e y).val ∈ V.host r := by
  rw [host_eq_map c.den_L c.den_R c.vf.hostCycle c.vf.last c.hq V c.hi]
  exact List.mem_map_of_mem hy

/-- **The entry after the visit at the far end of an edge of the host.** -/
theorem faceNew_right (f : List ℕ × List (List RItem) × ℕ) {y : Dt} (hy : y ∈ pl.L) :
    faceNew t r e V f (t.S.right y) =
      fringeBlocks (V.fringeKey r (e y).val) V.PQ 0 (WBVisitKeys.stretch r (e y).val) ++
        (if (pl.csd (t.S.right y)).isSome then [V.enterItem r (e (t.S.right y)).val] else []) ++
        ((faceOld r e f (t.S.right y)).drop (r.stretchItems (e y).val).length).filter
          (fun it => it.key != V.kQ) ++
        (if (pl.csd (t.S.left⁻¹ (t.S.left⁻¹ (t.S.right y)))).isSome then
          [V.leaveItem r (e (t.S.left⁻¹ (t.S.left⁻¹ (t.S.right y)))).val] else []) := by
  unfold faceNew
  rw [c.visit_entry_split, t.C.pairInvolutive, stretchItemsAfter_eq_blocks r V (c.host_mem hy)]

/-- A dart of a face across the edge of a tag. -/
theorem right_mem_face {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {y : Dt}
    (h : f.1.any (fun w => r.graph.R w == (e y).val) = true) : t.S.right y ∈ dartsOf e f.1 := by
  obtain ⟨w, hw, hwy⟩ := List.any_eq_true.mp h
  have hwlt : w < r.graph.count := c.si.facesNodup.2.1 f hf w hw
  set wd := e.symm ⟨w, hwlt⟩
  have hewd : (e wd).val = w := by simp [wd]
  have hR : (e (t.S.right wd)).val = (e y).val := by
    rw [← c.R_enum, hewd]; exact beq_iff_eq.mp hwy
  have hrw : t.S.right wd = y := e.injective (Fin.ext hR)
  have : wd = t.S.right y := by rw [← hrw, t.C.pairInvolutive]
  rw [← this, visit_mem_dartsOf, hewd]
  exact hw

/-- Transfer of an adjacency along the orbit to the reading of the face. -/
theorem adj_transfer {f : List ℕ × List (List RItem) × ℕ} (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1))
    {w : Dt} (hw : w ∈ dartsOf e f.1) {x y : RItem}
    (h : CycAdj x y (((orbitInv (facePerm t.S) (dartsOf e f.1).length w).map (faceNew t r e V f)).flatten)) :
    CycAdj x.ks y.ks ((((dartsOf e f.1).map (faceNew t r e V f)).reverse.flatten).map RItem.ks) :=
  (CycAdj.of_cyc h (orbit_cyc hcyc hw (faceNew t r e V f)).symm).map RItem.ks

/-- **Two consecutive visits along one edge** are read side by side. -/
theorem adj_inner {f : List ℕ × List (List RItem) × ℕ} (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1))
    {y : Dt} (hy : y ∈ pl.L) (hyD : t.S.right y ∈ dartsOf e f.1) {j : ℕ} {z z' : Visit}
    (hz : (stateGroup t r e pl.csd y)[j]? = some z) (hz' : (stateGroup t r e pl.csd y)[j + 1]? = some z') :
    CycAdj (V.leaveOf r z).ks (V.enterOf r z').ks
      ((((dartsOf e f.1).map (faceNew t r e V f)).reverse.flatten).map RItem.ks) := by
  suffices hPQ : ∃ P Q, faceNew t r e V f (t.S.right y) = P ++ V.leaveOf r z :: V.enterOf r z' :: Q by
    obtain ⟨P, Q, hPQ⟩ := hPQ
    exact c.adj_transfer hcyc hyD (cycAdj_orbit_inner _ (List.length_pos_of_mem hyD) hPQ)
  rw [c.faceNew_right f hy]
  have hsl := c.stretch_len y
  rcases Nat.lt_trichotomy (j + 1) (t.fringes y).length with hlt | heq | hgt
  · rw [stateGroup_getElem?_fringe t r e pl.csd y (by omega), Option.some.injEq] at hz
    rw [stateGroup_getElem?_fringe t r e pl.csd y hlt, Option.some.injEq] at hz'
    subst hz hz'
    obtain ⟨A, Z, hAZ⟩ := fringeBlocks_inner (V.fringeKey r (e y).val) V.PQ (WBVisitKeys.stretch r (e y).val) 0 j
      (by rw [hsl]; exact hlt)
    rw [hAZ]
    simp only [List.append_assoc, List.cons_append, Nat.zero_add]
    exact ⟨A, _, rfl⟩
  · rw [stateGroup_getElem?_fringe t r e pl.csd y (by omega), Option.some.injEq] at hz
    rw [heq, stateGroup_getElem?_corner] at hz'
    split at hz'
    · next hcs =>
      rw [Option.some.injEq] at hz'
      subst hz hz'
      have hne : WBVisitKeys.stretch r (e y).val ≠ [] := by
        intro h; rw [h] at hsl; simp at hsl; omega
      obtain ⟨A, hA⟩ := fringeBlocks_last (V.fringeKey r (e y).val) V.PQ _ 0 hne
      rw [hA, if_pos hcs, hsl, show 0 + (t.fringes y).length - 1 = j by omega]
      simp only [List.append_assoc, List.cons_append, List.singleton_append]
      exact ⟨A, _, rfl⟩
    · cases hz'
  · rw [stateGroup_getElem?_none t r e pl.csd y hgt] at hz'
    cases hz'

/-- The far end of an edge of the host other than the last is not the corner `q`. -/
theorem right_ne_q {pre mid post : List Dt} {ya yb : Dt} (hL : pl.L = pre ++ ya :: mid ++ yb :: post)
    {x : Dt} (hx : x ∈ ya :: mid) : t.S.right x ≠ pl.q := by
  intro h
  have hlast := c.vf.last
  have hnd := c.vf.hostCycle.nodup
  have hxq : x = t.S.right pl.q := by rw [← h, t.C.pairInvolutive]
  rw [hL] at hlast hnd
  have hl : (pre ++ ya :: mid ++ yb :: post).getLast? = (yb :: post).getLast? := by
    rw [show pre ++ ya :: mid ++ yb :: post = (pre ++ ya :: mid) ++ (yb :: post) by simp]
    exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
  rw [hl] at hlast
  have hmem : t.S.right pl.q ∈ yb :: post := List.mem_of_getLast? hlast
  rw [show pre ++ ya :: mid ++ yb :: post = (pre ++ ya :: mid) ++ (yb :: post) by simp] at hnd
  exact List.disjoint_of_nodup_append hnd (List.mem_append_right _ hx) (hxq ▸ hmem)

/-- **A corner at the end of an edge of the host that the state does not visit**, other than `q`, is a ghost root. -/
theorem ghost_of_unvisited {x : Dt} (hx : x ∈ pl.L) (hq : t.S.right x ≠ pl.q) (hcs : pl.csd (t.S.right x) = none) :
    ∃ v ∈ t.verts, v.root = t.S.right x ∧ v.tree = .copy .nil := by
  by_contra hng
  have hFx : t.S.left (t.S.right x) ∈ pl.L := c.vf.hostCycle.apply_mem hx
  have := (c.vf.csd_some (t.S.right x)).mpr ⟨hFx, hq, hng⟩
  rw [hcs] at this; cases this

/-- **The leaving side of the last visit of one edge is followed by the entering side of the first visit of the next
edge with visits**, the corners between being ghost roots. -/
theorem adj_cross {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) {pre mid post : List Dt} {ya yb : Dt}
    (hL : pl.L = pre ++ ya :: mid ++ yb :: post) (hmid : ∀ x ∈ mid, stateGroup t r e pl.csd x = [])
    {z z' : Visit} (hz : (stateGroup t r e pl.csd ya).getLast? = some z)
    (hz' : (stateGroup t r e pl.csd yb).head? = some z') (hybD : t.S.right yb ∈ dartsOf e f.1) :
    CycAdj (V.leaveOf r z).ks (V.enterOf r z').ks
      ((((dartsOf e f.1).map (faceNew t r e V f)).reverse.flatten).map RItem.ks) := by
  set F := facePerm t.S with hF
  set Dd := dartsOf e f.1 with hDd
  have hya : ya ∈ pl.L := by rw [hL]; simp
  have hyb : yb ∈ pl.L := by rw [hL]; simp
  have hmidL : ∀ x ∈ mid, x ∈ pl.L := fun x hx => by rw [hL]; simp [hx]
  -- the host is walked by the face walk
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
  -- the dart where the last visit of `ya` is read last, and its step back
  obtain ⟨P, hFP, hPend⟩ : ∃ P, F⁻¹ P = t.S.right (F ya) ∧
      (P ∈ Dd → ∃ A, faceNew t r e V f P = A ++ [V.leaveOf r z]) := by
    rw [stateGroup_getLast?] at hz
    by_cases hcs : (pl.csd (t.S.right ya)).isSome
    · rw [if_pos hcs, Option.some.injEq] at hz
      subst hz
      refine ⟨t.S.left (t.S.left (t.S.right ya)), ?_, fun _ => ?_⟩
      · rw [facePerm_inv_apply, hF, Equiv.Perm.mul_apply]; simp
      · unfold faceNew
        rw [c.visit_entry_split]
        have hll : t.S.left⁻¹ (t.S.left⁻¹ (t.S.left (t.S.left (t.S.right ya)))) = t.S.right ya := by simp
        rw [hll, if_pos hcs]
        exact ⟨_, rfl⟩
    · rw [if_neg hcs] at hz
      split at hz
      · next hm =>
        rw [Option.some.injEq] at hz
        subst hz
        have hcs' : pl.csd (t.S.right ya) = none := by simpa using hcs
        obtain ⟨v, hv, hvr, hvt⟩ := c.ghost_of_unvisited hya (c.right_ne_q hL (List.mem_cons_self)) hcs'
        refine ⟨t.S.right ya, ?_, fun hP => ?_⟩
        · obtain ⟨hl, -⟩ := c.ghost_shape hv hvt
          rw [hvr] at hl
          rw [facePerm_inv_apply, hl]
          rfl
        · rw [c.faceNew_ghost hf hold hcyc hP hv hvr hvt hcs', t.C.pairInvolutive,
            stretchItemsAfter_eq_blocks r V (c.host_mem hya)]
          have hsl := c.stretch_len ya
          have hne : WBVisitKeys.stretch r (e ya).val ≠ [] := by
            intro h; rw [h] at hsl; simp at hsl; omega
          obtain ⟨A, hA⟩ := fringeBlocks_last (V.fringeKey r (e ya).val) V.PQ _ 0 hne
          rw [hA, hsl, Nat.zero_add]
          exact ⟨A, rfl⟩
      · cases hz
  -- the walk back from that dart along the edges with no visit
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
  have hQ : (F⁻¹ ^ (mid.length + 1)) P = t.S.right yb := by
    rw [hchain mid.length le_rfl]; simp [hM]
  -- the dart lies on the face
  have hPD : P ∈ Dd := by
    have hpow : ∀ k (w : Dt), w ∈ Dd → (F ^ k) w ∈ Dd := by
      intro k
      induction k with
      | zero => intro w hw; simpa using hw
      | succ k ih => intro w hw; rw [pow_succ', Equiv.Perm.mul_apply]; exact hcyc.apply_mem (ih w hw)
    have : P = (F ^ (mid.length + 1)) (t.S.right yb) := by
      rw [← hQ, ← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [this]; exact hpow _ _ hybD
  obtain ⟨A, hA⟩ := hPend hPD
  -- the entries of the ghost roots between are empty
  have hempty : ∀ s, 1 ≤ s → s ≤ mid.length → faceNew t r e V f ((F⁻¹ ^ s) P) = [] := by
    intro s h₁ h₂
    have hs : s - 1 < mid.length := by omega
    have heq : (F⁻¹ ^ s) P = t.S.right (mid[s - 1]) := by
      have h' := hchain (s - 1) (by omega)
      rw [show s - 1 + 1 = s by omega] at h'
      rw [h']
      simp only [hM]
      rw [List.getElem_append_left]
    obtain ⟨v, hv, hvr, hvt⟩ := hgm (s - 1) hs
    have hmD : t.S.right mid[s - 1] ∈ Dd := by rw [← heq]; exact IsCycleList.inv_pow_mem hcyc hPD s
    have hcs : pl.csd (t.S.right mid[s - 1]) = none := by
      have := hmid _ (List.getElem_mem hs)
      unfold stateGroup at this
      cases h : pl.csd (t.S.right mid[s - 1]) with
      | none => rfl
      | some _ => simp [h] at this
    rw [heq, c.faceNew_ghost hf hold hcyc hmD hv hvr hvt hcs, t.C.pairInvolutive,
      stretchItemsAfter_eq_blocks r V (c.host_mem (hmidL _ (List.getElem_mem hs)))]
    have hsl := c.stretch_len mid[s - 1]
    have h0 : (t.fringes mid[s - 1]).length = 0 := by
      have := congrArg List.length (hmid _ (List.getElem_mem hs))
      unfold stateGroup at this
      simp only [List.length_append, List.length_map, List.length_range, List.length_nil] at this
      omega
    rw [h0] at hsl
    rw [List.length_eq_zero_iff.mp hsl]
    rfl
  -- the entry of the next visit starts with its entering side
  obtain ⟨B, hB⟩ : ∃ B, faceNew t r e V f (t.S.right yb) = V.enterOf r z' :: B := by
    rw [c.faceNew_right f hyb]
    rw [stateGroup_head?] at hz'
    have hsl := c.stretch_len yb
    split at hz'
    · next hm =>
      rw [Option.some.injEq] at hz'
      subst hz'
      obtain ⟨g, gs, hgs⟩ : ∃ g gs, WBVisitKeys.stretch r (e yb).val = g :: gs := by
        cases h : WBVisitKeys.stretch r (e yb).val with
        | nil => rw [h] at hsl; simp at hsl; omega
        | cons g gs => exact ⟨g, gs, rfl⟩
      rw [hgs]
      exact ⟨_, rfl⟩
    · split at hz'
      · next hm hcs =>
        rw [Option.some.injEq] at hz'
        subst hz'
        have h0 : WBVisitKeys.stretch r (e yb).val = [] := by
          apply List.length_eq_zero_iff.mp; rw [hsl]; omega
        rw [h0, if_pos hcs]
        exact ⟨_, rfl⟩
      · cases hz'
  -- the adjacency along the orbit
  have hn := List.length_pos_of_mem hPD
  rcases Nat.lt_or_ge (mid.length + 1) Dd.length with hlt | hge
  · have hB' : faceNew t r e V f ((F⁻¹ ^ (mid.length + 1)) P) = V.enterOf r z' :: B := by rw [hQ]; exact hB
    exact c.adj_transfer hcyc hPD (cycAdj_orbit _ hlt hA hB' hempty)
  · rcases Nat.lt_or_ge mid.length Dd.length with hlt' | hge'
    · have hn' : mid.length + 1 = Dd.length := by omega
      have hPQ : P = t.S.right yb := by rw [← hQ, hn', IsCycleList.inv_pow_length hcyc hPD]
      refine c.adj_transfer hcyc hPD (cycAdj_orbit_self _ hn hA (by rw [hPQ]; exact hB) ?_)
      intro s h₁ h₂
      exact hempty s h₁ (by omega)
    · exfalso
      have := hempty Dd.length hn hge'
      rw [IsCycleList.inv_pow_length hcyc hPD, hA] at this
      simp at this

/-- **The two sides of every cup of a face are read one right after the other** around the face after the visit. -/
theorem cup_adj {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) {cp : RItem × RItem} (hcp : cp ∈ V.faceCups r f) :
    CycAdj cp.1.ks cp.2.ks ((((dartsOf e f.1).map (faceNew t r e V f)).reverse.flatten).map RItem.ks) := by
  unfold WBVisitKeys.faceCups at hcp
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcp
  obtain ⟨hp, hface⟩ := List.mem_filter.mp hp
  obtain ⟨k, a, b, ha, hb, rfl⟩ := tagCups_mem_index r V _ hp
  rw [c.visitTagged_eq] at ha hb
  set g : Dt → List (ℕ × Visit) := fun y => (stateGroup t r e pl.csd y).map fun z => ((e y).val, z) with hg
  have hk : k + 1 < (pl.L.flatMap g).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  rcases consecutive_flatMap g pl.L k hk with ⟨y, hy, j, hj, e₁, e₂⟩ | ⟨pre, ya, mid, yb, post, hL, hmid, e₁, e₂⟩
  · rw [ha] at e₁; rw [hb] at e₂
    simp only [hg, List.getElem?_map] at e₁ e₂
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp e₁.symm
    obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.mp e₂.symm
    exact c.adj_inner hcyc hy (c.right_mem_face hf hface) hz hz'
  · rw [ha] at e₁; rw [hb] at e₂
    simp only [hg, List.getLast?_map, List.head?_map] at e₁ e₂
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp e₁.symm
    obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.mp e₂.symm
    have hmid' : ∀ x ∈ mid, stateGroup t r e pl.csd x = [] := fun x hx => by
      have := hmid x hx
      simpa [hg] using this
    exact c.adj_cross hf hold hcyc hL hmid' hz hz' (c.right_mem_face hf hface)

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
