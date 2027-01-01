module

public import SymPlGH.Paper.Section14RecordMoveWLPClearShapeTokens

/-!
# The bigon and the face beyond after the clearing at an unshaded doubled leaf (proof of Lemma 14.11)

The clearing at the corner `P_x` of `x = R (L d)` (`wlpClear`) re-reads the entries of the darts whose sectors are the
white corners of the hub (`clearEntry`): the white corner before `x` (the petal at the hub, the sector of `R d`) and
that before `P_z` (the sector of `L⁻³ x`). Round the hub from `x` these are its first and second white corners
(`sectorOf_Rd`, `sectorOf_third`); the corner of `u` in the petal is no corner of the hub (`sectorOf_Ld`). So the petal
reads the stretch on the edge of `R d`, the tree of the leaf, the stretch on the edge of `L d`, the grafts and the
near side of `U`; and the entry of `P_z` in the face beyond reads the stretch on its edge and then the far side of `U`
(`LeafPre.wlpClear_leafFaces`). With the trees, the cleared record is as the move reads it (`LeafPre.wlpClear_leafShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Lists keyed by darts -/

theorem lookup_set_ne {β : Type} {k x : ℕ} {v : β} :
    ∀ (l : List (ℕ × β)) (n : ℕ), x ≠ k → (∀ h : n < l.length, (l[n]'h).1 ≠ k) → (l.set n (x, v)).lookup k = l.lookup k
  | [], _, _, _ => rfl
  | (a, b) :: l, 0, hx, hn => by
    have ha : a ≠ k := hn (by simp)
    rw [List.set_cons_zero, lookup_cons_ne _ (Ne.symm hx), lookup_cons_ne _ (Ne.symm ha)]
  | (a, b) :: l, n + 1, hx, hn => by
    rw [List.set_cons_succ]
    by_cases e : k = a
    · subst e; rw [lookup_cons_self, lookup_cons_self]
    · rw [lookup_cons_ne _ e, lookup_cons_ne _ e]
      exact lookup_set_ne l n hx fun h => hn (by simpa using h)

theorem lookup_set_self {β : Type} {k : ℕ} {v : β} :
    ∀ (l : List (ℕ × β)) (n : ℕ) (hn : n < l.length), (∀ j (h : j < n), (l[j]'(by omega)).1 ≠ k) →
      (l.set n (k, v)).lookup k = some v
  | [], _, h, _ => by simp at h
  | (a, b) :: l, 0, _, _ => by rw [List.set_cons_zero, lookup_cons_self]
  | (a, b) :: l, n + 1, h, hb => by
    have ha : a ≠ k := hb 0 (by omega)
    rw [List.set_cons_succ, lookup_cons_ne _ (Ne.symm ha)]
    exact lookup_set_self l n (by simpa using h) fun j hj => hb (j + 1) (by omega)

theorem lookup_modify_ne {β : Type} {j : ℕ} (f : ℕ × β → ℕ × β) (hf : ∀ s, (f s).1 = s.1) :
    ∀ (l : List (ℕ × β)) (n : ℕ), (∀ h : n < l.length, (l[n]'h).1 ≠ j) → (l.modify n f).lookup j = l.lookup j
  | [], _, _ => by simp
  | (a, b) :: l, 0, hn => by
    have ha : a ≠ j := hn (by simp)
    rw [List.modify_zero_cons]
    show List.lookup j (((f (a, b)).1, (f (a, b)).2) :: l) = _
    rw [hf (a, b)]
    dsimp only
    rw [lookup_cons_ne _ (Ne.symm ha), lookup_cons_ne _ (Ne.symm ha)]
  | (a, b) :: l, n + 1, hn => by
    rw [List.modify_succ_cons]
    by_cases e : j = a
    · subst e; rw [lookup_cons_self, lookup_cons_self]
    · rw [lookup_cons_ne _ e, lookup_cons_ne _ e]
      exact lookup_modify_ne f hf l n fun h => hn (by simpa using h)

theorem lookup_modify_first {β : Type} {k : ℕ} (f : ℕ × β → ℕ × β) (hf : ∀ s, (f s).1 = s.1) :
    ∀ (l : List (ℕ × β)) (n : ℕ) (hn : n < l.length), (l[n]'hn).1 = k → (∀ m (h : m < n), (l[m]'(by omega)).1 ≠ k) →
      (l.modify n f).lookup k = some (f (l[n]'hn)).2 ∧ l.lookup k = some (l[n]'hn).2
  | [], _, hn, _, _ => by simp at hn
  | (a, b) :: l, 0, _, hk, _ => by
    simp only [List.getElem_cons_zero] at hk ⊢
    subst hk
    rw [List.modify_zero_cons, lookup_cons_self]
    refine ⟨?_, rfl⟩
    show List.lookup a (((f (a, b)).1, (f (a, b)).2) :: l) = _
    rw [hf (a, b)]
    exact lookup_cons_self l
  | (a, b) :: l, n + 1, hn, hk, hb => by
    have ha : a ≠ k := hb 0 (by omega)
    rw [List.modify_succ_cons, lookup_cons_ne _ (Ne.symm ha), lookup_cons_ne _ (Ne.symm ha)]
    exact lookup_modify_first f hf l n (by simpa using hn) hk fun m hm => hb (m + 1) (by omega)

theorem lookup_appendStretch_ne (ss : List (ℕ × List (Bool × RTree))) {i j : ℕ} (more : List (Bool × RTree))
    (h : j ≠ i) : (appendStretch ss i more).lookup j = ss.lookup j := by
  unfold appendStretch
  split_ifs with h₁ h₂
  · refine lookup_modify_ne (fun s => (s.1, s.2 ++ more)) (fun s => rfl) ss _ fun hlt e => h ?_
    have := List.findIdx_getElem (w := h₁)
    rw [e] at this; simpa using this
  · rfl
  · rw [List.lookup_append]
    cases hl : ss.lookup j with
    | some b => rfl
    | none =>
      have hji : (j == i) = false := by simpa using h
      simp [List.lookup, hji]

theorem lookup_appendStretch_self (ss : List (ℕ × List (Bool × RTree))) (i : ℕ) (more : List (Bool × RTree)) :
    ((appendStretch ss i more).lookup i).getD [] = (ss.lookup i).getD [] ++ more := by
  unfold appendStretch
  split_ifs with h₁ h₂
  · have hk : (ss[ss.findIdx fun s => s.1 == i]'h₁).1 = i := by simpa using List.findIdx_getElem (w := h₁)
    have hb : ∀ m (hm : m < ss.findIdx fun s => s.1 == i), (ss[m]'(by omega)).1 ≠ i := fun m hm e => by
      have := List.not_of_lt_findIdx hm
      simp [e] at this
    obtain ⟨e₁, e₂⟩ := lookup_modify_first (fun s => (s.1, s.2 ++ more)) (fun s => rfl) ss _ h₁ hk hb
    rw [e₁, e₂]; rfl
  · subst h₂; simp
  · have hnone : ss.lookup i = none := by
      exact lookup_none_of_not_key fun s hs e => h₁ (List.findIdx_lt_length_of_exists ⟨s, hs, by simp [e]⟩)
    rw [List.lookup_append, hnone]
    simp [List.lookup]

/-! ## The faces of the cleared record -/

theorem find?_clearFaces (r : Record) (ws : WordProgram) (x i : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      ((clearFaces r ws x secs fs s).1.find? fun f => decide (i ∈ f.1)).map (fun f => (f.1, f.2.1)) =
        (fs.find? fun f => decide (i ∈ f.1)).map fun f => (f.1, clearEntries r x secs f)
  | [], _ => rfl
  | f :: fs, s => by
    simp only [clearFaces, List.find?_cons]
    by_cases hi : i ∈ f.1
    · simp [hi]
    · simp only [hi, decide_false]
      exact find?_clearFaces r ws x i secs fs _

/-! ## The sectors round the hub -/

namespace DartCode.FromMap

variable {c : DartCode} (hc : c.FromMap)
include hc

theorem L_iterate_Linv (m : ℕ) {y : ℕ} (hy : y < c.count) : c.L^[m] (c.Linv^[m] y) = y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hc.L_Linv (hc.Linv_iterate_lt m hy)]
    exact ih hy

end DartCode.FromMap

variable {r : Record} {d : ℕ}

namespace LeafPre

variable (hP : LeafPre r d)
include hP

theorem x_eq : r.graph.leafR₂ d = r.graph.L (r.graph.R d) := hP.hub.symm

theorem Linv_x : r.graph.Linv (r.graph.leafR₂ d) = r.graph.R d := by
  rw [hP.x_eq]; exact hP.fromMap.Linv_L hP.Rd_lt

/-- The corner of the leaf in the petal is no corner of the hub. -/
theorem sectorOf_Ld (n : ℕ) : r.graph.sectorOf (r.graph.leafR₂ d) n (r.graph.L d) = none := by
  unfold DartCode.sectorOf
  rw [List.find?_eq_none]
  intro j _ hj
  have e : r.graph.Linv^[2 * j + 1] (r.graph.leafR₂ d) = r.graph.L d := by simpa using hj
  have h₁ := hP.fromMap.L_iterate_Linv (2 * j + 1) hP.x_lt
  rw [e] at h₁
  have hdist := hP.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdist
  rcases DartCode.FromMap.iterate_leaf hP.fromMap hP.Ld_lt (by rw [hP.leafLL]) (2 * j + 1) with h | h
  · exact hdist.2.1.2 (h.symm.trans h₁)
  · rw [hP.leafLL] at h; exact hdist.1.2.2 (h.symm.trans h₁)

/-- The petal at the hub is its first white corner from `x`. -/
theorem sectorOf_Rd {n : ℕ} (hn : 1 ≤ n) : r.graph.sectorOf (r.graph.leafR₂ d) n (r.graph.R d) = some 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold DartCode.sectorOf
  rw [List.range_succ_eq_map, List.find?_cons]
  have e : (r.graph.Linv^[2 * 0 + 1] (r.graph.leafR₂ d) == r.graph.R d) = true := by simpa using hP.Linv_x
  rw [e]

/-- The white corner before `P_z` is the second white corner of the hub from `x`. -/
theorem sectorOf_third {n : ℕ} (hn : 2 ≤ n) :
    r.graph.sectorOf (r.graph.leafR₂ d) n (r.graph.Linv^[3] (r.graph.leafR₂ d)) = some 1 := by
  have hc := hP.fromMap
  have hne : r.graph.Linv^[1] (r.graph.leafR₂ d) ≠ r.graph.Linv^[3] (r.graph.leafR₂ d) := by
    intro e
    have e' : r.graph.L^[3] (r.graph.Linv^[1] (r.graph.leafR₂ d)) = r.graph.leafR₂ d := by
      rw [e]; exact hc.L_iterate_Linv 3 hP.x_lt
    rw [show (1 : ℕ) = 1 from rfl, Function.iterate_one, hP.Linv_x] at e'
    -- `L³ (R d) = x = L (R d)`, so `L² (R d) = R d`
    apply hP.hub_not_two
    apply hc.L_inj _ (hc.L_iterate_lt 2 hP.Rd_lt) _ hP.Rd_lt
    rw [hP.x_eq] at e'
    rw [← Function.iterate_succ_apply' (f := r.graph.L)]
    exact e'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  unfold DartCode.sectorOf
  rw [List.range_succ_eq_map, List.find?_cons]
  have e : (r.graph.Linv^[2 * 0 + 1] (r.graph.leafR₂ d) == r.graph.Linv^[3] (r.graph.leafR₂ d)) = false := by
    simpa using hne
  rw [e, List.range_succ_eq_map]
  simp

end LeafPre

/-! ## The cleared record at the doubled leaf -/

namespace LeafPre

variable (hP : LeafPre r d)
include hP

theorem hub_key_ne_d : (r.vertexTrees[r.hubIndex (r.graph.leafR₂ d)]'hP.hubEntry).1 ≠ d := by
  intro e
  have hv₀ := hP.hub_getElem
  rw [e] at hv₀
  have hdist := hP.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdist
  unfold DartCode.sameVertex at hv₀
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp hv₀
  rw [beq_iff_eq] at hk
  rcases DartCode.FromMap.iterate_leaf hP.fromMap hP.dart hP.leafLL k with h | h
  · exact hdist.1.2.2 (h.symm.trans hk)
  · exact hdist.2.1.2 (h.symm.trans hk)

/-- **The faces at the leaf after the clearing.** -/
theorem wlpClear_leafFaces (hN : ∀ v ∈ r.vertexTrees, v.2.VertexNormal)
    (hsplit : ∃ U cz th, hubSplit ((wlpClear r d).vertexTreeAt ((wlpClear r d).graph.leafR₂ d)) = some (U, cz, th)) :
    LeafFaces (wlpClear r d) d ((wlpClear r d).leafU d) := by
  have hc := hP.fromMap
  have hg : (wlpClear r d).graph = r.graph := Record.clearVertex_graph r _
  set x := r.graph.leafR₂ d with hxdef
  have hcd : ∃ data, r.clearData x = some data := by
    unfold Record.clearData; simp only [show r.hubIndex x < r.vertexTrees.length from hP.hubEntry, ↓reduceDIte]; exact ⟨_, rfl⟩
  obtain ⟨⟨ρ, ch, gp, ws⟩, hcd⟩ := hcd
  obtain ⟨hv, hs, hf, -⟩ := Record.clearVertex_some hcd
  obtain ⟨hi, hρ, hch, -⟩ := Record.clearData_some hcd
  have hw : wlpClear r d = r.clearVertex x := rfl
  rw [hw] at hsplit ⊢
  rw [Record.clearVertex_graph] at hsplit
  set n := r.hubIndex x
  set G := ch.takeWhile fun t => t.cornerNames.isEmpty
  set Ls := ch.dropWhile fun t => t.cornerNames.isEmpty
  -- the cleared tree of the hub
  have hT : (r.clearVertex x).vertexTreeAt x = RTree.collapse Ls := by
    unfold Record.vertexTreeAt
    rw [hv, lookup_set_self _ _ hi fun j hj e => ?_]
    · rfl
    have := List.not_of_lt_findIdx hj
    rw [e, hc.sameVertex_self] at this
    cases this
  obtain ⟨U, cz, th, hsU⟩ := hsplit
  rw [hT] at hsU
  have hU : (r.clearVertex x).leafU d = U := by
    unfold Record.leafU; rw [Record.clearVertex_graph]; show (match hubSplit ((r.clearVertex x).vertexTreeAt x) with
      | some (U, _, _) => U | none => none) = U
    rw [hT, hsU]
  rw [hU]
  -- the first chain with a corner leaf is the leg of `P_z`
  have hok := clear_chains_ok r.graph r.freshKey x (r.vertexTrees[n]'hi).1 (hN _ (List.getElem_mem hi))
    (r.program, r.freshKey + r.freshKey)
  rw [← hρ, ← hch] at hok
  obtain ⟨X, R', hLs⟩ : ∃ X R', Ls = X :: R' := by
    cases h : Ls with
    | nil => rw [h] at hsU; simp [RTree.collapse, hubSplit] at hsU
    | cons X R' => exact ⟨X, R', rfl⟩
  have hXne := (hok X (by rw [show List.dropWhile _ ch = Ls from rfl, hLs]; exact List.mem_cons_self)).2
  have hX : (∃ k p inv, U = some (k, p, inv) ∧ X = .crossing k p inv (.corner cz)) ∨ (U = none ∧ X = .corner cz) := by
    rw [hLs] at hsU
    cases R' with
    | nil =>
      simp only [RTree.collapse] at hsU
      rcases leafHub_cases hsU with ⟨k, p, inv, hk, (rfl | ⟨rfl, -⟩)⟩ | ⟨hk, (rfl | ⟨rfl, -⟩)⟩
      · exact absurd hXne id
      · exact Or.inl ⟨k, p, inv, hk, rfl⟩
      · exact absurd hXne id
      · exact Or.inr ⟨hk, rfl⟩
    | cons Y rs =>
      simp only [RTree.collapse, RForest.ofTrees] at hsU
      rcases leafHub_cases hsU with ⟨k, p, inv, hk, (e | ⟨e, -⟩)⟩ | ⟨hk, (e | ⟨e, -⟩)⟩
      · simp only [RTree.equality.injEq, RForest.cons.injEq] at e
        exact Or.inl ⟨k, p, inv, hk, e.1⟩
      · cases e
      · simp only [RTree.equality.injEq, RForest.cons.injEq] at e
        exact Or.inr ⟨hk, e.1⟩
      · cases e
  have hG : ∀ g ∈ G, g.cornerNames = [] := fun g hg => by
    have := List.mem_takeWhile_imp hg; simpa using this
  have hch' : ch = G ++ X :: R' := by rw [← hLs]; exact (List.takeWhile_append_dropWhile).symm
  obtain ⟨rest, hlen, hsec0, hsec1⟩ := chain_sectors (gs := gp) hG hX
  rw [← hch'] at hlen hsec0 hsec1
  set secs := splitCorners (chainToks ch gp)
  -- the faces of the cleared record
  have hface : ∀ i, (∃ f ∈ r.faces, i ∈ f.1) → ((r.clearVertex x).faceWith i).1 = (r.faceWith i).1 ∧
      ((r.clearVertex x).faceWith i).2.1 = clearEntries r x secs (r.faceWith i) := by
    intro i hi'
    have h₁ := find?_clearFaces r ws x i secs r.faces (r.exprs, r.forms)
    rw [← hf] at h₁
    unfold Record.faceWith
    have hs' : (r.faces.find? fun f => decide (i ∈ f.1)).isSome := by
      rw [List.find?_isSome]; obtain ⟨f, hf', hi''⟩ := hi'; exact ⟨f, hf', by simpa using hi''⟩
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp hs'
    rw [hB] at h₁ ⊢
    cases h' : (r.clearVertex x).faces.find? fun f => decide (i ∈ f.1) with
    | none => rw [h'] at h₁; cases h₁
    | some B' =>
      rw [h'] at h₁
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h₁
      exact ⟨h₁.1, h₁.2⟩
  have hRx : r.graph.R x = r.graph.L d := hc.RR _ hP.Ld_lt
  have hstr : ∀ j, j ≠ r.graph.L d → (r.clearVertex x).stretchAt j = r.stretchAt j := by
    intro j hj
    unfold Record.stretchAt; rw [hs, hRx, lookup_appendStretch_ne _ _ hj]
  have hstrL : (r.clearVertex x).stretchAt (r.graph.L d) = r.stretchAt (r.graph.L d) ++
      G.map fun g => (r.graph.shore.getD x false, g) := by
    unfold Record.stretchAt; rw [hs, hRx, lookup_appendStretch_self]
  have hdist := hP.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdist
  have hxd : x ≠ d := fun e => hdist.1.2.2 e.symm
  have hleafT : (r.clearVertex x).vertexTreeAt d = r.vertexTreeAt d := by
    unfold Record.vertexTreeAt
    rw [hv, lookup_set_ne _ _ hxd fun _ => hP.hub_key_ne_d]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := (LeafPre.faceWith_mem (r := r.clearVertex x) (i := d)) (by
      obtain ⟨f, hfm, hd⟩ := hP.bigon
      have : f.1 ∈ (r.clearVertex x).faces.map Prod.fst := by
        rw [Record.clearVertex_faces_fst]; exact List.mem_map_of_mem hfm
      obtain ⟨f', hf', e⟩ := List.mem_map.mp this
      exact ⟨f', hf', by rw [e]; exact hd⟩)
    exact ⟨h₁, h₂⟩
  · have := (hP.wlpClear_faces_mem).2
    rw [hw, Record.clearVertex_graph] at this
    rw [Record.clearVertex_graph]
    exact this
  · -- the bigon
    obtain ⟨hB₁, hB₂⟩ := hface d hP.bigon
    rw [hB₂]
    obtain ⟨hBm, hdB⟩ := LeafPre.faceWith_mem hP.bigon
    set B := r.faceWith d
    have hxB : x ∈ B.1 := by have := hP.facesF B hBm d hdB; rwa [hP.F_d] at this
    have hBsub : ∀ y ∈ B.1, y = d ∨ y = x := by
      intro y hy
      obtain ⟨k, hk⟩ := hP.facesOrbit B hBm d hdB y hy
      rcases hP.F_iterate_d k with h | h
      · exact Or.inl (hk.symm.trans h)
      · exact Or.inr (hk.symm.trans h)
    have hBnd : B.1.Nodup := by
      obtain ⟨l₁, l₂, e₁⟩ := List.append_of_mem hBm
      have := hP.facesNodup
      rw [e₁, List.flatMap_append, List.flatMap_cons] at this
      exact this.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
    have hBlen := hP.faceLen B hBm
    have hB12 : B.1 = [d, x] ∨ B.1 = [x, d] := by
      have hp : B.1.Perm [d, x] := by
        refine (List.perm_ext_iff_of_nodup hBnd (by simp [Ne.symm hxd])).2 fun y => ?_
        constructor
        · intro hy; rcases hBsub y hy with rfl | rfl <;> simp
        · intro hy; simp at hy; rcases hy with rfl | rfl
          · exact hdB
          · exact hxB
      have hl := hp.length_eq
      match hB : B.1, hp with
      | [a, b], hp' =>
        rcases hBsub a (by rw [hB]; simp) with rfl | rfl
        · rcases hBsub b (by rw [hB]; simp) with rfl | rfl
          · exact absurd hBnd (by rw [hB]; simp)
          · exact Or.inl rfl
        · rcases hBsub b (by rw [hB]; simp) with rfl | rfl
          · exact Or.inr rfl
          · exact absurd hBnd (by rw [hB]; simp)
      | [], hp' => exact absurd hp'.length_eq (by simp)
      | [a], hp' => exact absurd hp'.length_eq (by simp)
      | a :: b :: c :: l, hp' => exact absurd hp'.length_eq (by simp)
    obtain ⟨e₁, e₂, hE⟩ : ∃ e₁ e₂, B.2.1 = [e₁, e₂] := by
      match h : B.2.1, hBlen with
      | [e₁, e₂], _ => exact ⟨e₁, e₂, rfl⟩
      | [], hl => rcases hB12 with h' | h' <;> rw [h'] at hl <;> simp at hl
      | [e], hl => rcases hB12 with h' | h' <;> rw [h'] at hl <;> simp at hl
      | a :: b :: c :: l, hl => rcases hB12 with h' | h' <;> rw [h'] at hl <;> simp at hl
    have hn1 : 1 ≤ secs.length := by omega
    have hentry_d : ∀ e, (d, e) ∈ B.1.zip B.2.1 → e = r.stretchItems (r.graph.R d) ++ (r.vertexTreeAt d).ritems :=
      fun e he => hP.leafEntry B hBm (d, e) he rfl
    have hentry_x : ∀ e, (x, e) ∈ B.1.zip B.2.1 →
        e.take (r.stretchItems (r.graph.R x)).length = r.stretchItems (r.graph.R x) := by
      intro e he
      have hpre := hP.entriesStart B hBm (x, e) he
      replace hpre : r.stretchItems (r.graph.R x) <+: e := hpre
      obtain ⟨t, ht⟩ := hpre
      rw [← ht]; exact List.take_left
    have hcd : clearEntry r x secs d x = fun en => en := by
      funext en; unfold clearEntry; rw [hRx, hP.sectorOf_Ld]
    have hcx : ∀ en, clearEntry r x secs x d en =
        en.take (r.stretchItems (r.graph.R x)).length ++ secItems (secs.getD 0 []) := by
      intro en; unfold clearEntry; rw [hP.sectorOf_Rd hn1]
    have hI : ((r.clearVertex x).leafInterval d).flatMap (fun t => t.2.ritems) =
        r.stretchItems (r.graph.R d) ++ (r.vertexTreeAt d).ritems ++ r.stretchItems (r.graph.L d) ++
          G.flatMap RTree.ritems := by
      unfold Record.leafInterval
      rw [Record.clearVertex_graph, hstr _ (fun e => hdist.2.1.1 e.symm), hleafT, hstrL]
      simp [Record.stretchItems, Record.stretchAt, List.flatMap_append, List.flatMap_map]
    rw [hI]
    rcases hB12 with h12 | h12
    · have hz : B.1.zip B.2.1 = [(d, e₁), (x, e₂)] := by rw [h12, hE]; rfl
      have hsl : faceSlots B = [((d, x), e₁), ((x, d), e₂)] := by unfold faceSlots; rw [h12, hE]; rfl
      have h₁ := hentry_d e₁ (by rw [hz]; simp)
      have h₂ := hentry_x e₂ (by rw [hz]; simp)
      unfold clearEntries
      rw [hsl]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [hcd, hcx, h₂, hsec0, h₁, hRx]
      simp only [List.append_assoc]
      exact List.Perm.refl _
    · have hz : B.1.zip B.2.1 = [(x, e₁), (d, e₂)] := by rw [h12, hE]; rfl
      have hsl : faceSlots B = [((x, d), e₁), ((d, x), e₂)] := by unfold faceSlots; rw [h12, hE]; rfl
      have h₁ := hentry_x e₁ (by rw [hz]; simp)
      have h₂ := hentry_d e₂ (by rw [hz]; simp)
      unfold clearEntries
      rw [hsl]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [hcd, hcx, h₁, hsec0, h₂, hRx]
      refine List.perm_append_comm.trans ?_
      simp only [List.append_assoc]
      exact List.Perm.refl _
  · -- the far side of `U` in the entry of `P_z`
    rw [Record.clearVertex_graph]
    obtain ⟨hY₁, hY₂⟩ := hface _ hP.beyond
    obtain ⟨hYm, hkY⟩ := LeafPre.faceWith_mem hP.beyond
    set ki := r.graph.leafKi d
    set Y := r.faceWith ki
    set L := Y.1.length
    set m := Y.1.idxOf ki
    have hm : m < L := List.idxOf_lt_length_of_mem hkY
    have hL1 : 1 ≤ L := by omega
    have hlenE := hP.faceLen Y hYm
    have hidx : (r.clearVertex x).leafIdx d = m := by
      unfold Record.leafIdx; rw [Record.clearVertex_graph, hY₁]
    have hmF : (r.clearVertex x).leafMF d = (r.stretchItems (r.graph.R ki)).length := by
      unfold Record.leafMF Record.stretchItems
      rw [Record.clearVertex_graph]
      have hne : r.graph.R ki ≠ r.graph.L d := by
        intro e
        have hk := hP.keep_R_ki
        rw [e, leafKeep_L] at hk; cases hk
      have := hstr _ hne
      unfold Record.stretchAt at this
      rw [this]
    rw [hidx, hmF, hY₂]
    -- the slot of `P_z`
    have hk : Y.1[m]'hm = ki := List.getElem_idxOf hm
    set k := (m + (L - 1)) % L
    have hkL : k < L := Nat.mod_lt _ (by omega)
    have hk1 : (k + 1) % L = m := by
      simp only [k]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show m + (L - 1) + 1 = m + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hm]
    have hwalk := hP.facesWalk Y hYm k hkL
    have hFa : r.graph.F (Y.1[k]'hkL) = ki := by
      rw [← hwalk]
      have key : ∀ j (hj : j < L), j = m → Y.1[j]'hj = ki := by rintro j hj rfl; exact hk
      exact key _ _ hk1
    have hak := hP.facesLt Y hYm _ (List.getElem_mem hkL)
    have hRa : r.graph.R (Y.1[k]'hkL) = r.graph.Linv^[3] x := by
      have h₁ : r.graph.Linv (r.graph.L (r.graph.R (Y.1[k]'hkL))) = r.graph.R (Y.1[k]'hkL) :=
        hc.Linv_L (hc.R_lt _ hak)
      have h₂ : r.graph.L (r.graph.R (Y.1[k]'hkL)) = ki := hFa
      rw [h₂] at h₁
      rw [← h₁]
      show r.graph.Linv (r.graph.Linv (r.graph.R d)) = r.graph.Linv (r.graph.Linv (r.graph.Linv x))
      rw [hP.Linv_x]
    have hn2 : 2 ≤ secs.length := hlen
    have hslot : (faceSlots Y)[m]? = some ((ki, Y.1[k]'hkL), Y.2.1[m]'(by omega)) := by
      unfold faceSlots
      rw [List.getElem?_eq_getElem (by simp [List.length_zip, List.length_rotate]; omega)]
      simp only [List.getElem_zip, List.getElem_rotate, Option.some.injEq, Prod.mk.injEq]
      refine ⟨⟨hk, ?_⟩, trivial⟩
      rfl
    have hpre := hP.entriesStart Y hYm (ki, Y.2.1[m]'(by omega))
      (List.mem_iff_getElem.mpr ⟨m, by simp; omega, by simp [hk]⟩)
    replace hpre : r.stretchItems (r.graph.R ki) <+: Y.2.1[m]'(by omega) := hpre
    obtain ⟨t, ht⟩ := hpre
    refine ⟨(Y.2.1[m]'(by omega)).take (r.stretchItems (r.graph.R ki)).length ++ secItems (secs.getD 1 []),
      rest, ?_, ?_⟩
    · unfold clearEntries
      rw [List.getElem?_map, hslot]
      simp only [Option.map_some, Option.some.injEq]
      unfold clearEntry
      rw [hRa, hP.sectorOf_third hn2]
    · rw [← ht, List.take_left, List.drop_left, hsec1]

/-- **The cleared record at an unshaded doubled leaf is as the move reads it**, when the cleared tree of the hub
splits. -/
theorem wlpClear_leafShape (hN : ∀ v ∈ r.vertexTrees, v.2.VertexNormal)
    (hsplit : ∃ U cz th, hubSplit ((wlpClear r d).vertexTreeAt ((wlpClear r d).graph.leafR₂ d)) = some (U, cz, th)) :
    LeafShape (wlpClear r d) d :=
  ⟨hP.wlpClear_leafTrees, hP.wlpClear_leafFaces hN hsplit, hP.wlpClear_keep⟩

end LeafPre

end SymPlGH.Paper.Section14Record
