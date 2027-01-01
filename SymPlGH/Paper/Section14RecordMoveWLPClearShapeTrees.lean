module

public import SymPlGH.Paper.Section14RecordMoveWLPClearShapeDarts

/-!
# The trees and stretches of the cleared record at an unshaded doubled leaf (proof of Lemma 14.11)

The clearing at the corner `P_x` of `x = R (L d)` (`wlpClear`) keeps the dart code, the darts of every face, every
stretch but that on the edge of `L d` (which gains the grafts at its end) and every vertex tree but that of the hub,
which is keyed by `x` after the clearing (`Record.clearVertex_faces_darts`, `appendStretch_keys`,
`wlpClear_vertexTrees`). So the trees of the cleared record are as the move reads them (`wlpClear_leafTrees`) when the
record before has one tree for each vertex, the tree of the leaf rooted at `d`, no stretch at a dart of the bigon, and
its stored faces white, listed along the walk of the faces, and the entry of `d` reads the stretch on the edge of
`R d` and then the items of the tree of the leaf.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The clearing keeps the darts of the faces and the stretches away from the edge of `x` -/

theorem clearFaces_darts (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      (clearFaces r ws x secs fs s).1.map (fun f => (f.1, f.2.1)) = fs.map fun f => (f.1, clearEntries r x secs f)
  | [], _ => rfl
  | f :: fs, s => by
    simp only [clearFaces, List.map_cons]
    rw [clearFaces_darts r ws x secs fs]

theorem Record.clearVertex_faces_darts (r : Record) (x : ℕ) :
    ∃ secs : List (List CTok), ((r.clearVertex x).faces.map (fun f => (f.1, f.2.1)) =
      r.faces.map fun f => (f.1, clearEntries r x secs f)) ∨
      (r.clearVertex x).faces = r.faces := by
  cases hcd : r.clearData x with
  | none => exact ⟨[], Or.inr (by unfold Record.clearVertex; rw [hcd])⟩
  | some data =>
    obtain ⟨ρ, ch, gp, ws⟩ := data
    refine ⟨splitCorners (chainToks ch gp), Or.inl ?_⟩
    rw [(Record.clearVertex_some hcd).2.2.1]
    exact clearFaces_darts r ws x _ r.faces _

/-- The darts of the faces of the cleared record: those of the record, face by face. -/
theorem Record.clearVertex_faces_fst (r : Record) (x : ℕ) :
    (r.clearVertex x).faces.map Prod.fst = r.faces.map Prod.fst := by
  obtain ⟨secs, h | h⟩ := r.clearVertex_faces_darts x
  · have := congrArg (List.map Prod.fst) h
    simpa [List.map_map, Function.comp_def] using this
  · rw [h]

theorem appendStretch_keys (ss : List (ℕ × List (Bool × RTree))) (i : ℕ) (more : List (Bool × RTree)) :
    ∀ s ∈ appendStretch ss i more, s.1 ∈ ss.map Prod.fst ∨ s.1 = i := by
  intro s hs
  unfold appendStretch at hs
  split_ifs at hs with h₁ h₂
  · obtain ⟨n, hn, e⟩ := List.getElem_of_mem hs
    rw [List.length_modify] at hn
    rw [List.getElem_modify] at e
    split_ifs at e with h₃
    · rw [← e]; exact Or.inl (List.mem_map.mpr ⟨ss[n], List.getElem_mem _, rfl⟩)
    · rw [← e]; exact Or.inl (List.mem_map_of_mem (List.getElem_mem _))
  · exact Or.inl (List.mem_map_of_mem hs)
  · rcases List.mem_append.mp hs with hs | hs
    · exact Or.inl (List.mem_map_of_mem hs)
    · simp only [List.mem_singleton] at hs; subst hs; exact Or.inr rfl

theorem nodup_set_of {α : Type} : ∀ {l : List α} {n : ℕ} {a : α}, l.Nodup →
    (∀ j (hj : j < l.length), j ≠ n → l[j] ≠ a) → (l.set n a).Nodup
  | [], _, _, _, _ => by simp
  | b :: l, 0, a, hl, h => by
    rw [List.set_cons_zero, List.nodup_cons]
    refine ⟨fun ha => ?_, (List.nodup_cons.mp hl).2⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem ha
    exact h (j + 1) (by simp; omega) (by omega) (by simpa using e)
  | b :: l, n + 1, a, hl, h => by
    rw [List.set_cons_succ, List.nodup_cons]
    refine ⟨fun hb => ?_, nodup_set_of (List.nodup_cons.mp hl).2 fun j hj hjn =>
      h (j + 1) (by simp; omega) (by omega)⟩
    rcases List.mem_or_eq_of_mem_set hb with hb | hb
    · exact (List.nodup_cons.mp hl).1 hb
    · exact h 0 (by simp) (by omega) (by simpa using hb)

/-! ## The record before the clearing -/

/-- **The record before the clearing at an unshaded doubled leaf at `d`**: its dart code is read from a map, and `d`
is a dart of a vertex of degree two whose two edges end consecutively at a hub of degree at least four, the face of `d`
white; the faces alternate in colour across an edge; it has one vertex tree for each vertex, with distinct root darts,
the tree of the leaf rooted at `d`, and one at the hub; every stored face is white. -/
structure LeafPre (r : Record) (d : ℕ) : Prop where
  fromMap : r.graph.FromMap
  dart : d < r.graph.count
  leafL : r.graph.L d ≠ d
  leafLL : r.graph.L (r.graph.L d) = d
  hub : r.graph.L (r.graph.R d) = r.graph.R (r.graph.L d)
  hubDeg : 4 ≤ ((List.range r.graph.count).filter fun i =>
    decide (r.graph.SameCycle r.graph.L (r.graph.R d) i)).length
  white : r.graph.shadedAt d = false
  shadedR : ∀ i < r.graph.count, r.graph.shadedAt (r.graph.R i) = !r.graph.shadedAt i
  vertexKeys : (r.vertexTrees.map Prod.fst).Nodup
  vertexOne : ∀ v ∈ r.vertexTrees, ∀ w ∈ r.vertexTrees, r.graph.sameVertex v.1 w.1 = true → v.1 = w.1
  vertexLt : ∀ v ∈ r.vertexTrees, v.1 < r.graph.count
  leafTree : (d, r.vertexTreeAt d) ∈ r.vertexTrees
  hubEntry : r.hubIndex (r.graph.leafR₂ d) < r.vertexTrees.length
  hubCorners : 0 < (r.vertexTrees[r.hubIndex (r.graph.leafR₂ d)]'hubEntry).2.corners
  facesWhite : ∀ f ∈ r.faces, ∀ i ∈ f.1, r.graph.shadedAt i = false
  shadedF : ∀ i < r.graph.count, r.graph.shadedAt (r.graph.F i) = r.graph.shadedAt i
  stretchesShaded : ∀ s ∈ r.stretches, r.graph.shadedAt s.1 = true
  facesOrbit : ∀ f ∈ r.faces, ∀ i ∈ f.1, ∀ j ∈ f.1, ∃ k, r.graph.F^[k] i = j
  facesF : ∀ f ∈ r.faces, ∀ i ∈ f.1, r.graph.F i ∈ f.1
  facesWalk : ∀ f ∈ r.faces, ∀ k (hk : k < f.1.length),
    f.1[(k + 1) % f.1.length]'(Nat.mod_lt _ (by omega)) = r.graph.F (f.1[k])
  facesNodup : (r.faces.flatMap Prod.fst).Nodup
  facesLt : ∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count
  faceLen : ∀ f ∈ r.faces, f.2.1.length = f.1.length
  entriesStart : r.EntriesStart
  stretchKeys : (r.stretches.map Prod.fst).Nodup
  leafEntry : ∀ f ∈ r.faces, ∀ a ∈ f.1.zip f.2.1, a.1 = d →
    a.2 = r.stretchItems (r.graph.R d) ++ (r.vertexTreeAt d).ritems
  bigon : ∃ f ∈ r.faces, d ∈ f.1
  beyond : ∃ f ∈ r.faces, r.graph.leafKi d ∈ f.1

variable {r : Record} {d : ℕ}

namespace LeafPre

variable (hP : LeafPre r d)
include hP

theorem Ld_lt : r.graph.L d < r.graph.count := hP.fromMap.L_lt _ hP.dart
theorem Rd_lt : r.graph.R d < r.graph.count := hP.fromMap.R_lt _ hP.dart
theorem x_lt : r.graph.leafR₂ d < r.graph.count := hP.fromMap.R_lt _ hP.Ld_lt
theorem ki_lt : r.graph.leafKi d < r.graph.count := hP.fromMap.Linv_lt hP.Rd_lt

/-- `L (L⁻¹ (R d)) = R d`. -/
theorem L_ki : r.graph.L (r.graph.leafKi d) = r.graph.R d := hP.fromMap.L_Linv hP.Rd_lt

/-- The hub does not have degree two. -/
theorem hub_not_two : r.graph.L (r.graph.L (r.graph.R d)) ≠ r.graph.R d := by
  intro h2
  have hsub : ((List.range r.graph.count).filter fun i =>
      decide (r.graph.SameCycle r.graph.L (r.graph.R d) i)) ⊆ [r.graph.R d, r.graph.L (r.graph.R d)] := by
    intro j hj
    obtain ⟨-, hj⟩ := List.mem_filter.mp hj
    have hs := of_decide_eq_true hj
    unfold DartCode.SameCycle at hs
    obtain ⟨k, -, hk⟩ := List.any_eq_true.mp hs
    rw [beq_iff_eq] at hk
    rcases DartCode.FromMap.iterate_leaf hP.fromMap hP.Rd_lt h2 k with h | h <;> rw [h] at hk <;> simp [← hk]
  have := (List.subperm_of_subset ((List.nodup_range).filter _) hsub).length_le
  have := hP.hubDeg
  simp at *; omega

omit hP in
theorem shore_ne_of {i j : ℕ} (h : r.graph.shore.getD i false ≠ r.graph.shore.getD j false) : i ≠ j :=
  fun e => h (e ▸ rfl)

/-- **The stretch on the edge before `P_z` survives the move.** -/
theorem keep_R_ki : r.graph.leafKeep d (r.graph.R (r.graph.leafKi d)) = true := by
  have hc := hP.fromMap
  have hki := hP.ki_lt
  have hRR : r.graph.R (r.graph.R (r.graph.leafKi d)) = r.graph.leafKi d := hc.RR _ hki
  have sR := hc.shore_R _ hki
  have sL := hc.shore_L _ hki
  have sRd := hc.shore_R d hP.dart
  have sLd := hc.shore_L d hP.dart
  have sRLd := hc.shore_R _ hP.Ld_lt
  rw [hP.L_ki] at sL
  simp only [DartCode.leafKeep, DartCode.leafGone, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff,
    decide_eq_false_iff_not]
  refine ⟨⟨⟨fun e => ?_, fun e => ?_⟩, fun e => ?_⟩, fun e => ?_⟩
  · -- `R ki = d`: then `ki = R d`, and `L (R d) = R d`
    have : r.graph.leafKi d = r.graph.R d := by rw [← hRR, e]
    have h1 := hP.L_ki; rw [this, hP.hub] at h1
    exact hP.leafL (hc.R_inj hP.Ld_lt hP.dart h1)
  · -- `R ki = L d`: then `ki = R (L d)` and the hub has degree two
    have : r.graph.leafKi d = r.graph.R (r.graph.L d) := by rw [← hRR, e]
    have h1 := hP.L_ki; rw [this, ← hP.hub] at h1
    exact hP.hub_not_two h1
  · -- `R ki = R d`: then `ki = d`, of the other shore than `R d`
    have : r.graph.leafKi d = d := hc.R_inj hki hP.dart e
    rw [this] at sL; rw [sRd] at sL; cases r.graph.shore.getD d false <;> simp at sL
  · -- `R ki = R (L d)`: then `ki = L d`, of the other shore than `R d`
    have : r.graph.leafKi d = r.graph.L d := hc.R_inj hki hP.Ld_lt e
    rw [this, sLd, sRd] at sL; cases r.graph.shore.getD d false <;> simp at sL

/-- **The face of the edge before `P_z` is shaded.** -/
theorem shaded_R_ki : r.graph.shadedAt (r.graph.R (r.graph.leafKi d)) = true := by
  obtain ⟨f, hf, hk⟩ := hP.beyond
  rw [hP.shadedR _ hP.ki_lt, hP.facesWhite f hf _ hk]; rfl

theorem distinct : [d, r.graph.L d, r.graph.R d, r.graph.R (r.graph.L d)].Nodup :=
  hP.fromMap.leaf_distinct hP.dart hP.leafL

/-- The bigon is the face `[d, R (L d)]`. -/
theorem F_d : r.graph.F d = r.graph.leafR₂ d := hP.hub

theorem F_x : r.graph.F (r.graph.leafR₂ d) = d := by
  show r.graph.L (r.graph.R (r.graph.R (r.graph.L d))) = d
  rw [hP.fromMap.RR _ hP.Ld_lt, hP.leafLL]

theorem F_iterate_d (k : ℕ) : r.graph.F^[k] d = d ∨ r.graph.F^[k] d = r.graph.leafR₂ d := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · rw [h, hP.F_d]; exact Or.inr rfl
    · rw [h, hP.F_x]; exact Or.inl rfl

theorem shaded_Rd : r.graph.shadedAt (r.graph.R d) = true := by
  rw [hP.shadedR d hP.dart, hP.white]; rfl

theorem shaded_Ld : r.graph.shadedAt (r.graph.L d) = true := by
  have h := hP.shadedF _ hP.Rd_lt
  have e : r.graph.F (r.graph.R d) = r.graph.L d := by
    show r.graph.L (r.graph.R (r.graph.R d)) = _; rw [hP.fromMap.RR d hP.dart]
  rw [e, hP.shaded_Rd] at h; exact h

theorem shaded_x : r.graph.shadedAt (r.graph.leafR₂ d) = false := by
  show r.graph.shadedAt (r.graph.R (r.graph.L d)) = false
  rw [hP.shadedR _ hP.Ld_lt, hP.shaded_Ld]; rfl

theorem ki_ne_d : r.graph.leafKi d ≠ d := by
  intro e
  have sL := hP.fromMap.shore_L _ hP.ki_lt
  rw [hP.L_ki, e, hP.fromMap.shore_R d hP.dart] at sL
  cases r.graph.shore.getD d false <;> simp at sL

theorem ki_ne_x : r.graph.leafKi d ≠ r.graph.leafR₂ d := by
  intro e
  have h1 := hP.L_ki
  rw [e] at h1
  apply hP.hub_not_two
  show r.graph.L (r.graph.L (r.graph.R d)) = r.graph.R d
  rw [hP.hub]; exact h1

end LeafPre

/-! ## The trees, stretches and faces of the cleared record -/

namespace LeafPre

variable (hP : LeafPre r d)
include hP

theorem hub_getElem : r.graph.sameVertex (r.vertexTrees[r.hubIndex (r.graph.leafR₂ d)]'hP.hubEntry).1
    (r.graph.leafR₂ d) = true := List.findIdx_getElem (w := hP.hubEntry)

/-- **The cleared record**: the tree of the hub keyed by `x`, the stretch on the edge of `L d` extended, and the faces
with their darts. -/
theorem wlpClear_parts : ∃ (T : RTree) (more : List (Bool × RTree)),
    (wlpClear r d).vertexTrees = r.vertexTrees.set (r.hubIndex (r.graph.leafR₂ d)) (r.graph.leafR₂ d, T) ∧
    (wlpClear r d).stretches = appendStretch r.stretches (r.graph.L d) more ∧
    (wlpClear r d).graph = r.graph ∧ (wlpClear r d).faces.map Prod.fst = r.faces.map Prod.fst := by
  have hcd : ∃ data, r.clearData (r.graph.leafR₂ d) = some data := by
    unfold Record.clearData; simp only [hP.hubEntry, ↓reduceDIte]; exact ⟨_, rfl⟩
  obtain ⟨⟨ρ, ch, gp, ws⟩, hcd⟩ := hcd
  obtain ⟨hv, hs, -⟩ := Record.clearVertex_some hcd
  have hRx : r.graph.R (r.graph.leafR₂ d) = r.graph.L d := hP.fromMap.RR _ hP.Ld_lt
  refine ⟨_, (ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD (r.graph.leafR₂ d) false, g),
    hv, ?_, Record.clearVertex_graph r _, Record.clearVertex_faces_fst r _⟩
  show (r.clearVertex (r.graph.leafR₂ d)).stretches = _
  rw [hs, hRx]

/-- **The trees of the cleared record as the move reads them.** -/
theorem wlpClear_leafTrees : LeafTrees (wlpClear r d) d := by
  obtain ⟨T, more, hv, hs, hg, -⟩ := hP.wlpClear_parts
  have hc := hP.fromMap
  have hdist := hP.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdist
  obtain ⟨⟨hdL, hdR, hdx⟩, ⟨hLR, hLx⟩, hRx⟩ := hdist
  set x := r.graph.leafR₂ d
  set n := r.hubIndex x
  have hn := hP.hubEntry
  -- the key of the hub entry is not `d`
  have hv₀ := hP.hub_getElem
  have hkey_ne_d : (r.vertexTrees[n]'hn).1 ≠ d := by
    intro e
    rw [e] at hv₀
    have hxd := hc.sameVertex_leaf (y := x) hP.dart hP.x_lt hP.leafLL
    -- `sameVertex d x` gives `x ∈ {d, L d}`: from `L^[k] d = x`
    unfold DartCode.sameVertex at hv₀
    obtain ⟨k, -, hk⟩ := List.any_eq_true.mp hv₀
    rw [beq_iff_eq] at hk
    rcases DartCode.FromMap.iterate_leaf hc hP.dart hP.leafLL k with h | h
    · exact hdx (h.symm.trans hk)
    · exact hLx (h.symm.trans hk)
  refine ⟨hg ▸ hc, hg ▸ hP.dart, hg ▸ hP.leafL, ?_, ?_, ?_, hg ▸ ⟨hP.keep_R_ki, hP.shaded_R_ki⟩⟩
  · -- distinct root darts
    rw [hv, List.map_set]
    refine nodup_set_of hP.vertexKeys ?_
    intro j hj hjn e
    simp only [List.length_map] at hj
    have hje : (r.vertexTrees[j]'hj).1 = x := by simpa using e
    have h₁ := hP.vertexOne _ (List.getElem_mem hn) _ (List.getElem_mem hj) (by rw [hje]; exact hv₀)
    have e2 : (r.vertexTrees.map Prod.fst)[j]'(by simpa using hj) =
        (r.vertexTrees.map Prod.fst)[n]'(by simpa using hn) := by simpa using h₁.symm
    exact hjn ((List.Nodup.getElem_inj_iff hP.vertexKeys).mp e2)
  · -- the leaf keeps its tree, rooted at `d`
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hP.leafTree
    have hjn : j ≠ n := by
      rintro rfl; exact hkey_ne_d (by rw [hje])
    have hmem : (d, r.vertexTreeAt d) ∈ (wlpClear r d).vertexTrees := by
      rw [hv]
      rw [← hje]
      exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by rw [List.getElem_set_ne (Ne.symm hjn)]⟩
    unfold Record.vertexTreeAt
    have hs' := lookup_isSome_of_mem hmem
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs'
    rw [ht]
    exact mem_of_lookup_eq_some ht
  · -- no stretch at `d` or at `x`
    intro s hsm
    rw [hs] at hsm
    rcases appendStretch_keys _ _ _ s hsm with h | h
    · obtain ⟨s', hs', e⟩ := List.mem_map.mp h
      have hsh := hP.stretchesShaded s' hs'
      rw [e] at hsh
      refine ⟨fun e' => ?_, fun e' => ?_⟩
      · rw [e', hP.white] at hsh; cases hsh
      · rw [e', hg, hP.shaded_x] at hsh; cases hsh
    · rw [h, hg]; exact ⟨hP.leafL, hLx⟩

/-- **The faces other than the bigon have surviving darts only**, in the cleared record. -/
theorem wlpClear_keep :
    ∀ f ∈ (wlpClear r d).faces, d ∉ f.1 → ∀ i ∈ f.1, (wlpClear r d).graph.leafKeep d i = true := by
  obtain ⟨T, more, -, -, hg, hf⟩ := hP.wlpClear_parts
  intro f hfm hdf i hi
  have : f.1 ∈ r.faces.map Prod.fst := by rw [← hf]; exact List.mem_map_of_mem hfm
  obtain ⟨f₀, hf₀, e⟩ := List.mem_map.mp this
  rw [← e] at hdf hi
  have hw := hP.facesWhite f₀ hf₀ i hi
  rw [hg]
  simp only [DartCode.leafKeep, DartCode.leafGone, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff,
    decide_eq_false_iff_not]
  refine ⟨⟨⟨fun e' => hdf (e' ▸ hi), fun e' => ?_⟩, fun e' => ?_⟩, fun e' => ?_⟩
  · rw [e', hP.shaded_Ld] at hw; cases hw
  · rw [e', hP.shaded_Rd] at hw; cases hw
  · have := hP.facesF f₀ hf₀ i hi
    have hx : r.graph.F (r.graph.R (r.graph.L d)) = d := hP.F_x
    rw [e', hx] at this; exact hdf this

omit hP in
theorem faceWith_mem {r : Record} {i : ℕ} (h : ∃ f ∈ r.faces, i ∈ f.1) : r.faceWith i ∈ r.faces ∧ i ∈ (r.faceWith i).1 := by
  unfold Record.faceWith
  have hs : (r.faces.find? fun f => decide (i ∈ f.1)).isSome := by
    rw [List.find?_isSome]; obtain ⟨f, hf, hi⟩ := h; exact ⟨f, hf, by simpa using hi⟩
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hs
  rw [hf, Option.getD_some]
  exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

/-- **The bigon and the face beyond are faces of the cleared record**, and the face beyond is not the bigon. -/
theorem wlpClear_faces_mem :
    ((wlpClear r d).faceWith d ∈ (wlpClear r d).faces ∧ d ∈ ((wlpClear r d).faceWith d).1) ∧
    ((wlpClear r d).faceWith ((wlpClear r d).graph.leafKi d) ∈ (wlpClear r d).faces ∧
      (wlpClear r d).graph.leafKi d ∈ ((wlpClear r d).faceWith ((wlpClear r d).graph.leafKi d)).1 ∧
      d ∉ ((wlpClear r d).faceWith ((wlpClear r d).graph.leafKi d)).1) := by
  obtain ⟨T, more, -, -, hg, hf⟩ := hP.wlpClear_parts
  have lift : ∀ i, (∃ f ∈ r.faces, i ∈ f.1) → ∃ f ∈ (wlpClear r d).faces, i ∈ f.1 := by
    rintro i ⟨f, hfm, hi⟩
    have : f.1 ∈ (wlpClear r d).faces.map Prod.fst := by rw [hf]; exact List.mem_map_of_mem hfm
    obtain ⟨f', hf', e⟩ := List.mem_map.mp this
    exact ⟨f', hf', by rw [e]; exact hi⟩
  have back : ∀ f ∈ (wlpClear r d).faces, ∃ f₀ ∈ r.faces, f₀.1 = f.1 := by
    intro f hfm
    have : f.1 ∈ r.faces.map Prod.fst := by rw [← hf]; exact List.mem_map_of_mem hfm
    exact List.mem_map.mp this
  refine ⟨faceWith_mem (lift d hP.bigon), ?_⟩
  rw [hg]
  obtain ⟨h₁, h₂⟩ := faceWith_mem (lift _ hP.beyond)
  refine ⟨h₁, h₂, fun hd => ?_⟩
  obtain ⟨f₀, hf₀, e⟩ := back _ h₁
  rw [← e] at hd h₂
  obtain ⟨k, hk⟩ := hP.facesOrbit f₀ hf₀ d hd _ h₂
  rcases hP.F_iterate_d k with h | h
  · exact hP.ki_ne_d (hk.symm.trans h)
  · exact hP.ki_ne_x (hk.symm.trans h)

end LeafPre

end SymPlGH.Paper.Section14Record
