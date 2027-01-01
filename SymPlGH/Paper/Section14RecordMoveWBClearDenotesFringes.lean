module

public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesVertsMatch
public import SymPlGH.Paper.Section14RecordMoveWLPMatch

/-!
# The fringes after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`)

After the pass at `k` the fringes of the state match the stretches of the record after the pass
(`PassAt.next_fringes`): the edge after `k` carries none; the edge before `k` carries its old fringes followed by the
moved ones, their legs renamed to `yf` (`PassAt.moved_match`), as the record carries its old stretch followed by the
moved stretch, whose legs the naming after the pass renames (`PassAt.toCTree_movedFz`); every other edge keeps its
fringes, and the record its stretch, whose trees stand for their old trees (`PassAt.toCTree_stretch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- The hanging trees of a list of stretches, each with its dart. -/
def stretchPairs (ss : List (ℕ × List (Bool × RTree))) : List (ℕ × RTree) :=
  ss.flatMap fun s => s.2.map fun t => (s.1, t.2)

theorem stretchPairs_keys (ss : List (ℕ × List (Bool × RTree))) :
    (stretchPairs ss).flatMap (fun x => x.2.keys) = (ss.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys := by
  simp [stretchPairs, List.flatMap_assoc, List.flatMap_map, Function.comp_def]

theorem mem_stretchPairs {ss : List (ℕ × List (Bool × RTree))} {j : ℕ} {l : List (Bool × RTree)}
    (h : ss.lookup j = some l) {t : Bool × RTree} (ht : t ∈ l) : (j, t.2) ∈ stretchPairs ss :=
  List.mem_flatMap.mpr ⟨(j, l), mem_of_lookup h, List.mem_map.mpr ⟨t, ht, rfl⟩⟩

namespace PassAt

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}
  (P : PassAt Kt K letters decs PM r nm e st r₀ ds T k yf ys)
include P

theorem stretch_keys_nodup : ((stretchPairs r.stretches).flatMap fun x => x.2.keys).Nodup := by
  rw [stretchPairs_keys]
  exact (List.nodup_append.mp (by rw [← List.flatMap_append]; exact P.keys_nodup)).2.1

/-- A tree of a stretch has its keys apart from those of another stretch. -/
theorem stretch_keys_apart {j j' : ℕ} (hjj : j ≠ j') {t t' : Bool × RTree} (ht : t ∈ r.stretchOf j)
    (ht' : t' ∈ r.stretchOf j') {κ : ℕ} (h : κ ∈ t.2.keys) (h' : κ ∈ t'.2.keys) : False := by
  unfold Record.stretchOf at ht ht'
  cases hl : r.stretches.lookup j with
  | none => rw [hl] at ht; simp at ht
  | some l =>
    cases hl' : r.stretches.lookup j' with
    | none => rw [hl'] at ht'; simp at ht'
    | some l' =>
      rw [hl, Option.getD_some] at ht
      rw [hl', Option.getD_some] at ht'
      have := SymPlGH.Decision.Even.Open.eq_of_mem_flatMap_nodup (fun x : ℕ × RTree => x.2.keys)
        P.stretch_keys_nodup (mem_stretchPairs hl ht) (mem_stretchPairs hl' ht') h h'
      exact hjj (congrArg Prod.fst this)

/-- A tree of a stretch is a tree of the stretches. -/
theorem stretch_mem {j : ℕ} {t : Bool × RTree} (ht : t ∈ r.stretchOf j) :
    t.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
  unfold Record.stretchOf at ht
  cases hl : r.stretches.lookup j with
  | none => rw [hl] at ht; simp at ht
  | some l =>
    rw [hl, Option.getD_some] at ht
    exact List.mem_flatMap.mpr ⟨_, mem_of_lookup hl, List.mem_map_of_mem ht⟩

/-- The key of the crossing of the pass is no key of a hanging tree. -/
theorem stretch_not_key {j : ℕ} {t : Bool × RTree} (ht : t ∈ r.stretchOf j) {κ : ℕ} (h : κ ∈ t.2.keys) :
    κ ≠ r.passKey (e k).val := by
  obtain ⟨-, -, -, -, -, -, -, -, hks, hkn⟩ := passWs_facts P.stage P.spot
  intro hκ
  cases hf : r.passFound (e k).val with
  | some x =>
    obtain ⟨κ₀, p, inv⟩ := x
    obtain ⟨v, hv, -, hvk, -⟩ := passFound_spec P.stage hf
    rw [hks _ _ _ hf] at hκ
    subst hκ
    exact not_mem_flatMap_append_nodup P.keys_nodup (List.mem_map_of_mem hv) (P.stretch_mem ht)
      (RTree.crossingKeys_sub_keys _ _ hvk) h
  | none =>
    rw [hkn hf] at hκ
    have := lt_keyBound_of_tree r (stretchOf_trees _ t ht) h
    omega

/-- **A hanging tree of another stretch stands, after the pass, for its old tree.** -/
theorem toCTree_stretch {j : ℕ} (hj : j ≠ r.graph.L (e k).val) {t : Bool × RTree} (ht : t ∈ r.stretchOf j) :
    t.2.toCTree (r.passWs (e k).val) P.nm' = t.2.toCTree r.program nm := by
  obtain ⟨more, hmore⟩ := P.ws_ext
  rw [hmore]
  refine RTree.toCTree_append r.program more P.stage.backward nm P.nm' t.2
    (P.stage.treesBelow _ (stretchOf_trees _ t ht)) fun κ hκ s i => ?_
  refine passNaming_of_ne _ _ _ _ _ _ _ _ (P.stretch_not_key ht hκ) (fun hI => ?_) s i
  obtain ⟨g, hg, hgκ⟩ := List.mem_flatMap.mp hI
  exact P.stretch_keys_apart hj ht hg hκ hgκ

/-- **A tree of the moved stretch stands, after the pass, for its old tree with the old legs renamed to `yf`.** -/
theorem toCTree_movedFz {t : Bool × RTree} (ht : t ∈ r.passFz (e k).val) :
    t.2.toCTree (r.passWs (e k).val) P.nm' =
      (t.2.toCTree r.program nm).mapLegs (renameTo (intervalLegs (st.fringes (st.S.left k))) yf) := by
  obtain ⟨more, hmore⟩ := P.ws_ext
  rw [hmore, RTree.toCTree_append r.program more P.stage.backward
      (Naming.comp (renameTo (intervalLegs (st.fringes (st.S.left k))) yf) nm) P.nm' t.2
      (P.stage.treesBelow _ (stretchOf_trees _ t ht)) fun κ hκ s i => ?_, RTree.toCTree_comp]
  exact passNaming_moved _ _ _ _ _ _ _ _ (P.stretch_not_key ht hκ) (List.mem_flatMap.mpr ⟨t, ht, hκ⟩) s i

/-- **The moved fringes, renamed, match the moved stretch after the pass.** -/
theorem moved_match : List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
    CTree.Matches Kt f.1 f.2 (g.2.toCTree (r.passWs (e k).val) P.nm'))
    (m2Renamed (st.fringes (st.S.left k)) yf) (r.passFz (e k).val) := by
  unfold m2Renamed
  rw [List.forall₂_map_left_iff]
  refine forall₂_imp_mem_pass P.fz_match fun f _ g hg hfg => ⟨hfg.1, ?_⟩
  rw [P.toCTree_movedFz hg]
  exact CTree.Matches.mapLegs _ hfg.2

/-- **The fringes after the pass match the stretches of the record after the pass.** -/
theorem next_fringes {F' : Dt → List (Bool × CTree)} (hF' : F' = Function.update (Function.update st.fringes
    (st.S.right k) (st.fringes (st.S.right k) ++ m2Renamed (st.fringes (st.S.left k)) yf)) (st.S.left k) []) :
    ∀ x, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
    CTree.Matches Kt f.1 f.2 (g.2.toCTree (r.passWs (e k).val) P.nm'))
    (F' x)
    (((moveStretch r.stretches (r.graph.L (e k).val) (r.graph.R (e k).val)).lookup (e x).val).getD []) := by
  intro x
  have hne : r.graph.L (e k).val ≠ r.graph.R (e k).val := fun h => P.spot.Rk_ne h.symm
  rw [lookup_moveStretch _ hne]
  rw [hF']
  have hold : ∀ y : Dt, (e y).val ≠ r.graph.L (e k).val → List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) =>
      f.1 = g.1 ∧ CTree.Matches Kt f.1 f.2 (g.2.toCTree (r.passWs (e k).val) P.nm'))
      (st.fringes y) ((r.stretches.lookup (e y).val).getD []) := fun y hy =>
    forall₂_imp_mem_pass (P.hFr y) fun f _ g hg hfg => ⟨hfg.1, by
      rw [P.toCTree_stretch hy (t := g) hg]; exact hfg.2⟩
  by_cases hxl : x = st.S.left k
  · subst hxl
    rw [Function.update_self, if_pos P.left_eq.symm]
    exact .nil
  · have hxl' : (e x).val ≠ r.graph.L (e k).val := by
      rw [P.left_eq]; exact fun h => hxl (e.injective (Fin.ext h))
    rw [Function.update_of_ne hxl, if_neg hxl']
    by_cases hxr : x = st.S.right k
    · subst hxr
      rw [Function.update_self, if_pos P.right_enum.symm]
      exact List.rel_append (hold _ hxl') P.moved_match
    · have hxr' : (e x).val ≠ r.graph.R (e k).val := by
        rw [P.right_enum]; exact fun h => hxr (e.injective (Fin.ext h))
      rw [Function.update_of_ne hxr, if_neg hxr', List.append_nil]
      exact hold _ hxl'

end PassAt

end SymPlGH.Paper.Section14Record
