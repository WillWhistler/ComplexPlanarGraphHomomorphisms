module

public import SymPlGH.Even.Direct.Tag1Counts
public import SymPlGH.Even.Direct.Tag3.Tag3NamesRun

/-!
# The names of the drawing after the black bigon move

Lemma 14.23 (the count). The black bigon move names its new ribbons in the slots
`(k, j)` above the base of the state (`sweepName`): its steps `k` are at most ten plus twice the leaves of the
interval, and the indices `j` at most a multiple of the weight of the interval and of the material read by the
preparation (`tag1Slots`). Every other ribbon it writes is a ribbon of the drawing or a name of the written data. So a
bound on the names of the drawing that is at least the slots of the move is kept by every step (`names_sweep_le`,
`names_tag1Prepare_le`, `names_closeFace_le`), and bounds the ribbons of the drawing after the move
(`names_tag1Write_le`). Every step keeps in the same way any property of the names that the slots and the names it
reads have (`NamesIn`, `names_sweep_in`, `names_tag1Prepare_in`, `names_closeFace_in`, `names_tag1Write_in`); a bound
is one such property.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The names of a fringe leaf are at most `X`. -/
def LeafNamesLe (X : ℕ) (f : FringeLeaf) : Prop :=
  f.input ≤ X ∧ f.leg ≤ X ∧ f.hostIn ≤ X ∧ f.hostOut ≤ X ∧ ∀ l ∈ f.links, l.1 ≤ X ∧ l.2.1 ≤ X ∧ l.2.2.1 ≤ X

/-- The names of a fringe leaf have the property `P`. -/
def LeafNamesIn (P : ℕ → Prop) (f : FringeLeaf) : Prop :=
  P f.input ∧ P f.leg ∧ P f.hostIn ∧ P f.hostOut ∧ ∀ l ∈ f.links, P l.1 ∧ P l.2.1 ∧ P l.2.2.1

/-- The old ribbons of a leaf with names in `P` are in `P`. -/
theorem leafOld_in {P : ℕ → Prop} {f : FringeLeaf} (h : LeafNamesIn P f) : ∀ e ∈ leafOld f, P e := by
  intro e he
  rcases leafOld_names f e he with rfl | ⟨l, hl, rfl | rfl⟩
  · exact h.1
  · exact (h.2.2.2.2 l hl).1
  · exact (h.2.2.2.2 l hl).2.1

/-- The old ribbons of a leaf with names at most `X` are at most `X`. -/
theorem leafOld_le {X : ℕ} {f : FringeLeaf} (h : LeafNamesLe X f) : ∀ e ∈ leafOld f, e ≤ X :=
  leafOld_in (P := (· ≤ X)) h

/-- The legs of a chain with names in `P` are in `P`. -/
theorem linkLegs_in {P : ℕ → Prop} (prev : ℕ) (links : List StripLink) (hp : P prev) (hl : ∀ l ∈ links, P l.2.2.1) :
    ∀ x ∈ linkLegs prev links, P x := by
  intro x hx
  rcases linkLegs_names prev links x hx with rfl | ⟨l, hl', rfl⟩
  · exact hp
  · exact hl l hl'

/-- The legs of a chain with names at most `X` are at most `X`. -/
theorem linkLegs_le {X : ℕ} (prev : ℕ) (links : List StripLink) (hp : prev ≤ X) (hl : ∀ l ∈ links, l.2.2.1 ≤ X) :
    ∀ x ∈ linkLegs prev links, x ≤ X :=
  linkLegs_in (P := (· ≤ X)) prev links hp hl

/-- The internal ribbons of a path with names in `P` are in `P`. -/
theorem pathInternal_in {P : ℕ → Prop} {fs : List FringeLeaf} (h : ∀ f ∈ fs, LeafNamesIn P f) :
    ∀ x ∈ pathInternal fs, P x := by
  intro x hx
  obtain ⟨f, hf, e⟩ := pathInternal_names fs x hx
  rcases e with rfl | rfl | ⟨l, hl, rfl⟩
  · exact (h f hf).2.2.2.1
  · exact (h f hf).2.1
  · exact ((h f hf).2.2.2.2 l hl).2.2

/-- The internal ribbons of a path with names at most `X` are at most `X`. -/
theorem pathInternal_le {X : ℕ} {fs : List FringeLeaf} (h : ∀ f ∈ fs, LeafNamesLe X f) :
    ∀ x ∈ pathInternal fs, x ≤ X :=
  pathInternal_in (P := (· ≤ X)) h

/-- Shifting a path keeps the leaf names in `P`. -/
theorem shiftPath_leafNamesIn {a h : ℕ} {P : ℕ → Prop} {fs : List FringeLeaf} (ha : P a) (hh : P h)
    (hfs : ∀ f ∈ fs, LeafNamesIn P f) : ∀ f ∈ shiftPath a h fs, LeafNamesIn P f := by
  intro f' hf'
  obtain ⟨f, hf, e₁, e₂, e₃, e₄, e₅⟩ := shiftPath_names a h fs f' hf'
  obtain ⟨a₁, a₂, -, a₄, a₅⟩ := hfs f hf
  refine ⟨by rw [e₁]; exact a₁, by rw [e₂]; exact a₂, ?_, ?_, by rw [e₃]; exact a₅⟩
  · rcases e₄ with e | ⟨g, hg, e⟩
    · rw [e]; exact ha
    · rw [e]; exact (hfs g hg).2.2.1
  · rcases e₅ with e | e
    · rw [e]; exact hh
    · rw [e]; exact a₄

/-- Shifting a path keeps the leaf names at most `X`. -/
theorem shiftPath_leafNames {X a h : ℕ} {fs : List FringeLeaf} (ha : a ≤ X) (hh : h ≤ X)
    (hfs : ∀ f ∈ fs, LeafNamesLe X f) : ∀ f ∈ shiftPath a h fs, LeafNamesLe X f :=
  shiftPath_leafNamesIn (P := (· ≤ X)) ha hh hfs

/-- A renamed leaf keeps a property of its names when the renaming gives it to the old ribbons of the leaf. -/
theorem renameLeaf_leafNamesOn {P : ℕ → Prop} {σ : ℕ → ℕ} {f : FringeLeaf} (h : LeafNamesIn P f)
    (hσ : ∀ e ∈ leafOld f, P (σ e)) : LeafNamesIn P (renameLeaf σ f) := by
  obtain ⟨-, a₂, a₃, a₄, a₅⟩ := h
  refine ⟨hσ _ List.mem_cons_self, a₂, a₃, a₄, fun l hl => ?_⟩
  simp only [renameLeaf, List.mem_map] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  have h₁ : l'.1 ∈ leafOld f := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l', hl', by simp⟩)
  have h₂ : l'.2.1 ∈ leafOld f := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l', hl', by simp⟩)
  exact ⟨hσ _ h₁, hσ _ h₂, (a₅ l' hl').2.2⟩

/-- Renaming into `P` keeps the leaf names in `P`. -/
theorem renameLeaf_leafNamesIn {P : ℕ → Prop} {σ : ℕ → ℕ} {f : FringeLeaf} (h : LeafNamesIn P f) (hσ : ∀ e, P (σ e)) :
    LeafNamesIn P (renameLeaf σ f) :=
  renameLeaf_leafNamesOn h fun e _ => hσ e

/-- Renaming below `X` keeps the leaf names at most `X`. -/
theorem renameLeaf_leafNames {X : ℕ} {σ : ℕ → ℕ} {f : FringeLeaf} (h : LeafNamesLe X f) (hσ : ∀ e, σ e ≤ X) :
    LeafNamesLe X (renameLeaf σ f) :=
  renameLeaf_leafNamesIn (P := (· ≤ X)) h hσ

/-! ## The slots of a step -/

/-- The clearing chain has its new names in `P` when the sweep names are. -/
theorem clearChain_in {base K J : ℕ} {P : ℕ → Prop} {os : List ℕ} (hs : ∀ j ≤ J, P (sweepName base K j))
    (hJ : 2 * os.length ≤ J) : ∀ t ∈ clearChain base K os 0, P t.2.1 ∧ P t.2.2 := by
  intro t ht
  obtain ⟨-, ⟨j, hj, e⟩, ⟨j', hj', e'⟩⟩ := clearChain_mem_names base K os 0 t ht
  rw [e, e']
  exact ⟨hs j (by omega), hs j' (by omega)⟩

/-- The clearing chain has its new names at most `X` when the sweep names are. -/
theorem clearChain_le {base K X J : ℕ} {os : List ℕ} (hs : ∀ j ≤ J, sweepName base K j ≤ X)
    (hJ : 2 * os.length ≤ J) : ∀ t ∈ clearChain base K os 0, t.2.1 ≤ X ∧ t.2.2 ≤ X :=
  clearChain_in (P := (· ≤ X)) hs hJ

/-- The reversed clearing chain has its new names in `P` when the sweep names are. -/
theorem clearChainRev_in {base K J : ℕ} {P : ℕ → Prop} {os : List ℕ} (hs : ∀ j ≤ J, P (sweepName base K j))
    (hJ : 2 * os.length ≤ J) : ∀ t ∈ clearChainRev base K os, P t.2.1 ∧ P t.2.2 := by
  intro t ht
  obtain ⟨-, h₂, h₃⟩ := revChain_names ht
  have hts := clearChain_in (os := os.reverse) hs (by rw [List.length_reverse]; exact hJ)
  obtain ⟨t₂, ht₂, e₂⟩ := List.mem_map.mp h₂
  obtain ⟨t₃, ht₃, e₃⟩ := List.mem_map.mp h₃
  rw [← e₂, ← e₃]
  exact ⟨(hts t₂ ht₂).1, (hts t₃ ht₃).2⟩

/-- The output of a chain with names in `P` is in `P`. -/
theorem chainOut_in {yIn : ℕ} {P : ℕ → Prop} {ts : List (ℕ × ℕ × ℕ)} (hy : P yIn) (hts : ∀ t ∈ ts, P t.2.1 ∧ P t.2.2) :
    P (chainOut yIn ts) := by
  rcases chainOut_eq_or_mem yIn ts with e | e
  · rw [e]; exact hy
  · obtain ⟨t, ht, e'⟩ := List.mem_map.mp e
    rw [← e']; exact (hts t ht).2

/-- The output of a chain with names at most `X` is at most `X`. -/
theorem chainOut_le {yIn X : ℕ} {ts : List (ℕ × ℕ × ℕ)} (hy : yIn ≤ X) (hts : ∀ t ∈ ts, t.2.1 ≤ X ∧ t.2.2 ≤ X) :
    chainOut yIn ts ≤ X :=
  chainOut_in (P := (· ≤ X)) hy hts

/-- The pass name of the sweep is in `P` when the sweep names are. -/
theorem sweepPassName_in {base k K J : ℕ} {P : ℕ → Prop} {rest : List FringeLeaf}
    (hs : ∀ k' ≤ K, ∀ j ≤ J, P (sweepName base k' j))
    (hk : k ≤ K) (hJ : 6 + 2 * (rest.map fun f => f.links.length + 2).sum ≤ J) (e : ℕ) :
    P (sweepPassName base k rest e) := by
  unfold sweepPassName passName
  have h₁ := List.idxOf_le_length (l := rest.flatMap leafOld) (a := e)
  have h₂ := length_leafOld_le_sum rest
  exact hs k hk _ (by omega)

/-- The pass name of the sweep is at most `X` when the sweep names are. -/
theorem sweepPassName_le {base k K J X : ℕ} {rest : List FringeLeaf} (hs : ∀ k' ≤ K, ∀ j ≤ J, sweepName base k' j ≤ X)
    (hk : k ≤ K) (hJ : 6 + 2 * (rest.map fun f => f.links.length + 2).sum ≤ J) (e : ℕ) :
    sweepPassName base k rest e ≤ X :=
  sweepPassName_in (P := (· ≤ X)) hs hk hJ e

/-- A drawing has its names below `X`. -/
abbrev NamesLe (X : ℕ) (m : Macro) : Prop := ∀ e ∈ m.2.1.map Prod.fst, e ≤ X

/-- A drawing has its names with the property `P`. -/
abbrev NamesIn (P : ℕ → Prop) (m : Macro) : Prop := ∀ e ∈ m.2.1.map Prod.fst, P e

/-- Merging a region keeps all names in `P`. -/
theorem names_mergeRegion_in {m : Macro} {R : List MacroVertex} {I : List ℕ} {pairs : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hm : NamesIn P m) : NamesIn P (m.mergeRegion R I pairs) := by
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact hm _ (List.mem_map_of_mem (List.mem_filter.mp hr).1)

/-- Merging a region keeps all names at most `X`, when its new names are. -/
theorem names_mergeRegion_le {m : Macro} {R : List MacroVertex} {I : List ℕ} {pairs : List (ℕ × ℕ)} {X : ℕ}
    (hm : NamesLe X m) : NamesLe X (m.mergeRegion R I pairs) :=
  names_mergeRegion_in (P := (· ≤ X)) hm

/-- Writing a junction keeps all names in `P`, when its new names are in `P`. -/
theorem names_junctionAfter_in {m : Macro} {label legIn yIn y legOut yo e₀ : ℕ} {P : ℕ → Prop} (hm : NamesIn P m)
    (hyo : P yo) :
    NamesIn P (m.junctionAfter label legIn yIn y legOut yo e₀) := by
  unfold Macro.junctionAfter
  exact names_replaceRegion_in hm fun p hp => by
    rw [List.mem_singleton] at hp
    rw [hp]
    exact hyo

/-- The leaves of the interval of the sweep have their names with every property of the names of the leaves of `d`
and `e = face d`, of the host ribbons of `d` and of the slots of the pass of the corner of `d`. -/
theorem tag1Interval_leafNamesIn (M : LiveMap) (hostIn : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (d b : ℕ) {J : ℕ}
    {P : ℕ → Prop}
    (hhd : P (hostIn d)) (hnd : P (hostName (M.name d))) (hfd : ∀ f ∈ fringe d, LeafNamesIn P f)
    (hfe : ∀ f ∈ fringe (M.face d), LeafNamesIn P f) (hs : ∀ j ≤ J, P (sweepName b 0 j))
    (hJ : 5 + 2 * ((fringe d).map fun f => f.links.length + 2).sum ≤ J) :
    ∀ f ∈ tag1Interval M hostIn fringe d b, LeafNamesIn P f := by
  have hO := length_leafOld_le_sum (fringe d)
  have hσ : ∀ e, P (passName b 0 5 ((fringe d).flatMap leafOld) e) := fun e => by
    unfold passName
    have := List.idxOf_le_length (l := (fringe d).flatMap leafOld) (a := e)
    exact hs _ (by omega)
  intro f hf
  unfold tag1Interval at hf
  rcases List.mem_append.mp hf with h | h
  · exact hfe f h
  · refine shiftPath_leafNamesIn hhd hnd (fun g hg => ?_) f h
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact renameLeaf_leafNamesIn (hfd g' hg') hσ

/-- The leaves of the interval of the sweep have their names below every bound of the names of the leaves of `d` and
`e = face d`, of the host ribbons of `d` and of the slots of the pass of the corner of `d`. -/
theorem tag1Interval_leafNames (M : LiveMap) (hostIn : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (d b : ℕ) {X J : ℕ}
    (hhd : hostIn d ≤ X) (hnd : hostName (M.name d) ≤ X) (hfd : ∀ f ∈ fringe d, LeafNamesLe X f)
    (hfe : ∀ f ∈ fringe (M.face d), LeafNamesLe X f) (hs : ∀ j ≤ J, sweepName b 0 j ≤ X)
    (hJ : 5 + 2 * ((fringe d).map fun f => f.links.length + 2).sum ≤ J) :
    ∀ f ∈ tag1Interval M hostIn fringe d b, LeafNamesLe X f :=
  tag1Interval_leafNamesIn (P := (· ≤ X)) M hostIn fringe d b hhd hnd hfd hfe hs hJ

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-! ## The steps of the writer -/

/-- Inserting a host copy keeps all names in `P`, when its new names are in `P`. -/
theorem names_insertHostCopy_in {m : Macro} {label r bin bout u : ℕ} {P : ℕ → Prop} (hm : NamesIn P m) (hu : P u) :
    NamesIn P (T.insertHostCopy m label r bin bout u) := by
  unfold insertHostCopy
  exact names_replaceRegion_in hm fun p hp => by
    rw [List.mem_singleton] at hp
    rw [hp]
    exact hu

/-- Inserting a strip keeps all names in `P`, when its new names are in `P`. -/
theorem names_insertStrip_in {m : Macro} {s : Bool} {ra ra' y y' e₀ : ℕ} {P : ℕ → Prop} {others : List ℕ}
    (hm : NamesIn P m)
    (h₁ : P ra') (h₂ : P y) (h₃ : P y') : NamesIn P (T.insertStrip m s ra ra' y y' e₀ others) := by
  unfold insertStrip
  exact names_replaceRegion_in hm fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃

/-- The optional pass keeps all names in `P`, when its new names are in `P`. -/
theorem names_passOpt_in {m : Macro} {s : Bool} {σ : ℕ → ℕ} {fs : List FringeLeaf} {ℓ a b h₀ g B B' e₀ : ℕ}
    {P : ℕ → Prop}
    (hm : NamesIn P m) (hσ : ∀ e ∈ fs.flatMap leafOld, P (σ e)) (hg : P g) (hB : P B) (hB' : P B')
    (hh : P h₀) (hfs : ∀ f ∈ fs, LeafNamesIn P f) : NamesIn P (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀) := by
  unfold passOpt
  split_ifs
  · exact hm
  · unfold passStep
    refine names_replaceRegion_in (m := m.withCross (pathCrossings fs)) hm fun p hp => ?_
    have hp' := List.mem_map_of_mem (f := Prod.fst) hp
    rw [bundlePassFresh_names] at hp'
    rcases List.mem_append.mp hp' with h | h
    · obtain ⟨e, he, e'⟩ := List.mem_map.mp h
      rw [← e']
      exact hσ e he
    · simp only [List.mem_cons] at h
      rcases h with h | h | h | h | h
      · rw [h]; exact hg
      · rw [h]; exact hB
      · rw [h]; exact hB'
      · rw [h]; exact hh
      · exact pathInternal_in hfs _ h

/-- The optional pass keeps all names at most `X`, when its new names are. -/
theorem names_passOpt_le {m : Macro} {s : Bool} {σ : ℕ → ℕ} {fs : List FringeLeaf} {ℓ a b h₀ g B B' e₀ X : ℕ}
    (hm : NamesLe X m) (hσ : ∀ e ∈ fs.flatMap leafOld, σ e ≤ X) (hg : g ≤ X) (hB : B ≤ X) (hB' : B' ≤ X)
    (hh : h₀ ≤ X) (hfs : ∀ f ∈ fs, LeafNamesLe X f) : NamesLe X (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀) :=
  names_passOpt_in (T := T) (P := (· ≤ X)) hm hσ hg hB hB' hh hfs

/-- The optional clearing keeps all names in `P`, when its new names are in `P`. -/
theorem names_clearOpt_in {m : Macro} {s : Bool} {root : ℕ} {links : List StripLink} {ts : List (ℕ × ℕ × ℕ)}
    {B B' e₀ : ℕ} {P : ℕ → Prop} (hm : NamesIn P m) (hB : P B) (hB' : P B') (hts : ∀ t ∈ ts, P t.2.1 ∧ P t.2.2) :
    NamesIn P (T.clearOpt m s root links ts B B' e₀) := by
  unfold clearOpt
  split_ifs
  · exact hm
  · refine T.names_permCopy_in ?_
    unfold clearStep
    refine names_replaceRegion_in (T.names_bundleChainStep_in (T.names_permCopy_in hm) hB hB') fun p hp => ?_
    have hp' := List.mem_map_of_mem (f := Prod.fst) hp
    rw [moveStripFresh_names] at hp'
    rcases List.mem_append.mp hp' with h | h
    · obtain ⟨t, ht, e⟩ := List.mem_map.mp h
      rw [← e]
      obtain ⟨-, h₂, -⟩ := revChain_names ht
      obtain ⟨t', ht', e'⟩ := List.mem_map.mp h₂
      rw [← e']
      exact (hts t' ht').1
    · obtain ⟨t, ht, e⟩ := List.mem_map.mp (chainMiddles_mem _ _ h)
      rw [← e]
      obtain ⟨-, -, h₃⟩ := revChain_names ht
      obtain ⟨t', ht', e'⟩ := List.mem_map.mp h₃
      rw [← e']
      exact (hts t' ht').2

/-- The optional clearing keeps all names at most `X`, when its new names are. -/
theorem names_clearOpt_le {m : Macro} {s : Bool} {root : ℕ} {links : List StripLink} {ts : List (ℕ × ℕ × ℕ)}
    {B B' e₀ X : ℕ} (hm : NamesLe X m) (hB : B ≤ X) (hB' : B' ≤ X) (hts : ∀ t ∈ ts, t.2.1 ≤ X ∧ t.2.2 ≤ X) :
    NamesLe X (T.clearOpt m s root links ts B B' e₀) :=
  names_clearOpt_in (T := T) (P := (· ≤ X)) hm hB hB' hts

/-- Side step `A` keeps all names in `P`, when its new names are in `P`. -/
theorem names_sideA_in {m : Macro} {t : Bool} {ra : ℕ} {others : List ℕ} {La : List StripLink} {base K e₀ : ℕ}
    {P : ℕ → Prop}
    (hm : NamesIn P m) (hs : ∀ j ≤ 2 * others.length + 2, P (sweepName base K j) ∧ P (sweepName base (K+1) j)) :
    NamesIn P (T.sideA m t ra others La base K e₀) := by
  unfold sideA
  have hts := clearChainRev_in (base := base) (K := K+1) (os := others) (fun j hj => (hs j hj).2) (by omega)
  exact T.names_clearOpt_in (T.names_insertStrip_in hm (hs 0 (by omega)).1 (hs 1 (by omega)).1 (hs 2 (by omega)).1)
    (hs 0 (by omega)).2 (chainOut_in (hs 0 (by omega)).2 hts) hts

/-- Side step `BX` keeps all names in `P`, when its new names are in `P`. -/
theorem names_sideBX_in {m : Macro} {t : Bool} {ℓ f : ℕ} {rest : List ℕ} {L : List StripLink} {base K e₀ : ℕ}
    {P : ℕ → Prop}
    (hm : NamesIn P m) (hs : ∀ j ≤ 2 * rest.length + 2, P (sweepName base K j)) :
    NamesIn P (T.sideBX m t ℓ f rest L base K e₀) := by
  unfold sideBX
  have hts := clearChainRev_in (base := base) (K := K) (os := ℓ :: rest) hs (by simp only [List.length_cons]; omega)
  exact T.names_permCopy_in (T.names_clearOpt_in (T.names_permCopy_in hm) (hs 0 (by omega))
    (chainOut_in (hs 0 (by omega)) hts) hts)

/-- Side step `BY` keeps all names in `P`, when its new names are in `P`. -/
theorem names_sideBY_in {m : Macro} {t : Bool} {ℓ f : ℕ} {rest : List ℕ} {L : List StripLink} {base K e₀ : ℕ}
    {P : ℕ → Prop}
    (hm : NamesIn P m) (hs : ∀ j ≤ 2 * rest.length + 2, P (sweepName base K j)) :
    NamesIn P (T.sideBY m t ℓ f rest L base K e₀) := by
  unfold sideBY
  have hts := clearChainRev_in (base := base) (K := K) (os := rest ++ [ℓ]) hs
    (by simp only [List.length_append, List.length_singleton]; omega)
  exact T.names_permCopy_in (T.names_clearOpt_in (T.names_permCopy_in hm) (hs 0 (by omega))
    (chainOut_in (hs 0 (by omega)) hts) hts)

/-- The fresh ribbons of a slide with names in `P` are in `P`. -/
theorem slideFresh_in {m : Macro} {f : FringeLeaf} {nA rB ℓA ym y₂ b₀ hmid g : ℕ} {P : ℕ → Prop} (hn : P nA) (hr : P rB)
    (hℓ : P ℓA) (hym : P ym) (hb₀ : P b₀) (hg : P g) (hleg : P f.leg) (hl : ∀ l ∈ f.links, P l.2.2.1) :
    ∀ p ∈ slideFresh m f nA rB ℓA ym y₂ b₀ hmid g, P p.1 := by
  intro p hp
  have hp' := List.mem_map_of_mem (f := Prod.fst) hp
  rw [slideFresh_names] at hp'
  simp only [List.mem_cons] at hp'
  rcases hp' with h | h | h | h | h | h
  · rw [h]; exact hn
  · rw [h]; exact hr
  · rw [h]; exact hℓ
  · rw [h]; exact hym
  · rw [h]; exact hb₀
  · refine linkLegs_in f.leg _ hleg (fun l hl' => ?_) _ h
    rcases List.mem_append.mp hl' with hl' | hl'
    · exact hl l hl'
    · rw [List.mem_singleton] at hl'
      rw [hl']
      exact hg

/-- The fresh ribbons of a slide with names at most `X` are at most `X`. -/
theorem slideFresh_le {m : Macro} {f : FringeLeaf} {nA rB ℓA ym y₂ b₀ hmid g X : ℕ} (hn : nA ≤ X) (hr : rB ≤ X)
    (hℓ : ℓA ≤ X) (hym : ym ≤ X) (hb₀ : b₀ ≤ X) (hg : g ≤ X) (hleg : f.leg ≤ X) (hl : ∀ l ∈ f.links, l.2.2.1 ≤ X) :
    ∀ p ∈ slideFresh m f nA rB ℓA ym y₂ b₀ hmid g, p.1 ≤ X :=
  slideFresh_in (P := (· ≤ X)) hn hr hℓ hym hb₀ hg hleg hl

/-- Sliding after a plane keeps all names in `P`, when its new names are in `P`. -/
theorem names_slideAfterPlane_in {m : Macro} {s : Bool} {f : FringeLeaf}
    {ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ} {others : List ℕ} {P : ℕ → Prop} (hm : NamesIn P m) (hn : P nA)
    (hr : P rB) (hℓ : P ℓA) (hym : P ym) (hb₀ : P b₀) (hg : P g) (hbin : P bin) (hleg : P f.leg)
    (hl : ∀ l ∈ f.links, P l.2.2.1) :
    NamesIn P (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) := by
  unfold slideAfterPlane
  exact names_rename_in (names_replaceRegion_in hm (slideFresh_in hn hr hℓ hym hb₀ hg hleg hl))
    fun e he => swap_in hb₀ hbin he

/-- Sliding before a plane keeps all names in `P`, when its new names are in `P`. -/
theorem names_slideBeforePlane_in {m : Macro} {s : Bool} {f : FringeLeaf}
    {ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ} {others : List ℕ} {P : ℕ → Prop} (hm : NamesIn P m) (hn : P nA)
    (hr : P rB) (hℓ : P ℓA) (hym : P ym) (hb₀ : P b₀) (hg : P g) (hbout : P bout) (hleg : P f.leg)
    (hl : ∀ l ∈ f.links, P l.2.2.1) :
    NamesIn P (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) := by
  unfold slideBeforePlane
  exact names_rename_in (names_replaceRegion_in hm (slideFresh_in hn hr hℓ hym hb₀ hg hleg hl))
    fun e he => swap_in hb₀ hbout he

/-- Sliding after a junction keeps all names in `P`, when its new names are in `P`. -/
theorem names_slideAfterJ_in {m : Macro} {s : Bool} {f : FringeLeaf} {U : SlideSide} {uIn base k e₀ : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m) (hU : P U.n ∧ P U.r ∧ P U.ℓ ∧ P U.bin) (hf : LeafNamesIn P f)
    (hs : ∀ j ≤ 3, P (sweepName base k j)) : NamesIn P (T.slideAfterJ m s f U uIn base k e₀) := by
  unfold slideAfterJ
  exact names_junctionAfter_in (T.names_slideAfterPlane_in hm hU.1 hU.2.1 hU.2.2.1 (hs 0 (by omega))
    (hs 1 (by omega)) (hs 2 (by omega)) hU.2.2.2 hf.2.1 fun l hl => (hf.2.2.2.2 l hl).2.2) (hs 3 (by omega))

/-- Sliding before a junction keeps all names in `P`, when its new names are in `P`. -/
theorem names_slideBeforeJ_in {m : Macro} {s : Bool} {f' : FringeLeaf} {V : SlideSide} {uIn vIn base k e₀ : ℕ}
    {P : ℕ → Prop}
    (hm : NamesIn P m) (hV : P V.n ∧ P V.r ∧ P V.ℓ ∧ P V.bout) (hleg : P f'.leg)
    (hl : ∀ l ∈ f'.links, P l.2.2.1) (hs : ∀ j ≤ 2, P (sweepName base (k+1) j)) (h₀ : P (sweepName base k 0)) :
    NamesIn P (T.slideBeforeJ m s f' V uIn vIn base k e₀) := by
  unfold slideBeforeJ
  exact names_junctionAfter_in (T.names_slideBeforePlane_in hm hV.1 hV.2.1 hV.2.2.1 (hs 0 (by omega))
    (hs 1 (by omega)) (hs 2 (by omega)) hV.2.2.2 hleg hl) h₀

/-- **The sweep keeps a property of the names** that the names of the leaves of the interval, of the two endpoints and
the slots of the sweep have. -/
theorem names_sweep_in (s : Bool) (base e₀ K J : ℕ) (P : ℕ → Prop) (hs : ∀ k' ≤ K, ∀ j ≤ J, P (sweepName base k' j)) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn vIn : ℕ),
      k + 2 * fs.length ≤ K → 6 + 4 * (fs.map fun f => f.links.length + 2).sum ≤ J → NamesIn P m →
      (∀ f ∈ fs, LeafNamesIn P f) → (P U.n ∧ P U.r ∧ P U.ℓ ∧ P U.bin) →
      (P V.n ∧ P V.r ∧ P V.ℓ ∧ P V.bout) → NamesIn P (T.sweep s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn _ _ hm _ _ _; exact hm
  | succ n ih =>
      intro k fs m U V uIn vIn hK hJ hm hfs hU hV
      rcases fs with _ | ⟨f, rest⟩
      · exact hm
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hK hJ
      have hf := hfs f List.mem_cons_self
      have hrest : ∀ g ∈ rest, LeafNamesIn P g := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
      by_cases hsh : f.shore = s
      · simp only [sweep, hsh, ↓reduceIte]
        exact ih (k+1) rest _ { U with y₁ := sweepName base k 0 } V uIn vIn (by omega) (by omega)
          (T.names_slideAfterJ_in hm hU hf fun j hj => hs k (by omega) j (by omega)) hrest hU hV
      · simp only [sweep, hsh, ↓reduceIte]
        have hσ : ∀ e, P (sweepPassName base k rest e) := sweepPassName_in hs (by omega) (by omega)
        have hp : NamesIn P (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
            f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) :=
          T.names_passOpt_in hm (fun e _ => hσ e) (hs k (by omega) 3 (by omega)) (hs k (by omega) 4 (by omega))
            (hs k (by omega) 5 (by omega)) hf.2.2.2.1 hrest
        have hl : ∀ l ∈ (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).links,
            P l.2.2.1 := by
          intro l hl
          simp only [passedLeaf, passLinks] at hl
          split_ifs at hl
          · exact (hf.2.2.2.2 l hl).2.2
          · rcases List.mem_append.mp hl with hl | hl
            · exact (hf.2.2.2.2 l hl).2.2
            · rw [List.mem_singleton] at hl
              rw [hl]
              exact hs k (by omega) 3 (by omega)
        refine ih (k+2) _ _ U { V with y₂ := sweepName base (k+1) 0 } uIn _ ?_ ?_
          (T.names_slideBeforeJ_in hp hV hf.2.1 hl (fun j hj => hs (k+1) (by omega) j (by omega))
            (hs k (by omega) 0 (by omega))) ?_ hU hV
        · rw [shiftPath_length, List.length_map]
          omega
        · rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2)]
          omega
        · refine shiftPath_leafNamesIn hf.2.2.1 hf.2.2.2.1 fun g hg => ?_
          obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
          exact renameLeaf_leafNamesIn (hrest g' hg') hσ

/-- Deleting a face keeps all names in `P`. -/
theorem names_deleteFace_in {m : Macro} {s : Bool} {ℓA ℓQ h₁ h₂ : ℕ} {P : ℕ → Prop} {ox oy : List ℕ}
    (hm : NamesIn P m) :
    NamesIn P (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy) := by
  unfold deleteFace
  exact names_replaceRegion_in hm fun p hp => absurd hp List.not_mem_nil

/-- Closing a face keeps all names in `P`, when its new names are in `P`. -/
theorem names_closeFace_in {m : Macro} {s : Bool} {U V : SlideSide} {uIn w base k e₀ : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m)
    (hs : ∀ j ≤ 2 * (U.others.length + V.others.length) + 4, P (sweepName base k j) ∧ P (sweepName base (k+1) j)) :
    NamesIn P (T.closeFace m s U V uIn w base k e₀) := by
  unfold closeFace
  have tV := clearChain_in (base := base) (K := k) (os := V.others ++ [V.r]) (fun j hj => (hs j hj).1)
    (by simp only [List.length_append, List.length_singleton]; omega)
  have tU := clearChain_in (base := base) (K := k+1) (os := U.r :: U.others) (fun j hj => (hs j hj).2)
    (by simp only [List.length_cons]; omega)
  exact T.names_deleteFace_in (T.names_clearOpt_in (T.names_clearOpt_in hm (hs 0 (by omega)).1
    (chainOut_in (hs 0 (by omega)).1 tV) tV) (hs 0 (by omega)).2 (chainOut_in (hs 0 (by omega)).2 tU) tU)

/-- **The preparation of the black bigon move keeps a property of the names** that the host ribbon written by `d`, the
leaves of `d` and the slots of the steps up to six have. -/
theorem names_tag1Prepare_in (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {J : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m)
    (hd : P (hostName (M.name d))) (hfd : ∀ f ∈ fringe d, LeafNamesIn P f)
    (hs : ∀ k ≤ 6, ∀ j ≤ J, P (sweepName b k j))
    (hJ : 2 * ((fringe d).map fun f => f.links.length + 2).sum + 2 * (tag1OthersX M legs root d).length +
      2 * (tag1OthersY M legs root d).length + 6 ≤ J) :
    NamesIn P (T.tag1Prepare M hostIn legs root stem fringe d b m) := by
  dsimp only [tag1Prepare]
  have hO := length_leafOld_le_sum (fringe d)
  refine T.names_sideBY_in (T.names_sideA_in (T.names_sideBX_in (T.names_sideA_in (T.names_passOpt_in
    (T.names_permCopy_in (T.names_permCopy_in (T.names_insertHostCopy_in (T.names_insertHostCopy_in
      (names_extendWords_in hm) (hs 0 (by omega) 3 (by omega))) (hs 0 (by omega) 4 (by omega)))))
    (fun e _ => ?_) (hs 0 (by omega) 0 (by omega)) (hs 0 (by omega) 1 (by omega)) (hs 0 (by omega) 2 (by omega)) hd
    hfd) ?_) ?_) ?_) ?_
  · unfold passName
    have := List.idxOf_le_length (l := (fringe d).flatMap leafOld) (a := e)
    exact hs 0 (by omega) _ (by omega)
  · intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    exact ⟨hs 1 (by omega) j (by omega), hs 2 (by omega) j (by omega)⟩
  · intro j hj
    simp only [List.length_reverse, List.length_map, length_clearChain] at hj
    exact hs 3 (by omega) j (by omega)
  · intro j hj
    simp only [List.length_cons] at hj
    exact ⟨hs 4 (by omega) j (by omega), hs 5 (by omega) j (by omega)⟩
  · intro j hj
    simp only [List.length_reverse, List.length_map, length_clearChain] at hj
    exact hs 6 (by omega) j (by omega)

/-- **The names of the drawing after the black bigon move** have every property that the names of the drawing, of the
data the move reads and of its slots have: every ribbon after the move is a ribbon of the drawing, a name of the
written data or a slot. -/
theorem names_tag1Write_in (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {K J : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m) (hhd : P (hostIn d)) (hnd : P (hostName (M.name d)))
    (hnbx : P (hostName (M.name (M.rotBefore (M.pair (M.face d))))))
    (hfd : ∀ f ∈ fringe d, LeafNamesIn P f) (hfe : ∀ f ∈ fringe (M.face d), LeafNamesIn P f)
    (hst : ∀ o ∈ [d, M.face d, M.rotBefore (M.pair (M.face d)), M.rot (M.rot (M.face d))],
      P (root o) ∧ ∀ l ∈ stem o, P l.2.2.1)
    (hs : ∀ k ≤ K, ∀ j ≤ J, P (sweepName b k j))
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K)
    (hJ : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag1PrepCount M legs root stem fringe d ≤ J) :
    NamesIn P (T.tag1Write M hostIn legs root stem fringe d b m) := by
  dsimp only [tag1Write]
  have hY : ((fringe d).map fun f => f.links.length + 2).sum + (tag1OthersX M legs root d).length +
      (tag1OthersY M legs root d).length + 20 ≤ tag1PrepCount M legs root stem fringe d := by
    unfold tag1PrepCount
    omega
  obtain ⟨-, eU, -, eV⟩ := sweepEnd_sides (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hO := length_leafOld_le_sum (fringe d)
  have hP := T.names_tag1Prepare_in M hostIn legs root stem fringe d b m hm hnd hfd
    (fun k hk j hj => hs k (by omega) j hj) (J := J) (by omega)
  have hint := tag1Interval_leafNamesIn M hostIn fringe d b hhd hnd hfd hfe (fun j hj => hs 0 (by omega) j hj)
    (J := J) (by omega)
  have hd := hst d (by simp)
  have he := hst (M.face d) (by simp)
  have hbx := hst (M.rotBefore (M.pair (M.face d))) (by simp)
  have hay := hst (M.rot (M.rot (M.face d))) (by simp)
  have hU : P ((tag1SideY M legs root stem d b).n) ∧ P ((tag1SideY M legs root stem d b).r) ∧
      P ((tag1SideY M legs root stem d b).ℓ) ∧ P ((tag1SideY M legs root stem d b).bin) :=
    ⟨hs 6 (by omega) 1 (by omega), linkEnd_in _ _ hay.1 hay.2, linkEnd_in _ _ he.1 he.2, hs 0 (by omega) 4 (by omega)⟩
  have hV : P ((tag1SideX M legs root stem fringe d b).n) ∧ P ((tag1SideX M legs root stem fringe d b).r) ∧
      P ((tag1SideX M legs root stem fringe d b).ℓ) ∧ P ((tag1SideX M legs root stem fringe d b).bout) := by
    refine ⟨?_, linkEnd_in _ _ hbx.1 hbx.2, ?_, hnbx⟩
    · simp only [tag1SideX]
      exact hs 3 (by omega) _ (by simp only [List.length_reverse, List.length_map, length_clearChain]; omega)
    · simp only [tag1SideX]
      refine linkEnd_in _ _ hd.1 fun l hl => ?_
      unfold passLinks at hl
      split_ifs at hl
      · exact hd.2 l hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact hd.2 l hl
        · rw [List.mem_singleton] at hl
          rw [hl]
          exact hs 0 (by omega) 0 (by omega)
  have hSw := T.names_sweep_in (M.shore (M.face d)) b m.1.length K J P hs (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (T.tag1Prepare M hostIn legs root stem fringe d b m)
    (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) (by omega) (by omega) hP hint hU hV
  refine names_mergeRegion_in (names_mergeRegion_in (T.names_closeFace_in hSw fun j hj => ?_))
  rw [eU, eV, tag1SideX_others_length, tag1SideY_others_length] at hj
  exact ⟨hs _ (by omega) j (by omega), hs _ (by omega) j (by omega)⟩

/-- **The names of the drawing after the black bigon move** are below every bound of the names of the drawing, of the
data the move reads and of its slots. -/
theorem names_tag1Write_le (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {X K J : ℕ}
    (hm : NamesLe X m) (hhd : hostIn d ≤ X) (hnd : hostName (M.name d) ≤ X)
    (hnbx : hostName (M.name (M.rotBefore (M.pair (M.face d)))) ≤ X)
    (hfd : ∀ f ∈ fringe d, LeafNamesLe X f) (hfe : ∀ f ∈ fringe (M.face d), LeafNamesLe X f)
    (hst : ∀ o ∈ [d, M.face d, M.rotBefore (M.pair (M.face d)), M.rot (M.rot (M.face d))],
      root o ≤ X ∧ ∀ l ∈ stem o, l.2.2.1 ≤ X)
    (hs : ∀ k ≤ K, ∀ j ≤ J, sweepName b k j ≤ X)
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K)
    (hJ : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag1PrepCount M legs root stem fringe d ≤ J) :
    NamesLe X (T.tag1Write M hostIn legs root stem fringe d b m) :=
  names_tag1Write_in (T := T) (P := (· ≤ X)) M hostIn legs root stem fringe d b m hm hhd hnd hnbx hfd hfe hst hs hK hJ

end ReplayTable

end SymPlGH.Record.Direct
