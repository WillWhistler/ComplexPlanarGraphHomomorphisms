module

public import SymPlGH.Even.Direct.Tag3.Tag3Events

/-!
# The names of the move of tag 3

Lemma 14.23 (the count). The steps of the clearing and of the gather name their new
ribbons in the slots `(k, j)` above the base of the state, `k` the step and `j` at most a fixed multiple of the stems,
the fringe leaves and the black darts; every other name they write is a name of the written data or of the drawing. So
a property of the names of the data and of the drawing that the slots of the move have is kept by every step
(`DataNamesIn`, `clearPassD_namesIn`, `clearRootD_namesIn`, …), and so is a bound that is at least the base and the
slots of the move (`NamesBelow`, `NamesBelow.toIn`, `DataNamesIn.toBelow`). The writers of a region, a renaming, new
words, a permuted COPY node and a bundled chain keep every property of the names that the names they write have
(`names_replaceRegion_in`, `names_rename_in`, `names_extendWords_in`, `names_permCopy_in`, `names_bundleChainStep_in`);
a bound is one such property.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- A slot of the move is below `B` when the step is at most `15` and the index at most `J`. -/
theorem sweepName_le_bound {b k j J : ℕ} (hk : k ≤ 15) (hj : j ≤ J) : sweepName b k j ≤ b + 3 * (J + 16) ^ 2 := by
  refine (sweepName_le b k j).trans ?_
  have : (k + j + 1) ^ 2 ≤ (J + 16) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- The names of the written data of a clearing and of its drawing below `B`. -/
structure NamesBelow (M : LiveMap) (B : ℕ) (D : ClearData) : Prop where
  ribbons : ∀ e ∈ D.m.2.1.map Prod.fst, e ≤ B
  hostIn : ∀ i ∈ M.blackDarts, D.hostIn i ≤ B
  root : ∀ i ∈ M.blackDarts, D.root i ≤ B
  legs : ∀ i ∈ M.blackDarts, ∀ x ∈ D.legs (M.vertex i), x ≤ B
  stem : ∀ i ∈ M.blackDarts, ∀ l ∈ D.stem i, l.1 ≤ B ∧ l.2.1 ≤ B ∧ l.2.2.1 ≤ B
  fringe : ∀ i ∈ M.blackDarts, ∀ f ∈ D.fringe i, f.input ≤ B ∧ f.leg ≤ B ∧ f.hostIn ≤ B ∧ f.hostOut ≤ B ∧
    ∀ l ∈ f.links, l.1 ≤ B ∧ l.2.1 ≤ B ∧ l.2.2.1 ≤ B
  names : ∀ i ∈ M.blackDarts, legName (M.name i) ≤ B ∧ hostName (M.name i) ≤ B

/-- The names of the written data of a clearing and of its drawing have the property `P`. -/
structure DataNamesIn (M : LiveMap) (P : ℕ → Prop) (D : ClearData) : Prop where
  ribbons : ∀ e ∈ D.m.2.1.map Prod.fst, P e
  hostIn : ∀ i ∈ M.blackDarts, P (D.hostIn i)
  root : ∀ i ∈ M.blackDarts, P (D.root i)
  legs : ∀ i ∈ M.blackDarts, ∀ x ∈ D.legs (M.vertex i), P x
  stem : ∀ i ∈ M.blackDarts, ∀ l ∈ D.stem i, P l.1 ∧ P l.2.1 ∧ P l.2.2.1
  fringe : ∀ i ∈ M.blackDarts, ∀ f ∈ D.fringe i, P f.input ∧ P f.leg ∧ P f.hostIn ∧ P f.hostOut ∧
    ∀ l ∈ f.links, P l.1 ∧ P l.2.1 ∧ P l.2.2.1
  names : ∀ i ∈ M.blackDarts, P (legName (M.name i)) ∧ P (hostName (M.name i))

/-- Names below `B` are names with the property of being at most `B`. -/
theorem NamesBelow.toIn {M : LiveMap} {B : ℕ} {D : ClearData} (h : NamesBelow M B D) : DataNamesIn M (· ≤ B) D :=
  ⟨h.ribbons, h.hostIn, h.root, h.legs, h.stem, h.fringe, h.names⟩

/-- Names of the data at most `B` give the names bound. -/
theorem DataNamesIn.toBelow {M : LiveMap} {B : ℕ} {D : ClearData} (h : DataNamesIn M (· ≤ B) D) : NamesBelow M B D :=
  ⟨h.ribbons, h.hostIn, h.root, h.legs, h.stem, h.fringe, h.names⟩

/-- A transposition of names in `P` keeps a name in `P`. -/
theorem swap_in {P : ℕ → Prop} {g ℓ x : ℕ} (hg : P g) (hℓ : P ℓ) (hx : P x) : P (Equiv.swap g ℓ x) := by
  rw [Equiv.swap_apply_def]
  split_ifs
  · exact hℓ
  · exact hg
  · exact hx

/-- A transposition of names at most `B` keeps a name at most `B`. -/
theorem swap_le {g ℓ x B : ℕ} (hg : g ≤ B) (hℓ : ℓ ≤ B) (hx : x ≤ B) : Equiv.swap g ℓ x ≤ B :=
  swap_in (P := (· ≤ B)) hg hℓ hx

/-- Replacing a region with fresh names in `P` keeps all names in `P`. -/
theorem names_replaceRegion_in {P : ℕ → Prop} {m : Macro} {R R' : List MacroVertex} {I : List ℕ}
    {fresh : List (ℕ × ℕ)} (hm : ∀ e ∈ m.2.1.map Prod.fst, P e) (hf : ∀ p ∈ fresh, P p.1) :
    ∀ e ∈ (m.replaceRegion R R' I fresh).2.1.map Prod.fst, P e := by
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  rcases List.mem_append.mp hr with hr | hr
  · exact hm _ (List.mem_map_of_mem (List.mem_filter.mp hr).1)
  · exact hf r hr

/-- Replacing a region with fresh names at most `B` keeps all names at most `B`. -/
theorem names_replaceRegion_le {m : Macro} {R R' : List MacroVertex} {I : List ℕ} {fresh : List (ℕ × ℕ)} {B : ℕ}
    (hm : ∀ e ∈ m.2.1.map Prod.fst, e ≤ B) (hf : ∀ p ∈ fresh, p.1 ≤ B) :
    ∀ e ∈ (m.replaceRegion R R' I fresh).2.1.map Prod.fst, e ≤ B :=
  names_replaceRegion_in (P := (· ≤ B)) hm hf

/-- Renaming within `P` keeps all names in `P`. -/
theorem names_rename_in {P : ℕ → Prop} {m : Macro} {σ : ℕ → ℕ} (hm : ∀ e ∈ m.2.1.map Prod.fst, P e)
    (hσ : ∀ e, P e → P (σ e)) : ∀ e ∈ (m.rename σ).2.1.map Prod.fst, P e := by
  intro e he
  simp only [Macro.rename, List.map_map, List.mem_map, Function.comp_apply] at he
  obtain ⟨r, hr, rfl⟩ := he
  exact hσ _ (hm _ (List.mem_map_of_mem hr))

/-- Renaming below `B` keeps all names at most `B`. -/
theorem names_rename_le {m : Macro} {σ : ℕ → ℕ} {B : ℕ} (hm : ∀ e ∈ m.2.1.map Prod.fst, e ≤ B)
    (hσ : ∀ e ≤ B, σ e ≤ B) : ∀ e ∈ (m.rename σ).2.1.map Prod.fst, e ≤ B :=
  names_rename_in (P := (· ≤ B)) hm hσ

/-- Extending the words keeps all names in `P`. -/
theorem names_extendWords_in {P : ℕ → Prop} {m : Macro} {more : WordProgram}
    (hm : ∀ e ∈ m.2.1.map Prod.fst, P e) : ∀ e ∈ (m.extendWords more).2.1.map Prod.fst, P e := hm

/-- Extending the words keeps all names at most `B`. -/
theorem names_extendWords_le {m : Macro} {more : WordProgram} {B : ℕ} (hm : ∀ e ∈ m.2.1.map Prod.fst, e ≤ B) :
    ∀ e ∈ (m.extendWords more).2.1.map Prod.fst, e ≤ B :=
  names_extendWords_in (P := (· ≤ B)) hm

/-- Every leaf of a shifted path is an original leaf with new host ribbons. -/
theorem shiftPath_names : ∀ (a h : ℕ) (fs : List FringeLeaf), ∀ f' ∈ shiftPath a h fs, ∃ f ∈ fs,
    f'.input = f.input ∧ f'.leg = f.leg ∧ f'.links = f.links ∧ (f'.hostIn = a ∨ ∃ g ∈ fs, f'.hostIn = g.hostIn) ∧
      (f'.hostOut = h ∨ f'.hostOut = f.hostOut)
  | _, _, [], _, hf => absurd hf List.not_mem_nil
  | a, h, [f], f', hf => by
      simp only [shiftPath, List.mem_singleton] at hf
      subst hf
      exact ⟨f, List.mem_singleton_self f, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
  | a, h, f :: g :: rest, f', hf => by
      simp only [shiftPath, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact ⟨f, List.mem_cons_self, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl⟩
      · obtain ⟨f₀, hf₀, e₁, e₂, e₃, e₄, e₅⟩ := shiftPath_names g.hostIn h (g :: rest) f' hf
        refine ⟨f₀, List.mem_cons_of_mem _ hf₀, e₁, e₂, e₃, ?_, e₅⟩
        rcases e₄ with e₄ | ⟨g', hg', e₄⟩
        · exact Or.inr ⟨g, List.mem_cons_of_mem _ List.mem_cons_self, e₄⟩
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', e₄⟩

/-- The old ribbons of a path are at most twice its leaf weight. -/
theorem length_leafOld_le_sum (fs : List FringeLeaf) :
    (fs.flatMap leafOld).length ≤ 2 * (fs.map fun f => f.links.length + 2).sum := by
  rw [length_flatMap_leafOld]
  exact sum_double_le fs

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Permuting a copy keeps all names in `P`. -/
theorem names_permCopy_in {P : ℕ → Prop} {m : Macro} {l l' : List ℕ} (hm : ∀ e ∈ m.2.1.map Prod.fst, P e) :
    ∀ e ∈ (T.permCopy m l l').2.1.map Prod.fst, P e :=
  names_replaceRegion_in hm (fun _ hp => absurd hp List.not_mem_nil)

/-- Permuting a copy keeps all names at most `B`. -/
theorem names_permCopy_le {m : Macro} {l l' : List ℕ} {B : ℕ} (hm : ∀ e ∈ m.2.1.map Prod.fst, e ≤ B) :
    ∀ e ∈ (T.permCopy m l l').2.1.map Prod.fst, e ≤ B :=
  T.names_permCopy_in (P := (· ≤ B)) hm

/-- Rotating keeps the data names in `P`. -/
theorem rotateD_namesIn {M : LiveMap} {P : ℕ → Prop} {D : ClearData} (h : DataNamesIn M P D) (v : ℕ) (l' : List ℕ)
    (hl : ∀ x ∈ l', P x) : DataNamesIn M P (T.rotateD D v l') where
  ribbons := T.names_permCopy_in h.ribbons
  hostIn := h.hostIn
  root := h.root
  legs := fun i hi x hx => by
    simp only [rotateD] at hx
    by_cases e : M.vertex i = v
    · rw [e, Function.update_self] at hx
      exact hl x hx
    · rw [Function.update_of_ne e] at hx
      exact h.legs i hi x hx
  stem := h.stem
  fringe := h.fringe
  names := h.names

end ReplayTable

/-- Every leg of a chain is the previous leg or a next leg. -/
theorem linkLegs_names : ∀ (prev : ℕ) (links : List StripLink), ∀ x ∈ linkLegs prev links,
    x = prev ∨ ∃ l ∈ links, x = l.2.2.1
  | _, [], x, hx => by simp only [linkLegs, List.mem_singleton] at hx; exact Or.inl hx
  | prev, (y₁, y₂, nx, fr) :: rest, x, hx => by
      simp only [linkLegs, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · rcases linkLegs_names nx rest x hx with e | ⟨l, hl, e⟩
        · exact Or.inr ⟨(y₁, y₂, nx, fr), List.mem_cons_self, e⟩
        · exact Or.inr ⟨l, List.mem_cons_of_mem _ hl, e⟩

/-- Every internal ribbon of a path is a host output, a leg or a next leg of a leaf. -/
theorem pathInternal_names : ∀ (fs : List FringeLeaf), ∀ x ∈ pathInternal fs, ∃ f ∈ fs,
    x = f.hostOut ∨ x = f.leg ∨ ∃ l ∈ f.links, x = l.2.2.1
  | [], x, hx => absurd hx (by simp [pathInternal])
  | [f], x, hx => by
      simp only [pathInternal] at hx
      rcases linkLegs_names f.leg f.links x hx with rfl | h
      · exact ⟨f, List.mem_singleton_self f, Or.inr (Or.inl rfl)⟩
      · exact ⟨f, List.mem_singleton_self f, Or.inr (Or.inr h)⟩
  | f :: g :: rest, x, hx => by
      simp only [pathInternal, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact ⟨f, List.mem_cons_self, Or.inl rfl⟩
      · rcases linkLegs_names f.leg f.links x hx with rfl | h
        · exact ⟨f, List.mem_cons_self, Or.inr (Or.inl rfl)⟩
        · exact ⟨f, List.mem_cons_self, Or.inr (Or.inr h)⟩
      · obtain ⟨f', hf', e⟩ := pathInternal_names (g :: rest) x hx
        exact ⟨f', List.mem_cons_of_mem _ hf', e⟩

/-- Every old ribbon of a leaf is its input or a `y`-name of a link. -/
theorem leafOld_names (f : FringeLeaf) : ∀ x ∈ leafOld f, x = f.input ∨ ∃ l ∈ f.links, x = l.1 ∨ x = l.2.1 := by
  intro x hx
  simp only [leafOld, List.mem_cons, List.mem_flatMap, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | ⟨l, hl, rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨l, hl, Or.inl rfl⟩
  · exact Or.inr ⟨l, hl, Or.inr rfl⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The names after a corner pass** have every property of the names before and of the slots of the pass. -/
theorem clearPassD_namesIn (M : LiveMap) (col : M.Coloured) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts)
    (b kk e₀ : ℕ) {P : ℕ → Prop} (h : DataNamesIn M P D)
    (hfresh : ∀ j ≤ 3 + ((D.fringe i).flatMap leafOld).length, P (sweepName b kk j)) :
    DataNamesIn M P (T.clearPassD M D i b kk e₀) := by
  unfold clearPassD
  split_ifs with hf
  · exact h
  have ilt := ((M.mem_blackDarts i).mp hi).1
  have ib := ((M.mem_blackDarts i).mp hi).2
  have fiB : M.face i ∈ M.blackDarts :=
    (M.mem_blackDarts _).mpr ⟨col.face_lt i ilt, by rw [col.blackFace i ilt]; exact ib⟩
  have g0 := hfresh 0 (by omega)
  have g1 := hfresh 1 (by omega)
  have g2 := hfresh 2 (by omega)
  have hℓ := (h.names i hi).1
  have hh := (h.names i hi).2
  have hb' := h.hostIn (M.face i) fiB
  have hσ : ∀ e, P (passName b kk 3 ((D.fringe i).flatMap leafOld) e) := fun e =>
    hfresh _ (by have := List.idxOf_le_length (l := (D.fringe i).flatMap leafOld) (a := e); omega)
  have sw : ∀ x, P x → P (Equiv.swap (sweepName b kk 0) (legName (M.name i)) x) := fun x hx => swap_in g0 hℓ hx
  have fleaf : ∀ f ∈ D.fringe i, P f.input ∧ P f.leg ∧ P f.hostIn ∧ P f.hostOut ∧
      ∀ l ∈ f.links, P l.1 ∧ P l.2.1 ∧ P l.2.2.1 := h.fringe i hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.names⟩
  · -- the ribbons
    refine names_rename_in ?_ fun x hx => swap_in hh hb' (sw x hx)
    unfold passOpt
    simp only [hf, ↓reduceIte]
    refine names_replaceRegion_in (names_extendWords_in h.ribbons) fun p hp => ?_
    simp only [bundlePassFresh, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨e, -, rfl⟩ | (rfl | rfl | rfl) | ⟨e, he, rfl⟩
    · exact hσ e
    · exact g0
    · exact g1
    · exact g2
    · rcases he with rfl | he
      · exact hh
      · obtain ⟨f, hf', e'⟩ := pathInternal_names _ e he
        obtain ⟨-, hleg, -, hout, hl⟩ := fleaf f hf'
        rcases e' with rfl | rfl | ⟨l, hl', rfl⟩
        · exact hout
        · exact hleg
        · exact (hl l hl').2.2
  · intro k hk
    simp only [passedHostIn]
    split_ifs
    · exact hb'
    · exact hh
    · exact h.hostIn k hk
  · intro k hk
    exact sw _ (h.root k hk)
  · intro k hk x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact sw _ (h.legs k hk y hy)
  · intro k hk l hl
    simp only [passedStem] at hl
    split_ifs at hl with e
    · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
      simp only [renameLink]
      rcases List.mem_append.mp hl₀ with hl₀ | hl₀
      · obtain ⟨a₁, a₂, a₃⟩ := h.stem i hi l₀ hl₀
        exact ⟨sw _ a₁, sw _ a₂, sw _ a₃⟩
      · rw [List.mem_singleton] at hl₀
        subst hl₀
        exact ⟨sw _ g1, sw _ g2, sw _ g0⟩
    · exact h.stem k hk l hl
  · intro k hk f hf'
    simp only [passedFringe] at hf'
    split_ifs at hf' with e₁ e₂
    · exact absurd hf' List.not_mem_nil
    · rcases List.mem_append.mp hf' with hf' | hf'
      · exact h.fringe k hk f hf'
      · obtain ⟨f₀, hf₀, ei, el, els, eIn, eOut⟩ := shiftPath_names _ _ _ f hf'
        obtain ⟨f₁, hf₁, rfl⟩ := List.mem_map.mp hf₀
        obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := fleaf f₁ hf₁
        refine ⟨by rw [ei]; exact hσ _, by rw [el]; exact a₂, ?_, ?_, fun l hl => ?_⟩
        · rcases eIn with eIn | ⟨g, hg, eIn⟩
          · rw [eIn]; exact h.hostIn i hi
          · obtain ⟨f₂, hf₂, rfl⟩ := List.mem_map.mp hg
            rw [eIn]
            exact (fleaf f₂ hf₂).2.2.1
        · rcases eOut with eOut | eOut
          · rw [eOut]; exact hb'
          · rw [eOut]; exact a₄
        · rw [els] at hl
          simp only [renameLeaf, List.mem_map] at hl
          obtain ⟨l₀, hl₀, rfl⟩ := hl
          exact ⟨hσ _, hσ _, (a₅ l₀ hl₀).2.2⟩
    · exact h.fringe k hk f hf'

end ReplayTable

/-- Every entry of the clearing chain has its name listed and sweep names in range. -/
theorem clearChain_mem_names (base K : ℕ) : ∀ (os : List ℕ) (i : ℕ), ∀ t ∈ clearChain base K os i,
    t.1 ∈ os ∧ (∃ j ≤ i + 2 * os.length, t.2.1 = sweepName base K j) ∧
      (∃ j ≤ i + 2 * os.length, t.2.2 = sweepName base K j)
  | [], _, t, ht => absurd ht List.not_mem_nil
  | o :: os, i, t, ht => by
      simp only [clearChain, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨List.mem_cons_self, ⟨i + 1, by simp only [List.length_cons]; omega, rfl⟩,
          ⟨i + 2, by simp only [List.length_cons]; omega, rfl⟩⟩
      · obtain ⟨h₁, ⟨j, hj, e⟩, ⟨j', hj', e'⟩⟩ := clearChain_mem_names base K os (i + 2) t ht
        refine ⟨List.mem_cons_of_mem _ h₁, ⟨j, ?_, e⟩, ⟨j', ?_, e'⟩⟩ <;> simp only [List.length_cons] <;> omega

/-- Every entry of a reversed chain comes from the entries of the chain. -/
theorem revChain_names {ts : List (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ} (ht : t ∈ revChain ts) :
    t.1 ∈ ts.map (·.1) ∧ t.2.1 ∈ ts.map (·.2.1) ∧ t.2.2 ∈ ts.map (·.2.2) := by
  unfold revChain at ht
  obtain ⟨t₁, t₂, t₃⟩ := t
  have h₁ := List.of_mem_zip ht
  have h₂ := List.of_mem_zip h₁.2
  exact ⟨List.mem_reverse.mp h₁.1, List.mem_reverse.mp h₂.1, h₂.2⟩

/-- Every clearing link has its names among the chain names. -/
theorem clearLinks_names : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)), ∀ p ∈ clearLinks yIn ts,
    p.1 ∈ ts.map (·.1) ∧ (p.2.1 = yIn ∨ p.2.1 ∈ ts.map (·.2.2)) ∧ p.2.2.1 ∈ ts.map (·.2.2) ∧ p.2.2.2.1 ∈ ts.map (·.1)
  | _, [], p, hp => absurd hp List.not_mem_nil
  | yIn, (o, f, w) :: rest, p, hp => by
      simp only [clearLinks, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp
      · obtain ⟨a, b, c, e⟩ := clearLinks_names w rest p hp
        refine ⟨List.mem_cons_of_mem _ a, ?_, List.mem_cons_of_mem _ c, List.mem_cons_of_mem _ e⟩
        rcases b with b | b
        · exact Or.inr (by rw [b]; exact List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ b)

/-- The output of a chain is its input or an output of one of its triples. -/
theorem chainOut_eq_or_mem : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)),
    chainOut yIn ts = yIn ∨ chainOut yIn ts ∈ ts.map (·.2.2)
  | _, [] => Or.inl rfl
  | _, (o, f, w) :: rest => by
      simp only [chainOut]
      rcases chainOut_eq_or_mem w rest with h | h
      · rw [h]; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The chain middles are third components of the triples. -/
theorem chainMiddles_mem : ∀ ts : List (ℕ × ℕ × ℕ), ∀ x ∈ chainMiddles ts, x ∈ ts.map (·.2.2)
  | [], x, hx => absurd hx List.not_mem_nil
  | [_], x, hx => absurd hx List.not_mem_nil
  | (_, _, w) :: t :: rest, x, hx => by
      simp only [chainMiddles, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (chainMiddles_mem (t :: rest) x hx)

/-- The cleared leg is the root or a new chain name. -/
theorem clearLeg_mem (ts : List (ℕ × ℕ × ℕ)) (r : ℕ) : clearLeg ts r = r ∨ clearLeg ts r ∈ ts.map (·.2.1) := by
  unfold clearLeg
  cases h : ts.find? (fun t => t.1 = r) with
  | none => exact Or.inl rfl
  | some t => exact Or.inr (List.mem_map_of_mem (List.mem_of_find?_eq_some h))

/-- A successful lookup comes from an entry of the table. -/
theorem lookup_mem' {α : Type} {l : List (ℕ × α)} {k : ℕ} {a : α} (h : l.lookup k = some a) : (k, a) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right _ List.mem_cons_self

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Bundling a chain keeps all names in `P`, when its bundle names are. -/
theorem names_bundleChainStep_in {P : ℕ → Prop} {m : Macro} {s : Bool} {root : ℕ} {links : List StripLink}
    {B₁ B₂ e₀ : ℕ} (hm : ∀ e ∈ m.2.1.map Prod.fst, P e) (h₁ : P B₁) (h₂ : P B₂) :
    ∀ e ∈ (T.bundleChainStep m s root links B₁ B₂ e₀).2.1.map Prod.fst, P e := by
  refine names_replaceRegion_in (names_extendWords_in hm) fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h₁
  · exact h₂

/-- Bundling a chain keeps all names at most `B`, when its bundle names are. -/
theorem names_bundleChainStep_le {m : Macro} {s : Bool} {root : ℕ} {links : List StripLink} {B₁ B₂ e₀ B : ℕ}
    (hm : ∀ e ∈ m.2.1.map Prod.fst, e ≤ B) (h₁ : B₁ ≤ B) (h₂ : B₂ ≤ B) :
    ∀ e ∈ (T.bundleChainStep m s root links B₁ B₂ e₀).2.1.map Prod.fst, e ≤ B :=
  T.names_bundleChainStep_in (P := (· ≤ B)) hm h₁ h₂

/-- **The names after a clearing through a COPY node** have every property of the names before and of the slots of
the clearing. -/
theorem clearRootD_namesIn (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (ds : List ℕ)
    (hds : ∀ k ∈ ds, k ∈ M.blackDarts) (b kk e₀ : ℕ) {P : ℕ → Prop} (h : DataNamesIn M P D)
    (hfresh : ∀ j ≤ 2 * ds.length + 2, P (sweepName b kk j)) :
    DataNamesIn M P (T.clearRootD M D i ds b kk e₀) := by
  unfold clearRootD
  split_ifs with hs
  · exact h
  set ts := clearChain b kk (ds.map D.root) 0 with hts
  have tsB : ∀ t ∈ ts, P t.1 ∧ P t.2.1 ∧ P t.2.2 := by
    intro t ht
    obtain ⟨h₁, ⟨j, hj, e⟩, ⟨j', hj', e'⟩⟩ := clearChain_mem_names b kk (ds.map D.root) 0 t ht
    obtain ⟨k, hk, ek⟩ := List.mem_map.mp h₁
    simp only [List.length_map] at hj hj'
    refine ⟨by rw [← ek]; exact h.root k (hds k hk), by rw [e]; exact hfresh j (by omega),
      by rw [e']; exact hfresh j' (by omega)⟩
  have mapB : ∀ (f : ℕ × ℕ × ℕ → ℕ), (∀ t ∈ ts, P (f t)) → ∀ x ∈ ts.map f, P x := by
    intro f hf x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hf t ht
  have B0 := hfresh 0 (by omega)
  have outB : P (chainOut (sweepName b kk 0) ts) := by
    rcases chainOut_eq_or_mem (sweepName b kk 0) ts with e | e
    · rw [e]; exact B0
    · exact mapB _ (fun t ht => (tsB t ht).2.2) _ e
  refine ⟨?_, h.hostIn, ?_, ?_, ?_, h.fringe, h.names⟩
  · -- the ribbons
    unfold clearOpt
    simp only [hs, ↓reduceIte]
    refine names_replaceRegion_in ?_ (fun _ hp => absurd hp List.not_mem_nil)
    refine names_replaceRegion_in ?_ fun p hp => ?_
    · exact names_bundleChainStep_in T (names_replaceRegion_in h.ribbons (fun _ hp => absurd hp List.not_mem_nil))
        B0 outB
    · simp only [moveStripFresh, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨t, ht, rfl⟩ | ⟨w, hw, rfl⟩
      · exact mapB _ (fun t ht => (tsB t ht).2.1) _ (revChain_names ht).2.1
      · obtain ⟨t, ht, e⟩ := List.mem_map.mp (chainMiddles_mem _ w hw)
        show P w
        rw [← e]
        exact mapB _ (fun t ht => (tsB t ht).2.2) _ (revChain_names ht).2.2
  · intro k hk
    simp only [clearedRoot]
    split_ifs
    · exact (h.names i hi).1
    · rcases clearLeg_mem (revChain ts) (D.root k) with e | e
      · rw [e]; exact h.root k hk
      · obtain ⟨t, ht, e'⟩ := List.mem_map.mp e
        rw [← e']
        exact mapB _ (fun t ht => (tsB t ht).2.1) _ (revChain_names ht).2.1
  · intro k hk x hx
    dsimp only at hx
    by_cases e : M.vertex k = M.vertex i
    · rw [e, Function.update_self] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (h.names i hi).1
      · exact mapB _ (fun t ht => (tsB t ht).2.1) _ hx
    · rw [Function.update_of_ne e] at hx
      exact h.legs k hk x hx
  · intro k hk l hl
    simp only [clearedStem] at hl
    split_ifs at hl
    · exact absurd hl List.not_mem_nil
    · rcases List.mem_append.mp hl with hl | hl
      · cases hlk : (clearLinks (sweepName b kk 0) (revChain ts)).lookup (D.root k) with
        | none => rw [hlk] at hl; exact absurd hl List.not_mem_nil
        | some l₀ =>
            rw [hlk, Option.toList_some, List.mem_singleton] at hl
            subst hl
            obtain ⟨-, a₂, a₃, a₄⟩ := clearLinks_names _ _ _ (lookup_mem' hlk)
            refine ⟨?_, ?_, ?_⟩
            · rcases a₂ with e | e
              · rw [e]; exact B0
              · obtain ⟨t, ht, e'⟩ := List.mem_map.mp e
                rw [← e']; exact mapB _ (fun t ht => (tsB t ht).2.2) _ (revChain_names ht).2.2
            · obtain ⟨t, ht, e'⟩ := List.mem_map.mp a₃
              rw [← e']; exact mapB _ (fun t ht => (tsB t ht).2.2) _ (revChain_names ht).2.2
            · obtain ⟨t, ht, e'⟩ := List.mem_map.mp a₄
              rw [← e']; exact mapB _ (fun t ht => (tsB t ht).1) _ (revChain_names ht).1
      · exact h.stem k hk l hl

end ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Inserting a root keeps the data names in `P`, when the new names are. -/
theorem insertRootD_namesIn (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (others : List ℕ)
    (b kk e₀ : ℕ) {P : ℕ → Prop} (hothers : ∀ x ∈ others, P x) (h : DataNamesIn M P D)
    (hfresh : ∀ j ≤ 2, P (sweepName b kk j)) : DataNamesIn M P (T.insertRootD M D i others b kk e₀) := by
  have g0 := hfresh 0 (by omega)
  have g1 := hfresh 1 (by omega)
  have g2 := hfresh 2 (by omega)
  refine ⟨?_, h.hostIn, ?_, ?_, ?_, h.fringe, h.names⟩
  · refine names_replaceRegion_in h.ribbons fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact g0
    · exact g1
    · exact g2
  · intro k hk
    simp only [insertRootD]
    by_cases e : k = i
    · rw [e, Function.update_self]; exact g0
    · rw [Function.update_of_ne e]; exact h.root k hk
  · intro k hk x hx
    simp only [insertRootD] at hx
    by_cases e : M.vertex k = M.vertex i
    · rw [e, Function.update_self] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact g0
      · exact hothers x hx
    · rw [Function.update_of_ne e] at hx
      exact h.legs k hk x hx
  · intro k hk l hl
    simp only [insertRootD] at hl
    by_cases e : k = i
    · rw [e, Function.update_self] at hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨g1, g2, h.root i hi⟩
      · exact h.stem i hi l hl
    · rw [Function.update_of_ne e] at hl
      exact h.stem k hk l hl

/-- Bundling a root keeps the data names in `P`, when the sweep names are. -/
theorem bundleRootD_namesIn (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (b kk e₀ : ℕ)
    {P : ℕ → Prop} (h : DataNamesIn M P D) (hfresh : ∀ j ≤ 4, P (sweepName b kk j)) :
    DataNamesIn M P (T.bundleRootD M D i b kk e₀) := by
  have g3 := hfresh 3 (by omega)
  have g4 := hfresh 4 (by omega)
  refine ⟨names_bundleChainStep_in T h.ribbons g3 g4, h.hostIn, h.root, h.legs, ?_, h.fringe, h.names⟩
  intro k hk l hl
  simp only [bundleRootD, bundledStem] at hl
  split_ifs at hl with e
  · rw [List.mem_singleton] at hl
    subst hl
    exact ⟨g3, g4, (h.names i hi).1⟩
  · exact h.stem k hk l hl

/-- Bundling a corner keeps the data names in `P`, when the sweep names are. -/
theorem bundleCornerD_namesIn (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (b kk e₀ : ℕ)
    {P : ℕ → Prop} (h : DataNamesIn M P D) (hfresh : ∀ j ≤ 4, P (sweepName b kk j)) :
    DataNamesIn M P (T.bundleCornerD M D i b kk e₀) := by
  have g3 := hfresh 3 (by omega)
  have g4 := hfresh 4 (by omega)
  refine ⟨names_bundleChainStep_in T h.ribbons g3 g4, h.hostIn, h.root, h.legs, ?_, h.fringe, h.names⟩
  intro k hk l hl
  simp only [bundleCornerD, bundledStem] at hl
  split_ifs at hl with e
  · rw [List.mem_singleton] at hl
    subst hl
    exact ⟨g3, g4, (h.names i hi).1⟩
  · exact h.stem k hk l hl

/-- The exit keeps the data names in `P`, when the new names are. -/
theorem exitD_namesIn (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (pre : List StripLink)
    (hpre : ∀ l ∈ pre, l ∈ D.stem i) (y₁ y₂ ω r x r'' : ℕ) {P : ℕ → Prop} (h : DataNamesIn M P D) (hy₁ : P y₁)
    (hy₂ : P y₂) (hr : P r) (hx : P x) (hr'' : P r'') :
    DataNamesIn M P (T.exitD M D i pre y₁ y₂ ω r x r'') := by
  refine ⟨?_, h.hostIn, h.root, h.legs, ?_, h.fringe, h.names⟩
  · refine names_replaceRegion_in h.ribbons fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hx
    · exact hr''
  · intro k hk l hl
    simp only [exitD] at hl
    by_cases e : k = i
    · rw [e, Function.update_self] at hl
      simp only [exitStem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with hl | rfl | rfl
      · exact h.stem i hi l (hpre l hl)
      · exact ⟨hy₁, hy₂, hx⟩
      · exact ⟨hr, hr'', (h.names i hi).1⟩
    · rw [Function.update_of_ne e] at hl
      exact h.stem k hk l hl

end ReplayTable

/-- Ungluing keeps the data names in `P`, when the new name is. -/
theorem unglueD_namesIn {M : LiveMap} {P : ℕ → Prop} {D : ClearData} (h : DataNamesIn M P D) (v : MacroVertex)
    (rest : List MacroVertex) (vb J : Expr) (κ ω x y r f : ℕ) (hr : P r) :
    DataNamesIn M P (unglueD D v rest vb J κ ω x y r f) := by
  refine ⟨?_, h.hostIn, h.root, h.legs, h.stem, h.fringe, h.names⟩
  refine names_replaceRegion_in (names_extendWords_in h.ribbons) fun p hp => ?_
  rw [List.mem_singleton] at hp
  rw [hp]
  exact hr

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- Fusion keeps the data names in `P`. -/
theorem fuseD_namesIn {M : LiveMap} {P : ℕ → Prop} {D : ClearData} (h : DataNamesIn M P D) (O rest : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) : DataNamesIn M P (X.fuseD D O rest IO Bd) :=
  ⟨names_replaceRegion_in (names_extendWords_in h.ribbons) (fun _ hp => absurd hp List.not_mem_nil), h.hostIn,
    h.root, h.legs, h.stem, h.fringe, h.names⟩

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
