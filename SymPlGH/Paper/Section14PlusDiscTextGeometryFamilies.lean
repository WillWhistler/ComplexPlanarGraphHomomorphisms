module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryNodes

/-!
# The wraps and bends of the discs that the nodes of the expressions build (Lemma 14.36)

The families of the discs that `nodeParts` builds, read for their wraps and bends (`Disc.str`): a wrap by the duals of
items (`wrapItems`), a chain of wraps (`rotWraps`, `crossWraps`), the inclusions and adjoints of a rotated form, the
juxtaposition of two constructions (C1) (`Body.append`). Each lemma says where a wrap or a bend of the family stands and
with which string, and the entries of `Record.wrapEs` cover the families (`FamCovered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {W A : Type}

/-! ## Covering, moved and joined -/

theorem famCovered_prefE {fam : List (Disc W A × List Step)} {es : List (List Step × List W × OccKey)}
    (h : FamCovered fam es) (pre : List Step) :
    FamCovered (fam.map fun e => (e.1, pre ++ e.2)) (es.map fun e => (pre ++ e.1, e.2)) := by
  intro e he S hS
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  obtain ⟨k, hk⟩ := h e' he' S hS
  exact ⟨k, List.mem_map.mpr ⟨_, hk, rfl⟩⟩

theorem famCovered_append {f₁ f₂ : List (Disc W A × List Step)} {e₁ e₂ : List (List Step × List W × OccKey)}
    (h₁ : FamCovered f₁ e₁) (h₂ : FamCovered f₂ e₂) : FamCovered (f₁ ++ f₂) (e₁ ++ e₂) := by
  intro e he S hS
  rcases List.mem_append.mp he with he | he
  · obtain ⟨k, hk⟩ := h₁ e he S hS
    exact ⟨k, List.mem_append_left _ hk⟩
  · obtain ⟨k, hk⟩ := h₂ e he S hS
    exact ⟨k, List.mem_append_right _ hk⟩

theorem famCovered_mono {fam : List (Disc W A × List Step)} {es es' : List (List Step × List W × OccKey)}
    (h : FamCovered fam es) (hs : ∀ x ∈ es, x ∈ es') : FamCovered fam es' := by
  intro e he S hS
  obtain ⟨k, hk⟩ := h e he S hS
  exact ⟨k, hs _ hk⟩

theorem famCovered_nil (es : List (List Step × List W × OccKey)) : FamCovered ([] : List (Disc W A × List Step)) es :=
  fun _ he => absurd he List.not_mem_nil

/-- A disc that is neither a wrap nor a bend, at the head of its family. -/
theorem famCovered_cons_none {d : Disc W A} (hd : d.str = none) {fam : List (Disc W A × List Step)}
    {es : List (List Step × List W × OccKey)} (h : FamCovered fam es) : FamCovered ((d, []) :: fam) es := by
  intro e he S hS
  rcases List.mem_cons.mp he with rfl | he
  · rw [hd] at hS; exact absurd hS (by simp)
  · exact h e he S hS

/-! ## Chains of wraps -/

theorem p36WrapSteps_succ' (n : ℕ) :
    p36WrapSteps n ++ [Step.compR, Step.compR, Step.tens_r, Step.tens_l] = p36WrapSteps (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show ([Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ p36WrapSteps n) ++ _ =
        [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ p36WrapSteps (n + 1)
      rw [List.append_assoc, ih]

/-- **A chain of wraps** `l.foldr`, the first outermost: a wrap or bend of its family is the wrap number `t`, at the
depth `t`, with the string of the member `t`, or a wrap or bend of the disc inside, under all the wraps. -/
theorem family_wrapChain {ι : Type} (pt : ι → List W) (xs : ι → List W) (ch : ι → Term W A) (d₀ : ι) :
    ∀ (l : List ι) (Δ : Disc W A) (e : Disc W A × List Step),
      e ∈ (l.foldr (fun q Δ => Disc.wrap (pt q) (xs q) (ch q) Δ) Δ).family → ∀ S, e.1.str = some S →
        (∃ t < l.length, e.2 = p36WrapSteps t ∧ S = xs (l.getD t d₀)) ∨
          ∃ e' ∈ Δ.family, e.2 = p36WrapSteps l.length ++ e'.2 ∧ e'.1.str = some S
  | [], Δ, e, he, S, hS => Or.inr ⟨e, he, rfl, hS⟩
  | q :: l, Δ, e, he, S, hS => by
      simp only [List.foldr_cons, Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · simp only [Disc.str, Option.some.injEq] at hS
        exact Or.inl ⟨0, by simp, rfl, by simp [hS]⟩
      rcases family_wrapChain pt xs ch d₀ l Δ e₀ he₀ S hS with ⟨t, ht, h1, h2⟩ | ⟨e', he', h1, h2⟩
      · exact Or.inl ⟨t + 1, by simp; omega, by rw [h1]; rfl, by simpa using h2⟩
      · exact Or.inr ⟨e', he', by rw [h1]; simp [p36WrapSteps], h2⟩

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The wraps by the duals of items** (`wrapItems`, the first item innermost): a wrap or bend of the family is the
wrap at the depth `j` by the dual of the item `j` from the end, or one of the disc inside, under all the wraps. -/
theorem family_wrapItems : ∀ (l : List Item) (Δ : Disc Letter (Piece P)) (e : Disc Letter (Piece P) × List Step),
    e ∈ (wrapItems Cat ws Δ l).family → ∀ S, e.1.str = some S →
      (∃ j < l.length, e.2 = p36WrapSteps j ∧ S = WordNode.dualWord (discLetters Cat ws [l.reverse.getD j (.node 0 false)])) ∨
        ∃ e' ∈ Δ.family, e.2 = p36WrapSteps l.length ++ e'.2 ∧ e'.1.str = some S
  | [], Δ, e, he, S, hS => Or.inr ⟨e, he, rfl, hS⟩
  | it :: l, Δ, e, he, S, hS => by
      rcases family_wrapItems l _ e he S hS with ⟨j, hj, h1, h2⟩ | ⟨e', he', h1, h2⟩
      · refine Or.inl ⟨j, by simp; omega, h1, ?_⟩
        rw [h2, List.reverse_cons, List.getD_append _ _ _ _ (by simpa using hj)]
      · simp only [Disc.family, List.mem_cons, List.mem_map] at he'
        rcases he' with rfl | ⟨e₀, he₀, rfl⟩
        · simp only [Disc.str, Option.some.injEq] at h2
          refine Or.inl ⟨l.length, by simp, by simpa using h1, ?_⟩
          rw [← h2, List.reverse_cons, List.getD_append_right _ _ _ _ (by simp)]
          simp
        · refine Or.inr ⟨e₀, he₀, ?_, h2⟩
          rw [h1, ← List.append_assoc, p36WrapSteps_succ']
          rfl


/-! ## The juxtaposition of two constructions (C1) -/

theorem length_items_append : ∀ (ba bb : Body W A), (ba.append bb).items.length = ba.items.length + bb.items.length
  | .nil, bb => by simp [Body.append, Body.items]
  | .disc d r, bb => by simp [Body.append, Body.items, length_items_append r bb]; omega
  | .leg w r, bb => by simp [Body.append, Body.items, length_items_append r bb]; omega

/-- **The family of the juxtaposition of two constructions (C1)**: that of the first, then that of the second after the
items of the first. -/
theorem family_bodyAppend : ∀ (ba bb : Body W A),
    (ba.append bb).family = ba.family ++ bb.family.map fun e => (e.1, tensRs ba.items.length ++ e.2)
  | .nil, bb => by simp [Body.append, Body.family, Body.items, tensRs]
  | .disc d r, bb => by
      simp only [Body.append, Body.family, family_bodyAppend r bb, List.map_append, List.map_map, List.append_assoc,
        Body.items, List.length_cons]
      congr 2
  | .leg w r, bb => by
      simp only [Body.append, Body.family, family_bodyAppend r bb, List.map_append, List.map_map, Body.items,
        List.length_cons]
      congr 1

theorem famCovered_bodyAppend {ba bb : Body W A} {ea eb : List (List Step × List W × OccKey)}
    (ha : FamCovered ba.family ea) (hb : FamCovered bb.family eb) :
    FamCovered (ba.append bb).family (ea ++ eb.map fun e => (tensRs ba.items.length ++ e.1, e.2)) := by
  rw [family_bodyAppend]
  exact famCovered_append ha (famCovered_prefE hb _)

/-! ## The map of a rotated form -/

/-- A construction (C1) with one local tensor, round a disc: the wraps and bends are those of the disc, one step in. -/
theorem famCovered_incl {p : List W} {l : Term W A} {Δ : Disc W A} {es : List (List Step × List W × OccKey)}
    (h : FamCovered Δ.family es) :
    FamCovered (Disc.local p (some l) (.disc Δ .nil)).family (es.map fun e => ([Step.compR, Step.tens_l] ++ e.1, e.2)) := by
  have hf : (Disc.local p (some l) (.disc Δ .nil)).family =
      (Disc.local p (some l) (.disc Δ .nil), []) :: Δ.family.map fun e => (e.1, [Step.compR, Step.tens_l] ++ e.2) := by
    simp [Disc.family, Body.family, Function.comp_def]
  rw [hf]
  exact famCovered_cons_none rfl (famCovered_prefE h _)

theorem famCovered_rotDisc {oR oL : Option (RotSide P)} (c₁ c₂ : List Item) {dJ : Disc Letter (Piece P)}
    {es : List (List Step × Word × OccKey)} (h : FamCovered dJ.family es) (base : ℕ) :
    FamCovered (rotDisc Cat ws oR oL c₁ c₂ dJ).family (rotMapE Cat ws oR oL c₁ base es) := by
  -- the adjoints
  have h1 : FamCovered (adjL Cat oR oL (adjR Cat oR oL dJ)).family (prefE (inclPre oL ++ inclPre oR) es) := by
    have hR : FamCovered (adjR Cat oR oL dJ).family (prefE (inclPre oR) es) := by
      cases oR with
      | none => simpa [adjR, inclPre, prefE, Function.comp_def] using h
      | some sp => exact famCovered_incl h
    cases oL with
    | none => simpa [adjL, inclPre, prefE, List.map_map, Function.comp_def] using hR
    | some sp =>
        have := famCovered_incl (p := rotSideColours Cat oR ++ colourPair Cat sp.side)
          (l := .tensor (.ident (rotSideColours Cat oR)) (.atom sp.adj)) hR
        simpa [adjL, inclPre, prefE, List.map_map, Function.comp_def] using this
  -- the wraps
  have h2 : FamCovered (rotWraps Cat ws oR oL (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ))).family
      ((List.range (rotPorts Cat ws c₁).length).map (fun t => (p36WrapSteps t,
          Cat.pws ws [(rotPorts Cat ws c₁).getD t (0, false)],
          ownKey ((rotPorts Cat ws c₁).getD t (0, false)) (base + 2 * t))) ++
        prefE (p36WrapSteps (rotPorts Cat ws c₁).length) (prefE (inclPre oL ++ inclPre oR) es)) := by
    intro e he S hS
    rcases family_wrapChain _ (fun q => Cat.pws ws [q]) _ (0, false) _ _ e he S hS with ⟨t, ht, h3, h4⟩ |
        ⟨e', he', h3, h4⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, by rw [h3, h4]⟩)⟩
    · obtain ⟨k, hk⟩ := h1 e' he' S h4
      exact ⟨k, List.mem_append_right _ (List.mem_map.mpr ⟨_, hk, by rw [h3]⟩)⟩
  -- the inclusions
  have h3 : FamCovered (inclR oR oL (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁)
      (adjL Cat oR oL (adjR Cat oR oL dJ))))).family
      (prefE (inclPre oR ++ inclPre oL) ((List.range (rotPorts Cat ws c₁).length).map (fun t => (p36WrapSteps t,
          Cat.pws ws [(rotPorts Cat ws c₁).getD t (0, false)],
          ownKey ((rotPorts Cat ws c₁).getD t (0, false)) (base + 2 * t))) ++
        prefE (p36WrapSteps (rotPorts Cat ws c₁).length) (prefE (inclPre oL ++ inclPre oR) es))) := by
    have hL : FamCovered (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁)
        (adjL Cat oR oL (adjR Cat oR oL dJ)))).family (prefE (inclPre oL)
          ((List.range (rotPorts Cat ws c₁).length).map (fun t => (p36WrapSteps t,
            Cat.pws ws [(rotPorts Cat ws c₁).getD t (0, false)],
            ownKey ((rotPorts Cat ws c₁).getD t (0, false)) (base + 2 * t))) ++
          prefE (p36WrapSteps (rotPorts Cat ws c₁).length) (prefE (inclPre oL ++ inclPre oR) es))) := by
      cases oL with
      | none => simpa [inclL, inclPre, prefE, Function.comp_def] using h2
      | some sp => exact famCovered_incl h2
    cases oR with
    | none => simpa [inclR, inclPre, prefE, List.map_map, Function.comp_def] using hL
    | some sp =>
        have := famCovered_incl (p := sp.incl.src ++ sideSrc oL)
          (l := .tensor (.atom sp.incl) (.ident (sideSrc oL))) hL
        simpa [inclR, inclPre, prefE, List.map_map, Function.comp_def] using this
  -- the pairing
  intro e he S hS
  simp only [rotDisc, Disc.family, List.mem_cons, List.mem_map] at he
  rcases he with rfl | ⟨e₀, he₀, rfl⟩
  · simp [Disc.str] at hS
  obtain ⟨k, hk⟩ := h3 e₀ he₀ S hS
  have hE : rotMapE Cat ws oR oL c₁ base es = prefE [Step.compL] (prefE (inclPre oR ++ inclPre oL)
      ((List.range (rotPorts Cat ws c₁).length).map (fun t => (p36WrapSteps t,
          Cat.pws ws [(rotPorts Cat ws c₁).getD t (0, false)],
          ownKey ((rotPorts Cat ws c₁).getD t (0, false)) (base + 2 * t))) ++
        prefE (p36WrapSteps (rotPorts Cat ws c₁).length) (prefE (inclPre oL ++ inclPre oR) es))) := by
    simp [rotMapE, prefE, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
  rw [hE]
  exact ⟨k, List.mem_map.mpr ⟨_, hk, rfl⟩⟩

end SymPlGH.Paper.Section14Composite
