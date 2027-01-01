module

public import SymPlGH.Paper.Section14RecordPlusRunsChainPublicChains
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpanNbrs
public import SymPlGH.Paper.Section14RecordPlusRunsChainWalk

/-!
# The search from the public starts of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.23)

The **seeds** of an expression (`seedsOf`), in the order of its leaves: at a reader or a selection of one letter at the
leaf `o`, its target letter `(o, 1)`, from which the walk goes on away from the source letter `(o, 0)`; and, after the
passage of the reader (or of a free selection), its source letter, from which the walk goes on away from the target
letter; at a table whose source is not dualized, the first letter of its target, from which the walk goes on away
from the letter of its source that it continues. The **search** (`seedWalk`) runs the walk along a graph of degree two
(`degWalk`) over the listed neighbours (`spanNbrs`) from each seed in turn, and keeps the first walk that reaches a
letter where the stopping test answers. Every test is decidable and the walk is bounded by its fuel.

What the search returns is a public start with a chain to a stopping letter (`seedWalk_sound`); and when there is a
path of good joins from a reader, a selection or a cut start, meeting none after its first letter, the search finds a
chain (`seedWalk_complete`), with enough fuel: `D⁺` has no letter with three neighbours (`allDeg_plusD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Facts of the expressions -/

section Generic

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

theorem freeSelects_sub : ∀ (c : CExpr S) (o : ℕ), ∀ e ∈ freeSelects c o, e ∈ leavesFrom c o
  | .comp f g, o, e, he => by
      simp only [freeSelects, List.mem_append] at he
      rcases he with he | he
      · exact List.mem_append_left _ (freeSelects_sub f o e he)
      · split at he
        · simp at he
        · exact List.mem_append_right _ (freeSelects_sub g _ e he)
  | .tensor f g, o, e, he => by
      simp only [freeSelects, List.mem_append] at he
      rcases he with he | he
      · exact List.mem_append_left _ (freeSelects_sub f o e he)
      · exact List.mem_append_right _ (freeSelects_sub g _ e he)
  | .select ls, o, e, he => he
  | .occ _, _, _, he | .read _, _, _, he | .table _ _ _, _, _, he | .identity _, _, _, he | .cup _, _, _, he
  | .cap _, _, _, he => by simp [freeSelects] at he

theorem mem_free_iff {c : CExpr S} {o : ℕ} {ls : List (Fin n)} (hs : (o, CExpr.select ls) ∈ leavesFrom c 0) :
    o ∈ (freeSelects c 0).map Prod.fst ↔ (o, CExpr.select ls) ∈ freeSelects c 0 := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    have := leaf_unique_of (freeSelects_sub c 0 e he) hs rfl
    rw [← this]; exact he
  · intro h; exact List.mem_map_of_mem h

theorem runJoins_of_mem_leaf : ∀ (c : CExpr S) (o : ℕ) {o' : ℕ} {d : CExpr S}, (o', d) ∈ leavesFrom c o →
    ∀ {x y : ℕ × ℕ} {φ : Bool}, RunJoins ws d o' x y φ → RunJoins ws c o x y φ
  | .comp f g, o, o', d, hd, x, y, φ, h => by
      simp only [leavesFrom, List.mem_append] at hd
      rcases hd with hd | hd
      · exact Or.inl (runJoins_of_mem_leaf f o hd h)
      · exact Or.inr (Or.inl (runJoins_of_mem_leaf g _ hd h))
  | .tensor f g, o, o', d, hd, x, y, φ, h => by
      simp only [leavesFrom, List.mem_append] at hd
      rcases hd with hd | hd
      · exact Or.inl (runJoins_of_mem_leaf f o hd h)
      · exact Or.inr (runJoins_of_mem_leaf g _ hd h)
  | .occ _, o, _, _, hd, _, _, _, h | .read _, o, _, _, hd, _, _, _, h | .table _ _ _, o, _, _, hd, _, _, _, h
  | .identity _, o, _, _, hd, _, _, _, h | .cup _, o, _, _, hd, _, _, _, h | .cap _, o, _, _, hd, _, _, _, h
  | .select _, o, _, _, hd, _, _, _, h => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      exact h

theorem allDeg_of_leaves : ∀ (c : CExpr S) (o : ℕ),
    (∀ o' l s t, (o', CExpr.table l s t) ∈ leavesFrom c o → TableDeg ws s t) → AllDeg ws c
  | .comp f g, o, h => ⟨allDeg_of_leaves f o fun o' l s t he => h o' l s t (List.mem_append_left _ he),
      allDeg_of_leaves g _ fun o' l s t he => h o' l s t (List.mem_append_right _ he)⟩
  | .tensor f g, o, h => ⟨allDeg_of_leaves f o fun o' l s t he => h o' l s t (List.mem_append_left _ he),
      allDeg_of_leaves g _ fun o' l s t he => h o' l s t (List.mem_append_right _ he)⟩
  | .table l s t, o, h => h o l s t (by simp [leavesFrom])
  | .occ _, _, _ | .read _, _, _ | .identity _, _, _ | .cup _, _, _ | .cap _, _, _ | .select _, _, _ => trivial

end Generic

/-! ## The search on `D⁺` -/

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

section Plus

theorem startChainOK_append {c : CExpr P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} :
    ∀ {x z : ℕ × ℕ} {a b : List StartStep}, (∃ y, Record.StartChainOK Cat K r c passes x a y ∧
      Record.StartChainOK Cat K r c passes y b z) → Record.StartChainOK Cat K r c passes x (a ++ b) z
  | x, z, [], b, ⟨y, h1, h2⟩ => by
      have : x = y := h1
      subst this; exact h2
  | x, z, .step st true :: a, b, ⟨y, ⟨w, h1, h1'⟩, h2⟩ => ⟨w, h1, startChainOK_append ⟨y, h1', h2⟩⟩
  | x, z, .step st false :: a, b, ⟨y, ⟨w, h1, h1'⟩, h2⟩ => ⟨w, h1, startChainOK_append ⟨y, h1', h2⟩⟩
  | x, z, .ribbon X p true :: a, b, ⟨y, ⟨C, h0, h1, h2, h3, h4⟩, h5⟩ =>
      ⟨C, h0, h1, h2, h3, startChainOK_append ⟨y, h4, h5⟩⟩
  | x, z, .ribbon X p false :: a, b, ⟨y, ⟨C, h0, h1, h2, h3, h4⟩, h5⟩ =>
      ⟨C, h0, h1, h2, h3, startChainOK_append ⟨y, h4, h5⟩⟩
  | x, z, .read o :: a, b, ⟨y, ⟨h0, h1, h2⟩, h3⟩ => ⟨h0, h1, startChainOK_append ⟨y, h2, h3⟩⟩

/-- **A chain of listed edges is a chain from a start.** -/
theorem startChainOK_of_listed {c : CExpr P.R.signature} :
    ∀ {x y : ℕ × ℕ} {ls : List StartStep}, ListedChain (walkNbrs (Record.tws Cat K r) c) x ls y →
      Record.StartChainOK Cat K r c (plusPasses (Record.tws Cat K r)) x ls y
  | x, y, [], h => h
  | x, y, s :: ls, ⟨z, hz, h⟩ => by
      have ih := startChainOK_of_listed h
      obtain ⟨⟨z', st⟩, hm, he⟩ := List.mem_map.mp hz
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hn := spanNbrs_sound (Record.tws Cat K r) hm
      rcases st with _ | ⟨st, _ | _⟩
      · obtain ⟨⟨a, ha⟩, h1, h2⟩ := hn
        refine ⟨⟨a, Or.inl ha⟩, by ext <;> simp [h1], ?_⟩
        rw [← h2]; exact ih
      · exact ⟨z', hn, ih⟩
      · exact ⟨z', hn, ih⟩

/-- **A seed is a public start, with its steps to the letter that the walk starts from.** -/
theorem seed_spec {sd : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List StartStep}
    (h : sd ∈ seedsOf (Record.tws Cat K r) (Record.plusD Cat K r)) :
    Record.StartSeedAt Cat r (Record.plusD Cat K r) sd.1 ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) sd.1 sd.2.2.2 sd.2.2.1 := by
  obtain ⟨⟨o, e⟩, he, hs⟩ := List.mem_flatMap.mp h
  cases e with
  | read a =>
      simp only [leafSeeds, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨Or.inl ⟨_, mem_varLetters_read he⟩, rfl⟩
      · exact ⟨Or.inl ⟨_, mem_varLetters_read he⟩, ⟨a, Or.inl he⟩, rfl, rfl⟩
  | select ls =>
      rcases ls with _ | ⟨a, _ | _⟩
      · simp [leafSeeds] at hs
      · have hv : ((o, 1), varIndex (Record.plusD Cat K r) o + 0) ∈ varLetters (Record.plusD Cat K r) 0 0 := by
          simpa using mem_varLetters_select he (j := 0) (by simp)
        simp only [leafSeeds, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact ⟨Or.inl ⟨_, hv⟩, rfl⟩
        · split at hs
          · rename_i hf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            subst hs
            exact ⟨Or.inl ⟨_, hv⟩, ⟨a, Or.inr ((mem_free_iff he).mp hf)⟩, rfl, rfl⟩
          · simp at hs
      · simp [leafSeeds] at hs
  | table l s t =>
      simp only [leafSeeds] at hs
      split at hs
      · rename_i hs2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        subst hs
        exact ⟨Or.inr ⟨o, l, s, t, he, hs2, rfl⟩, rfl⟩
      · simp at hs
  | _ => simp [leafSeeds] at hs

/-- **What the search returns is a public start with a chain to a letter where the stopping test answers**, and on to
`target` when every answer of the test is a chain to `target`. -/
theorem seedWalk_sound {stop : ℕ × ℕ → Option (List StartStep)} {fuel : ℕ} {target : ℕ × ℕ}
    (hstop : ∀ v tail, stop v = some tail →
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) v tail target)
    {x₀ : ℕ × ℕ} {steps : List StartStep}
    (h : seedWalk (Record.tws Cat K r) (Record.plusD Cat K r) stop fuel = some (x₀, steps)) :
    Record.StartSeedAt Cat r (Record.plusD Cat K r) x₀ ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀ steps target := by
  obtain ⟨sd, hsd, hf⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨ls, hw, he⟩ := Option.map_eq_some_iff.mp hf
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨h1, h2⟩ := seed_spec hsd
  obtain ⟨ls₁, v, tail, rfl, hc, hv⟩ := degWalk_sound stop fuel _ _ ls hw
  refine ⟨h1, startChainOK_append ⟨_, h2, startChainOK_append ⟨v, startChainOK_of_listed hc, hstop v tail hv⟩⟩⟩

variable (htr : Cat.TransColour) (hcov : r.Covered Cat K)
include htr hcov

/-- **`D⁺` has no letter with three neighbours**: its tables are good tables. -/
theorem allDeg_plusD : AllDeg (Record.tws Cat K r) (Record.plusD Cat K r) := by
  refine allDeg_of_leaves _ _ 0 fun o' l s t he => ?_
  obtain ⟨Y, A, B, hsY, htY, hcont, -⟩ := goodTable_cutShape (table_plusD_good htr hcov he)
  have hm : (portWordAt (Record.tws Cat K r) s).length = Y.length + 1 := by
    show (portWordAt (Cat.plusProgram r.program) s).length = Y.length + 1
    rw [hsY]; simp
  have ht : (portWordAt (Record.tws Cat K r) t).length = Y.length + 1 := by
    show (portWordAt (Cat.plusProgram r.program) t).length = Y.length + 1
    rw [htY]; simp
  have hc : ∀ j, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j =
      (j + Y.length) % (Y.length + 1) := fun j => by rw [hm]; exact hcont j
  intro j hj
  rw [ht] at hj
  refine ⟨by rw [hc, hm]; exact Nat.mod_lt _ (by omega), fun j' hj' he' => ?_⟩
  rw [ht] at hj'
  rw [hc, hc] at he'
  rcases Nat.eq_zero_or_pos j with rfl | hj0 <;> rcases Nat.eq_zero_or_pos j' with rfl | hj0'
  · rfl
  · rw [show j' + Y.length = (j' - 1) + (Y.length + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he'
    omega
  · rw [show j + Y.length = (j - 1) + (Y.length + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he'
    omega
  · rw [show j + Y.length = (j - 1) + (Y.length + 1) by omega, show j' + Y.length = (j' - 1) + (Y.length + 1) by omega,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he'
    omega

/-- The joins of `D⁺`, in either orientation. -/
abbrev JoinAdjD (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (x y : ℕ × ℕ) : Prop :=
  ∃ φ, RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 x y φ ∨
    RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 y x φ

theorem joinAdjD_deg (x y₁ y₂ y₃ : ℕ × ℕ) (h₁ : JoinAdjD Cat K r x y₁) (h₂ : JoinAdjD Cat K r x y₂)
    (h₃ : JoinAdjD Cat K r x y₃) : y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃ := by
  have hd := allDeg_plusD htr hcov
  have mem : ∀ y, JoinAdjD Cat K r x y → ((x, y) ∈ joinsL (Record.tws Cat K r) (Record.plusD Cat K r) 0 ∨
      (y, x) ∈ joinsL (Record.tws Cat K r) (Record.plusD Cat K r) 0) := by
    rintro y ⟨φ, h | h⟩
    · exact Or.inl (runJoins_mem _ _ 0 h)
    · exact Or.inr (runJoins_mem _ _ 0 h)
  have ne : ∀ y, JoinAdjD Cat K r x y → y ≠ x := by
    rintro y ⟨φ, h | h⟩ rfl
    · exact joins_ne _ _ 0 hd _ (runJoins_mem _ _ 0 h) rfl
    · exact joins_ne _ _ 0 hd _ (runJoins_mem _ _ 0 h) rfl
  exact nbrs_le_two _ hd (mem _ h₁) (mem _ h₂) (mem _ h₃) (ne _ h₁) (ne _ h₂) (ne _ h₃)

omit htr hcov in
/-- **A listed neighbour is joined.** -/
theorem walkNbrs_adj {x y : ℕ × ℕ} {s : StartStep} (h : (y, s) ∈ walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) x) :
    JoinAdjD Cat K r x y := by
  obtain ⟨⟨y', st⟩, hm, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  have hn := spanNbrs_sound (Record.tws Cat K r) hm
  have hstep : ∀ st' a b, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r)
      st' a b → JoinAdjD Cat K r a b := by
    intro st' a b hs
    cases st' with
    | band i k =>
        obtain ⟨T, Sr, hi, ha, hb⟩ := hs
        obtain ⟨φ, h⟩ := runJoins_of_compPairs _ _ 0 (List.mem_of_getElem? hi) ha hb
        exact ⟨φ, Or.inl h⟩
    | cross o j =>
        obtain ⟨l, s, t, he, hj, -, rfl, rfl⟩ := hs
        exact ⟨false, Or.inr (runJoins_of_leaf _ _ 0 he ⟨j, hj, rfl, rfl, rfl⟩)⟩
    | read o =>
        obtain ⟨⟨a, ha | ha⟩, rfl, rfl⟩ := hs
        · exact ⟨false, Or.inl (runJoins_of_mem_leaf _ _ 0 ha ⟨rfl, rfl, rfl⟩)⟩
        · exact ⟨false, Or.inl (runJoins_of_mem_leaf _ _ 0 (freeSelects_sub _ 0 _ ha) ⟨0, by simp, rfl, rfl, rfl⟩)⟩
  rcases st with _ | ⟨st, _ | _⟩
  · obtain ⟨⟨a, ha⟩, h1, h2⟩ := hn
    refine ⟨false, Or.inl ?_⟩
    rw [h2]
    have : x = (x.1, 1) := by ext <;> simp [h1]
    rw [this]
    exact runJoins_of_mem_leaf _ _ 0 ha ⟨rfl, rfl, rfl⟩
  · obtain ⟨φ, h⟩ := hstep _ _ _ hn; exact ⟨φ, h.symm⟩
  · exact hstep _ _ _ hn

/-- **A good join into a letter away from the readers, the selections and the cut starts is listed.** -/
theorem listed_of_good {u v : ℕ × ℕ} (h : Record.GoodAdjD Cat K r u v) (hv : ¬ Record.SeedPtD Cat K r v) :
    ∃ s, (v, s) ∈ walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) u := by
  have key : ∀ st a b, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) st a b →
      (b = v ∨ a = v) → ¬ ∃ o, st = .read o := by
    rintro st a b hs hab ⟨o, rfl⟩
    obtain ⟨⟨a', ha | ha⟩, rfl, rfl⟩ := hs
    · rcases hab with rfl | rfl
      · exact hv (Or.inl ⟨a', ha⟩)
      · exact hv (Or.inl ⟨a', ha⟩)
    · rcases hab with rfl | rfl
      · exact hv (Or.inr (Or.inl ⟨_, freeSelects_sub _ 0 _ ha⟩))
      · exact hv (Or.inr (Or.inl ⟨_, freeSelects_sub _ 0 _ ha⟩))
  rcases stepAdj_of_good_right htr hcov h hv with ⟨st, hs⟩ | ⟨st, hs⟩
  · cases st with
    | band i k => exact ⟨_, List.mem_map.mpr ⟨_, (spanNbrs_band (Record.tws Cat K r) hs).1, rfl⟩⟩
    | cross o j => exact ⟨_, List.mem_map.mpr ⟨_, (spanNbrs_cross (Record.tws Cat K r) hs).1, rfl⟩⟩
    | read o => exact absurd ⟨o, rfl⟩ (key _ _ _ hs (Or.inl rfl))
  · cases st with
    | band i k => exact ⟨_, List.mem_map.mpr ⟨_, (spanNbrs_band (Record.tws Cat K r) hs).2, rfl⟩⟩
    | cross o j => exact ⟨_, List.mem_map.mpr ⟨_, (spanNbrs_cross (Record.tws Cat K r) hs).2, rfl⟩⟩
    | read o => exact absurd ⟨o, rfl⟩ (key _ _ _ hs (Or.inr rfl))

/-- **The search finds a chain along a path from a first public start.** Let `z, …` be a path of good joins without
repeated letters from a reader, a selection or a cut start `z` (a letter of `D⁺`, not at the source of a selection
that is not free), meeting none after `z`, along which the stopping test is silent before its last letter and
answers there; then the search with more fuel than the length of the path returns a chain. -/
theorem seedWalk_complete {stop : ℕ × ℕ → Option (List StartStep)} {fuel : ℕ} {z : ℕ × ℕ}
    {path : List (ℕ × ℕ)} {tail : List StartStep} (hz : Record.SeedPtD Cat K r z) (hnd : (z :: path).Nodup)
    (hch : (z :: path).IsChain (Record.GoodAdjD Cat K r)) (hnon : ∀ v ∈ path, ¬ Record.SeedPtD Cat K r v)
    (hzR : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) z)
    (hnf : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0 →
      (o, CExpr.select ls) ∉ freeSelects (Record.plusD Cat K r) 0 → z ≠ (o, 0))
    (hsil : ∀ v ∈ (z :: path).dropLast, stop v = none)
    (hstop : stop ((z :: path).getLast (List.cons_ne_nil z path)) = some tail) (hfuel : path.length < fuel) :
    (seedWalk (Record.tws Cat K r) (Record.plusD Cat K r) stop fuel).isSome := by
  -- the path is a chain of listed edges
  have hlist : (z :: path).IsChain (fun x y => ∃ s, (y, s) ∈ walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) x) := by
    have : ∀ (a : ℕ × ℕ) (l : List (ℕ × ℕ)), (a :: l).IsChain (Record.GoodAdjD Cat K r) →
        (∀ v ∈ l, ¬ Record.SeedPtD Cat K r v) →
        (a :: l).IsChain (fun x y => ∃ s, (y, s) ∈ walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) x) := by
      intro a l
      induction l generalizing a with
      | nil => intro _ _; exact List.isChain_singleton a
      | cons b l ih =>
          intro hc hn
          rw [List.isChain_cons_cons] at hc ⊢
          exact ⟨listed_of_good htr hcov hc.1 (hn b (by simp)),
            ih b hc.2 (fun v hv => hn v (List.mem_cons_of_mem _ hv))⟩
    exact this z path hch hnon
  -- the walk from a seed at `z`
  have hwalk : ∀ prev, prev ∉ path.take 1 → JoinAdjD Cat K r prev z →
      ∃ ls, degWalk (walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r)) stop fuel prev z = some (ls ++ tail) := by
    intro prev hp hadj
    obtain ⟨ls, h, -, -⟩ := degWalk_path (JoinAdjD Cat K r) (fun x y ⟨φ, h⟩ => ⟨φ, h.symm⟩)
      (fun x y s h => walkNbrs_adj h) (joinAdjD_deg htr hcov) stop tail path prev z _ fuel hnd hp hadj hlist rfl
      hsil hstop hfuel
    exact ⟨ls, h⟩
  have hfind : ∀ sd ∈ seedsOf (Record.tws Cat K r) (Record.plusD Cat K r), sd.2.2.1 = z → sd.2.1 ∉ path.take 1 →
      JoinAdjD Cat K r sd.2.1 z → (seedWalk (Record.tws Cat K r) (Record.plusD Cat K r) stop fuel).isSome := by
    intro sd hsd hcur hp hadj
    obtain ⟨ls, h⟩ := hwalk sd.2.1 hp hadj
    unfold seedWalk
    rw [List.findSome?_isSome_iff]
    exact ⟨sd, hsd, by rw [hcur, h]; rfl⟩
  have hseeds : ∀ e, e ∈ leavesFrom (Record.plusD Cat K r) 0 → ∀ sd ∈ leafSeeds (Record.tws Cat K r)
      ((freeSelects (Record.plusD Cat K r) 0).map Prod.fst) e, sd ∈ seedsOf (Record.tws Cat K r) (Record.plusD Cat K r) :=
    fun e he sd hsd => List.mem_flatMap.mpr ⟨e, he, hsd⟩
  -- a seed letter is not on the rest of the path
  have hoff : ∀ y, Record.SeedPtD Cat K r y → y ∉ path.take 1 := fun y hy hm =>
    hnon y (List.mem_of_mem_take hm) hy
  obtain ⟨e, he, he1, hzmem⟩ := hzR
  obtain ⟨o, d⟩ := e
  simp only at he1 hzmem
  subst he1
  rcases hz with ⟨a, ha⟩ | ⟨ls, hls⟩ | ⟨o', l, s, t, hct, hs2, hzc⟩
  · have hd : d = .read a := by
      have := leaf_unique_of he ha rfl; simp only [Prod.mk.injEq] at this; exact this.2
    subst hd
    have hseedR : ∀ k, Record.SeedPtD Cat K r (z.1, k) := fun k => Or.inl ⟨a, ha⟩
    simp [runSrc, runTgt, lettersAt] at hzmem
    rcases hzmem with h0 | h1
    · refine hfind ((z.1, 1), (z.1, 1), (z.1, 0), [.read z.1]) (hseeds _ ha _ (by simp [leafSeeds]))
        h0.symm (hoff _ (hseedR 1)) ⟨false, Or.inl ?_⟩
      rw [h0]; exact runJoins_of_mem_leaf _ _ 0 ha ⟨rfl, rfl, rfl⟩
    · refine hfind ((z.1, 1), (z.1, 0), (z.1, 1), []) (hseeds _ ha _ (by simp [leafSeeds]))
        h1.symm (hoff _ (hseedR 0)) ⟨false, Or.inr ?_⟩
      rw [h1]; exact runJoins_of_mem_leaf _ _ 0 ha ⟨rfl, rfl, rfl⟩
  · have hd : d = .select ls := by
      have := leaf_unique_of he hls rfl; simp only [Prod.mk.injEq] at this; exact this.2
    subst hd
    obtain ⟨a, rfl⟩ := select_plusD htr hcov hls
    have hseedR : ∀ k, Record.SeedPtD Cat K r (z.1, k) := fun k => Or.inr (Or.inl ⟨_, hls⟩)
    simp [runSrc, runTgt, lettersAt] at hzmem
    rcases hzmem with h0 | h1
    · have hfree : (z.1, CExpr.select [a]) ∈ freeSelects (Record.plusD Cat K r) 0 := by
        by_contra hf
        exact hnf _ _ hls hf h0
      refine hfind ((z.1, 1), (z.1, 1), (z.1, 0), [.read z.1])
        (hseeds _ hls _ (by simp [leafSeeds, (mem_free_iff hls).mpr hfree])) h0.symm
        (hoff _ (hseedR 1)) ⟨false, Or.inl ?_⟩
      rw [h0]; exact runJoins_of_mem_leaf _ _ 0 hls ⟨0, by simp, rfl, rfl, rfl⟩
    · refine hfind ((z.1, 1), (z.1, 0), (z.1, 1), []) (hseeds _ hls _ (by simp [leafSeeds]))
        h1.symm (hoff _ (hseedR 0)) ⟨false, Or.inr ?_⟩
      rw [h1]; exact runJoins_of_mem_leaf _ _ 0 hls ⟨0, by simp, rfl, rfl, rfl⟩
  · -- a cut start: the walk leaves the source letter that the cut continues behind
    have hz' : z = (o', (portWordAt (Record.tws Cat K r) s).length) := hzc
    have hoo : o' = z.1 := by rw [hz']
    subst hoo
    obtain ⟨Y, A, B, hsY, htY, hcont, -⟩ := goodTable_cutShape (table_plusD_good htr hcov hct)
    have ht : 0 < (portWordAt (Record.tws Cat K r) t).length := by
      show 0 < (portWordAt (Cat.plusProgram r.program) t).length
      rw [htY]; simp
    have hadj : JoinAdjD Cat K r (z.1, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length 0) z :=
      ⟨false, Or.inr (by rw [hz']; exact runJoins_of_mem_leaf _ _ 0 hct ⟨0, ht, by simp, rfl, rfl⟩)⟩
    refine hfind ((z.1, (portWordAt (Record.tws Cat K r) s).length),
      (z.1, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length 0),
      (z.1, (portWordAt (Record.tws Cat K r) s).length), []) (hseeds _ hct _ (by simp [leafSeeds, hs2])) hz'.symm ?_
      hadj
    -- the continued source letter is not the next letter of the path
    intro hm
    rcases path with _ | ⟨v, path⟩
    · simp at hm
    · simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hm
      have hzv : Record.GoodAdjD Cat K r z v := (List.isChain_cons_cons.mp hch).1
      rw [← hm] at hzv
      rcases hzv with ⟨⟨φ, hj⟩, hnc⟩ | ⟨⟨φ, hj⟩, -⟩
      · exact hnc ⟨(z.1, .table l s t), hct, l, s, t, rfl, hs2, hz', rfl⟩
      · -- no join starts at a letter of the source of a table other than inside a composite target
        rcases runJoins_sides (Record.tws Cat K r) _ 0 hj with ⟨e', he', h'⟩ | ⟨⟨e', he', h1, h2⟩, -⟩
        · have hfst := (leaf_join_fst (Record.tws Cat K r) (leavesFrom_isLeaf _ 0 _ he') h').1
          have hee : e' = (z.1, .table l s t) := leaf_unique_of he' hct hfst.symm
          subst hee
          obtain ⟨j, -, h1, -, -⟩ := h'
          simp only [Prod.mk.injEq] at h1
          have : tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length 0 <
              (portWordAt (Record.tws Cat K r) s).length := by
            have hm' : (portWordAt (Record.tws Cat K r) s).length = Y.length + 1 := by
              show (portWordAt (Cat.plusProgram r.program) s).length = Y.length + 1
              rw [hsY]; simp
            have hc0 : tableCont (Record.tws Cat K r) s (Y.length + 1) 0 = (0 + Y.length) % (Y.length + 1) := hcont 0
            rw [hm', hc0]; exact Nat.mod_lt _ (by omega)
          omega
        · have hee : e' = (z.1, .table l s t) := leaf_unique_of he' hct h1
          subst hee
          simp only [runTgt, List.map_map, List.mem_map, List.mem_range, Function.comp_apply, Prod.mk.injEq,
            true_and] at h2
          obtain ⟨j, -, hj'⟩ := h2
          have : tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length 0 <
              (portWordAt (Record.tws Cat K r) s).length := by
            have hm' : (portWordAt (Record.tws Cat K r) s).length = Y.length + 1 := by
              show (portWordAt (Cat.plusProgram r.program) s).length = Y.length + 1
              rw [hsY]; simp
            have hc0 : tableCont (Record.tws Cat K r) s (Y.length + 1) 0 = (0 + Y.length) % (Y.length + 1) := hcont 0
            rw [hm', hc0]; exact Nat.mod_lt _ (by omega)
          omega

end Plus

section At

variable (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
  (hroot : r.rootNode < r.exprs.length)
  (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
include hinj htr hl hold hwt hcov hroot hwords

/-- **The search finds a public start of the run of a letter**, with a chain from it to the letter: for a letter `x`
of `D⁺` on a run with an auxiliary end, not at the source of a selection or joined to it, the search stopping at `x`,
with more fuel than any list of distinct letters of `D⁺` is long, returns a public start and a chain to `x`. -/
theorem Record.seedWalkAt_spec {x : ℕ × ℕ} (hx : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) x)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0 →
      x ≠ (o, 0) ∧ ∀ φ, ¬ RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 x (o, 0) φ)
    {fuel : ℕ} (hfuel : ∀ l : List (ℕ × ℕ), l.Nodup →
      (∀ v ∈ l, RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) v) → l.length < fuel) :
    ∃ x₀ steps, seedWalk (Record.tws Cat K r) (Record.plusD Cat K r) (stopAt x) fuel = some (x₀, steps) ∧
      Record.StartSeedAt Cat r (Record.plusD Cat K r) x₀ ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀ steps x := by
  obtain ⟨z, path, hz, hnd, hch, hnon, hlast, hzR, hnf⟩ :=
    Record.seedPathD_exists hinj htr hl hold hwt hcov hroot hwords hx haux fun o ls h =>
      ⟨(hsel o ls h).1, Or.inr (hsel o ls h).2⟩
  have hletters : ∀ v ∈ z :: path, RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) v := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hzR
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hc := List.isChain_iff_getElem.mp hch i (by simp; omega)
      simp only [List.getElem_cons_succ] at hc
      rcases hc with ⟨⟨φ, hj⟩, -⟩ | ⟨⟨φ, hj⟩, -⟩
      · exact (runLetter_of_joinsD htr hcov hj).2
      · exact (runLetter_of_joinsD htr hcov hj).1
  have hsil : ∀ v ∈ (z :: path).dropLast, stopAt x v = none := by
    intro v hv
    have hne : v ≠ x := by
      rw [← hlast]
      intro h
      have e := List.dropLast_concat_getLast (List.cons_ne_nil z path)
      rw [← e] at hnd
      rw [h] at hv
      exact (List.nodup_append.mp hnd).2.2 _ hv _ (List.mem_singleton_self _) rfl
    simp [stopAt, hne]
  have hstop : stopAt x ((z :: path).getLast (List.cons_ne_nil z path)) = some [] := by simp [stopAt, hlast]
  have hf : path.length < fuel := by
    have := hfuel _ hnd hletters
    simp at this; omega
  have hsome := seedWalk_complete htr hcov hz hnd hch hnon hzR hnf hsil hstop hf
  obtain ⟨⟨x₀, steps⟩, he⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨h1, h2⟩ := seedWalk_sound (target := x) (fun v tail h => by
    unfold stopAt at h
    by_cases hv : v = x
    · rw [if_pos hv] at h; cases h; exact hv
    · rw [if_neg hv] at h; cases h) he
  exact ⟨x₀, steps, he, h1, h2⟩

end At

end SymPlGH.Paper.Section14Record
