module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShare
public import SymPlGH.Paper.Section14WalkTransportUnique

/-!
# Chains with share steps as walks (Section 14.10, Lemma 14.47; Lemma 14.37)

A chain of letters with share steps is a walk along darts `(x, step, z)`: a step of the flow forwards or backwards
between the letters it joins, or a share step between two letters read unsummed carrying one turn coordinate
(`ChainDart`, `chainDartOK`); the reverse dart runs the step the other way, with the inverse move (`chainDartRev`, `chainDartW`).
Chains and walks correspond with the same moves (`walk_of_letterChainS`, `letterChainS_of_walk`). A step of the flow
never joins a letter to itself when every crossing continues a letter of its source (`flowDart_ne`), so the walks
with share steps carry one move between two letters whenever every letter reached from a letter `e` has at most two
darts to other letters up to darts with the same ends and moves and `e` has at most one (`chainTransportS_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.WalkTransport

/-- **A dart of a chain with share steps**: its letter, its step with its direction, and the letter it reaches. -/
abbrev ChainDart : Type := (ℕ × ℕ) × (Option FlowStep × Bool) × (ℕ × ℕ)

/-- The reverse of a dart. -/
def chainDartRev (d : ChainDart) : ChainDart := (d.2.2, (d.2.1.1, !d.2.1.2), d.1)

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The two letters of a band are at two leaves in order.** -/
theorem compPairs_lt (ws : WordProgram) : ∀ (c : CExpr R.signature) (o : ℕ) (i k : ℕ) (Tl Sr : List (ℕ × ℕ)) (x x' : ℕ × ℕ),
    (compPairs ws c o)[i]? = some (Tl, Sr) → Tl[k]? = some x → Sr[k]? = some x' → x.1 < x'.1
  | .comp f g, o, i, k, Tl, Sr, x, x', hi, hT, hS => by
      simp only [compPairs] at hi
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hT)
          obtain ⟨y', hy', rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hS)
          have := runTgt_range ws f o y hy
          have := runSrc_range ws g _ y' hy'
          omega
      | succ i =>
          rw [List.getElem?_cons_succ] at hi
          by_cases hil : i < (compPairs ws f o).length
          · rw [List.getElem?_append_left hil] at hi
            exact compPairs_lt ws f o i k Tl Sr x x' hi hT hS
          · rw [List.getElem?_append_right (by omega)] at hi
            exact compPairs_lt ws g _ _ k Tl Sr x x' hi hT hS
  | .tensor f g, o, i, k, Tl, Sr, x, x', hi, hT, hS => by
      simp only [compPairs] at hi
      by_cases hil : i < (compPairs ws f o).length
      · rw [List.getElem?_append_left hil] at hi
        exact compPairs_lt ws f o i k Tl Sr x x' hi hT hS
      · rw [List.getElem?_append_right (by omega)] at hi
        exact compPairs_lt ws g _ _ k Tl Sr x x' hi hT hS
  | .occ _, _, _, _, _, _, _, _, hi, _, _ | .read _, _, _, _, _, _, _, _, hi, _, _
  | .select _, _, _, _, _, _, _, _, hi, _, _ | .table _ _ _, _, _, _, _, _, _, _, hi, _, _
  | .identity _, _, _, _, _, _, _, _, hi, _, _ | .cup _, _, _, _, _, _, _, _, hi, _, _
  | .cap _, _, _, _, _, _, _, _, hi, _, _ => by simp [compPairs] at hi

end Generic

section Walks

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d))

/-- **The darts of the chains with share steps**: a step of the flow forwards or backwards between the letters it
joins, or a share step. -/
def chainDartOK : ChainDart → Prop
  | (x, (some st, true), z) => StepJoins ws passes c st x z
  | (x, (some st, false), z) => StepJoins ws passes c st z x
  | (x, (none, _), z) => ShareJoins sm X ws letterCup tabTurns c x z

/-- **The move of a dart**: the move of its step in its direction; a share step moves nothing. -/
def chainDartW : ChainDart → Equiv.Perm ℕ
  | (_, (some st, dir), _) => stepPerm T code act inProgram outP X ws ρ c y st dir
  | (_, (none, _), _) => 1

variable {T sm code act inProgram outP X ws letterCup passes tabTurns ρ c y}

theorem chainDartOK_rev {dt : ChainDart} (h : chainDartOK sm X ws letterCup passes tabTurns c dt) :
    chainDartOK sm X ws letterCup passes tabTurns c (chainDartRev dt) := by
  obtain ⟨x, ⟨_ | st, _ | _⟩, z⟩ := dt
  · obtain ⟨k, h1, h2, h3, h4⟩ := h
    exact ⟨k, h2, h1, h4, h3⟩
  · obtain ⟨k, h1, h2, h3, h4⟩ := h
    exact ⟨k, h2, h1, h4, h3⟩
  · exact h
  · exact h

theorem chainDartW_rev (dt : ChainDart) :
    chainDartW T code act inProgram outP X ws ρ c y (chainDartRev dt) = (chainDartW T code act inProgram outP X ws ρ c y dt)⁻¹ := by
  obtain ⟨x, ⟨_ | st, _ | _⟩, z⟩ := dt <;> simp [chainDartRev, chainDartW, stepPerm]

/-- **A step of the flow joins two different letters**, when every crossing continues a letter of its source. -/
theorem flowDart_ne
    (hcl : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length → passes l s t j →
      tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length)
    {st : FlowStep} {x z : ℕ × ℕ} (h : StepJoins ws passes c st x z) : x ≠ z := by
  intro hxz
  subst hxz
  cases st with
  | band i k =>
      obtain ⟨Tl, Sr, hi, hT, hS⟩ := h
      have := compPairs_lt ws c 0 i k Tl Sr x x hi hT hS
      omega
  | cross o j =>
      obtain ⟨l, s, t, hm, hj, hp, h1, h2⟩ := h
      have := hcl o l s t j hm hj hp
      rw [h1] at h2
      simp only [Prod.mk.injEq] at h2
      omega
  | read o =>
      obtain ⟨-, h1, h2⟩ := h
      rw [h1] at h2
      simp at h2

theorem chainDartW_loop
    (hcl : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length → passes l s t j →
      tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length)
    {dt : ChainDart} (h : chainDartOK sm X ws letterCup passes tabTurns c dt) (hl : dt.1 = dt.2.2) :
    chainDartW T code act inProgram outP X ws ρ c y dt = 1 := by
  obtain ⟨x, ⟨_ | st, _ | _⟩, z⟩ := dt
  · rfl
  · rfl
  · exact absurd hl.symm (flowDart_ne hcl h)
  · exact absurd hl (flowDart_ne hcl h)

/-- **A chain with share steps is a walk** along its darts, with the same moves. -/
theorem walk_of_letterChainS : ∀ (steps : List (Option FlowStep × Bool)) (x z : ℕ × ℕ),
    LetterChainS sm X ws letterCup passes tabTurns c x steps z →
    ∃ Ld : List ChainDart, IsWalk (chainDartOK sm X ws letterCup passes tabTurns c) Prod.fst (fun dt => dt.2.2) x Ld z ∧
      Ld.map (fun dt => dt.2.1) = steps
  | [], x, z, h => ⟨[], h, rfl⟩
  | (some st, true) :: rest, x, z, h => by
      obtain ⟨u, hs, hr⟩ := h
      obtain ⟨Ld, hw, hm⟩ := walk_of_letterChainS rest u z hr
      exact ⟨(x, (some st, true), u) :: Ld, ⟨hs, rfl, hw⟩, by simp [hm]⟩
  | (some st, false) :: rest, x, z, h => by
      obtain ⟨u, hs, hr⟩ := h
      obtain ⟨Ld, hw, hm⟩ := walk_of_letterChainS rest u z hr
      exact ⟨(x, (some st, false), u) :: Ld, ⟨hs, rfl, hw⟩, by simp [hm]⟩
  | (none, b) :: rest, x, z, h => by
      obtain ⟨u, hs, hr⟩ := h
      obtain ⟨Ld, hw, hm⟩ := walk_of_letterChainS rest u z hr
      exact ⟨(x, (none, b), u) :: Ld, ⟨hs, rfl, hw⟩, by simp [hm]⟩

/-- **A walk is a chain with share steps** along its steps. -/
theorem letterChainS_of_walk : ∀ (Ld : List ChainDart) (x z : ℕ × ℕ),
    IsWalk (chainDartOK sm X ws letterCup passes tabTurns c) Prod.fst (fun dt => dt.2.2) x Ld z →
    LetterChainS sm X ws letterCup passes tabTurns c x (Ld.map fun dt => dt.2.1) z
  | [], x, z, h => h
  | (x₀, (some st, true), u) :: Ld, x, z, h => by
      obtain ⟨hs, rfl, hw⟩ := h
      exact ⟨u, hs, letterChainS_of_walk Ld u z hw⟩
  | (x₀, (some st, false), u) :: Ld, x, z, h => by
      obtain ⟨hs, rfl, hw⟩ := h
      exact ⟨u, hs, letterChainS_of_walk Ld u z hw⟩
  | (x₀, (none, b), u) :: Ld, x, z, h => by
      obtain ⟨hs, rfl, hw⟩ := h
      exact ⟨u, hs, letterChainS_of_walk Ld u z hw⟩

/-- **The move along a walk is the move along its steps.** -/
theorem walkTrans_chainDartW : ∀ Ld : List ChainDart,
    walkTrans (chainDartW T code act inProgram outP X ws ρ c y) Ld =
      chainTransportS T code act inProgram outP X ws ρ c y (Ld.map fun dt => dt.2.1)
  | [] => rfl
  | (x₀, (some st, dir), u) :: Ld => by
      simp only [walkTrans, List.map_cons, chainTransportS, walkTrans_chainDartW Ld, chainDartW]
  | (x₀, (none, b), u) :: Ld => by
      simp only [walkTrans, List.map_cons, chainTransportS, walkTrans_chainDartW Ld, chainDartW, mul_one]

/-- **Chains with share steps between two letters carry one move** (Lemma 14.47; Lemma 14.37): when every
crossing continues a letter of its source, every letter reached from a letter `e` has at most two darts to other
letters up to darts with the same ends and moves, and `e` has at most one, two chains with share steps from a letter
reached from `e` to a letter `z` have the same move. -/
theorem chainTransportS_eq
    (hcl : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length → passes l s t j →
      tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length) (e : ℕ × ℕ)
    (hdeg : ∀ (v : ℕ × ℕ) (P : List ChainDart),
      IsWalk (chainDartOK sm X ws letterCup passes tabTurns c) Prod.fst (fun dt => dt.2.2) e P v → ∀ d₁ d₂ d₃,
      chainDartOK sm X ws letterCup passes tabTurns c d₁ → chainDartOK sm X ws letterCup passes tabTurns c d₂ →
      chainDartOK sm X ws letterCup passes tabTurns c d₃ → d₁.1 = v → d₂.1 = v → d₃.1 = v → d₁.2.2 ≠ v → d₂.2.2 ≠ v →
      d₃.2.2 ≠ v →
        Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₁ d₂ ∨
        Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₁ d₃ ∨
        Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₂ d₃)
    (hbase : ∀ d₁ d₂, chainDartOK sm X ws letterCup passes tabTurns c d₁ → chainDartOK sm X ws letterCup passes tabTurns c d₂ →
      d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
        Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₁ d₂)
    {x z : ℕ × ℕ} {s₀ : List (Option FlowStep × Bool)}
    (hx : LetterChainS sm X ws letterCup passes tabTurns c e s₀ x) {s s' : List (Option FlowStep × Bool)}
    (hs : LetterChainS sm X ws letterCup passes tabTurns c x s z)
    (hs' : LetterChainS sm X ws letterCup passes tabTurns c x s' z) :
    chainTransportS T code act inProgram outP X ws ρ c y s = chainTransportS T code act inProgram outP X ws ρ c y s' := by
  obtain ⟨L₀, hL₀, -⟩ := walk_of_letterChainS s₀ e x hx
  obtain ⟨L₁, hL₁, rfl⟩ := walk_of_letterChainS s x z hs
  obtain ⟨L₂, hL₂, rfl⟩ := walk_of_letterChainS s' x z hs'
  rw [← walkTrans_chainDartW, ← walkTrans_chainDartW]
  exact walkTrans_eq (rev := chainDartRev) (fun _ h => chainDartOK_rev h) (fun _ => rfl) (fun _ => rfl) chainDartW_rev
    (fun _ h hl => chainDartW_loop hcl h hl) e hdeg hbase hL₀ hL₁ hL₂

end Walks

end SymPlGH.Paper.Section14Record
