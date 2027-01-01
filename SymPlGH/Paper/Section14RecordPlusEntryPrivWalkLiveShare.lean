module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCaps
public import SymPlGH.Paper.Section14RecordPlusEntryPublicPlusChains
public import SymPlGH.Paper.Section14RecordPlusEntryValuesAssembly

/-!
# Chains of letters sharing turn slots (Section 14.10, Lemmas 14.46 and 14.47;
Lemma 14.37)

Two letters of an expression carrying one turn coordinate, both read unsummed, carry one position at a witnessed
reading:
the turn slot of the coordinate. So a chain of letters may pass from one to the other by a **share** step, which moves
nothing (`ShareJoins`). The chains of letters with share steps (`LetterChainS`) are the chains of letters of the flow
(`LetterChainOK`, its steps embedded by `embedSteps`) together with these steps; their moves (`chainTransportS`), their
turn tuple (`flowTurnsS`) and the families of them reaching every turn coordinate from a text variable (`ChainsOKS`)
are those of the flow, the share steps moving nothing.

At a witnessed reading the masked positions are positions at every unsummed letter of every leaf (`LeafSome`,
`exists_witFactsS`, `witFacts_rootS`), so the position moves along every chain with share steps (`chain_someS`), and
along a family of such chains with unsummed starts the turn tuple of a witnessed reading is the turn tuple of the
chains (`flowTurnsS_eq_of_posWitSm`): the oracle names the forced turn slots when it reads the flow of the chains
(`turnsForced_of_posWitS`). A turn tuple at the values of the oracle is the turn tuple of a family of such chains when
every turn coordinate is reached by one following its value (`eq_flowTurnsS_of_coords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Chains with share steps -/

section Chains

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **A letter read unsummed at a leaf**: a letter of the target or of the source of a leaf whose letter is not
summed. -/
def RunLetterU (c : CExpr R₀.signature) (x : ℕ × ℕ) : Prop :=
  (∃ e ∈ leavesFrom c 0, ∃ k, ∃ hk : k < (outLettersC X ws e.2).length,
      ((runTgt ws e.2 e.1).getD k letDflt).1 = x ∧ sm ((outLettersC X ws e.2)[k]'hk) = false) ∨
    ∃ e ∈ leavesFrom c 0, ∃ k, ∃ hk : k < (inLettersC X ws e.2).length,
      ((runSrc ws e.2 e.1).getD k letDflt).1 = x ∧ sm ((inLettersC X ws e.2)[k]'hk) = false

/-- **A share step**: two letters read unsummed carrying one turn coordinate. -/
def ShareJoins (c : CExpr R₀.signature) (x x' : ℕ × ℕ) : Prop :=
  ∃ k, (x, k) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧ (x', k) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧
    RunLetterU sm X ws c x ∧ RunLetterU sm X ws c x'

/-- **A chain of letters with share steps** from `x` to `x'`: its steps of the flow (`some`), each forwards or
backwards, and its share steps (`none`). -/
def LetterChainS (c : CExpr R₀.signature) : ℕ × ℕ → List (Option FlowStep × Bool) → ℕ × ℕ → Prop
  | x, [], x' => x = x'
  | x, (some st, true) :: rest, x' => ∃ z, StepJoins ws passes c st x z ∧ LetterChainS c z rest x'
  | x, (some st, false) :: rest, x' => ∃ z, StepJoins ws passes c st z x ∧ LetterChainS c z rest x'
  | x, (none, _) :: rest, x' => ∃ z, ShareJoins sm X ws letterCup tabTurns c x z ∧ LetterChainS c z rest x'

/-- **The move along a chain with share steps**: the moves of its steps of the flow, the share steps moving nothing. -/
def chainTransportS (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) : List (Option FlowStep × Bool) → Equiv.Perm ℕ
  | [] => 1
  | (some st, dir) :: rest => chainTransportS ρ c y rest * stepPerm T code act inProgram outP X ws ρ c y st dir
  | (none, _) :: rest => chainTransportS ρ c y rest

/-- **The turn tuple of a family of chains with share steps.** -/
def flowTurnsS (ρ : H) (c : CExpr R₀.signature) (Ch : ℕ → ℕ × List (Option FlowStep × Bool)) (y : List (Fin d)) :
    List (Fin d) :=
  if hd : 0 < d then
    (List.range (nTurns X ws letterCup c)).map fun k =>
      ⟨chainTransportS T code act inProgram outP X ws ρ c y (Ch k).2 (slotVal y (Ch k).1) % d, Nat.mod_lt _ hd⟩
  else []

/-- **A family of chains with share steps of the turn coordinates.** -/
def ChainsOKS (c : CExpr R₀.signature) (Ch : ℕ → ℕ × List (Option FlowStep × Bool)) : Prop :=
  ∀ k < nTurns X ws letterCup c, ∃ x₀ x₁, (x₀, (Ch k).1) ∈ varLetters c 0 0 ∧
    LetterChainS sm X ws letterCup passes tabTurns c x₀ (Ch k).2 x₁ ∧ (x₁, k) ∈ turnLetters X ws letterCup tabTurns c
        0 0

/-- **The starts of a family of chains with share steps are read unsummed.** -/
def StartsUnsummedS (c : CExpr R₀.signature) (Ch : ℕ → ℕ × List (Option FlowStep × Bool)) : Prop :=
  ∀ k < nTurns X ws letterCup c, ∀ x, (x, (Ch k).1) ∈ varLetters c 0 0 → TgtUnsummed sm X ws c 0 x

/-- **The steps of a chain of the flow as steps of a chain with share steps.** -/
def embedSteps (s : List (FlowStep × Bool)) : List (Option FlowStep × Bool) := s.map fun p => (some p.1, p.2)

theorem letterChainS_embed (c : CExpr R₀.signature) :
    ∀ (s : List (FlowStep × Bool)) (x x' : ℕ × ℕ), LetterChainOK ws passes c x s x' →
      LetterChainS sm X ws letterCup passes tabTurns c x (embedSteps s) x'
  | [], _, _, h => h
  | (st, true) :: rest, x, x', h => by
      obtain ⟨z, h1, h2⟩ := h
      exact ⟨z, h1, letterChainS_embed c rest z x' h2⟩
  | (st, false) :: rest, x, x', h => by
      obtain ⟨z, h1, h2⟩ := h
      exact ⟨z, h1, letterChainS_embed c rest z x' h2⟩

theorem chainTransportS_embed (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) :
    ∀ s : List (FlowStep × Bool), chainTransportS T code act inProgram outP X ws ρ c y (embedSteps s) =
      chainTransport T code act inProgram outP X ws ρ c y s
  | [] => rfl
  | (st, dir) :: rest => by
      have ih := chainTransportS_embed ρ c y rest
      simp only [embedSteps, List.map_cons] at ih ⊢
      simp only [chainTransportS, chainTransport, ih]

theorem letterChainS_append (c : CExpr R₀.signature) :
    ∀ (s₁ s₂ : List (Option FlowStep × Bool)) (x y z : ℕ × ℕ),
      LetterChainS sm X ws letterCup passes tabTurns c x s₁ y → LetterChainS sm X ws letterCup passes tabTurns c y s₂
          z →
      LetterChainS sm X ws letterCup passes tabTurns c x (s₁ ++ s₂) z
  | [], s₂, x, y, z, h, h' => by
      have e : x = y := h
      subst e
      exact h'
  | (some st, true) :: s₁, s₂, x, y, z, h, h' => by
      obtain ⟨w, hw, hr⟩ := h
      exact ⟨w, hw, letterChainS_append c s₁ s₂ w y z hr h'⟩
  | (some st, false) :: s₁, s₂, x, y, z, h, h' => by
      obtain ⟨w, hw, hr⟩ := h
      exact ⟨w, hw, letterChainS_append c s₁ s₂ w y z hr h'⟩
  | (none, b) :: s₁, s₂, x, y, z, h, h' => by
      obtain ⟨w, hw, hr⟩ := h
      exact ⟨w, hw, letterChainS_append c s₁ s₂ w y z hr h'⟩

theorem chainTransportS_append (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) :
    ∀ (s₁ s₂ : List (Option FlowStep × Bool)), chainTransportS T code act inProgram outP X ws ρ c y (s₁ ++ s₂) =
      chainTransportS T code act inProgram outP X ws ρ c y s₂ * chainTransportS T code act inProgram outP X ws ρ c y s₁
  | [], s₂ => by simp [chainTransportS]
  | (some st, dir) :: s₁, s₂ => by
      simp only [List.cons_append, chainTransportS, chainTransportS_append ρ c y s₁ s₂, mul_assoc]
  | (none, b) :: s₁, s₂ => by
      simp only [List.cons_append, chainTransportS, chainTransportS_append ρ c y s₁ s₂]

end Chains

section Share

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {occVal : ℕ → Fin d}

variable (sm X ws) in
/-- **The masked positions are positions at the unsummed letters of the leaves** of an expression whose first leaf
is `o`. -/
def LeafSome (V : ℕ × ℕ → Option ℕ) (c : CExpr R₀.signature) (o : ℕ) : Prop :=
  ∀ e ∈ leavesFrom c o,
    (∀ k (hk : k < (outLettersC X ws e.2).length), sm ((outLettersC X ws e.2)[k]'hk) = false →
      (V ((runTgt ws e.2 e.1).getD k letDflt).1).isSome) ∧
    ∀ k (hk : k < (inLettersC X ws e.2).length), sm ((inLettersC X ws e.2)[k]'hk) = false →
      (V ((runSrc ws e.2 e.1).getD k letDflt).1).isSome

theorem leafSome_append {f g c : CExpr R₀.signature} {o : ℕ} {V : ℕ × ℕ → Option ℕ}
    (hc : leavesFrom c o = leavesFrom f o ++ leavesFrom g (o + leafCount f))
    (hf : LeafSome sm X ws V f o) (hg : LeafSome sm X ws V g (o + leafCount f)) : LeafSome sm X ws V c o := by
  intro e he
  rw [hc] at he
  rcases List.mem_append.mp he with he | he
  · exact hf e he
  · exact hg e he

theorem leafSome_leaf {c : CExpr R₀.signature} (hc : IsLeafC c) {o : ℕ} {σ σ' : TSel R₀.readerCount}
    {V : ℕ × ℕ → Option ℕ}
    (E1 : ∀ k (hk : k < (outLettersC X ws c).length),
      V ((runTgt ws c o).getD k letDflt).1 = maskS sm ((outLettersC X ws c)[k]'hk) (σ'.pos k))
    (E2 : ∀ k (hk : k < (inLettersC X ws c).length),
      V ((runSrc ws c o).getD k letDflt).1 = maskS sm ((inLettersC X ws c)[k]'hk) (σ.pos k)) :
    LeafSome sm X ws V c o := by
  intro e he
  rw [leavesFrom_leafC hc, List.mem_singleton] at he
  subst he
  refine ⟨fun k hk hs => ?_, fun k hk hs => ?_⟩
  · rw [E1 k hk]
    simp [maskS, hs]
  · rw [E2 k hk]
    simp [maskS, hs]

theorem leafSome_cap_summed (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a)) {o : ℕ}
    (q : ℕ × Bool) (hsum : ∀ a ∈ portWordAt ws q, sm (X.letterOf a) = true) (V : ℕ × ℕ → Option ℕ) :
    LeafSome sm X ws V (CExpr.cap (S := R₀.signature) q) o := by
  intro e he
  simp only [leavesFrom, List.mem_singleton] at he
  subst he
  refine ⟨fun k hk _ => by simp [outLettersC] at hk, fun k hk hs => ?_⟩
  rw [sm_inLetters_cap hsmD q hsum _ (List.getElem_mem hk)] at hs
  exact absurd hs (by decide)

/-- **A witnessed reading has masked positions at the letters, positions at its unsummed letters** (as
`exists_witFactsSm`). -/
theorem exists_witFactsS (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (y t : List (Fin d)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb o : ℕ) (σ σ' : TSel R₀.readerCount),
    LetTyped X ws c → TablesPassL X ws letterCup tabC tabF passes tabTurns c → CapsReadSm sm X ws letterCup c →
    CrossMask sm X ws passes c →
    WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ σ' →
    ∃ v : ℕ × ℕ → Option ℕ, ∀ V : ℕ × ℕ → Option ℕ, (∀ x, o ≤ x.1 → x.1 < o + leafCount c → V x = v x) →
      WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ c vb tb o y t σ σ' V ∧
        LeafSome sm X ws V c o
  | .comp f g, ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨μ, -, hf, hg⟩ := witHyps_comp ρ f g vb tb y t σ σ' h
      obtain ⟨vf, Hf⟩ := exists_witFactsS hsmD y t f ρ vb tb o σ μ htyp.1 hP.1 hC.1 hX.1 hf
      obtain ⟨vg, Hg⟩ := exists_witFactsS hsmD y t g ρ _ _ (o + leafCount f) μ σ' htyp.2.1 hP.2 hC.2 hX.2
        (hg htyp.2.2)
      refine ⟨fun x => if x.1 < o + leafCount f then vf x else vg x, fun V hV => ?_⟩
      have lc : leafCount (CExpr.comp f g) = leafCount f + leafCount g := rfl
      have hf' := Hf V fun x h1 h2 => by
        rw [hV x h1 (by rw [lc]; omega)]
        exact if_pos h2
      have hg' := Hg V fun x h1 h2 => by
        rw [hV x (by omega) (by rw [lc]; omega)]
        exact if_neg (by omega)
      exact ⟨witFacts_comp ρ f g vb tb o y t σ μ σ' V htyp.2.2 hf'.1 hg'.1, leafSome_append rfl hf'.2 hg'.2⟩
  | .tensor f g, ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨hl, hf, hg⟩ := witHyps_tensor ρ f g vb tb y t σ σ' h
      obtain ⟨vf, Hf⟩ := exists_witFactsS hsmD y t f _ vb tb o _ _ htyp.1 hP.1 hC.1 hX.1 hf
      obtain ⟨vg, Hg⟩ := exists_witFactsS hsmD y t g ρ _ _ (o + leafCount f) _ _ htyp.2 hP.2 hC.2 hX.2 hg
      refine ⟨fun x => if x.1 < o + leafCount f then vf x else vg x, fun V hV => ?_⟩
      have lc : leafCount (CExpr.tensor f g) = leafCount f + leafCount g := rfl
      have hf' := Hf V fun x h1 h2 => by
        rw [hV x h1 (by rw [lc]; omega)]
        exact if_pos h2
      have hg' := Hg V fun x h1 h2 => by
        rw [hV x (by omega) (by rw [lc]; omega)]
        exact if_neg (by omega)
      exact ⟨witFacts_tensor ρ f g vb tb o y t σ σ' V hl hf'.1 hg'.1, leafSome_append rfl hf'.2 hg'.2⟩
  | .occ k₀, ρ, vb, tb, o, σ, σ', _, _, _, hX, h => by
      have hc : IsLeafC (CExpr.occ (S := R₀.signature) k₀) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      obtain ⟨-, hA⟩ := witHyps_leaf hc h
      obtain ⟨v, E⟩ := eqs_shift (sm := sm) (CExpr.occ (S := R₀.signature) k₀) o _ σ σ' rfl rfl rfl
      exact ⟨v, fun V hV => ⟨witFacts_of_eqs hc trivial trivial hA hX V (E V hV).1 (E V hV).2, leafSome_leaf hc (E V
          hV).1 (E V hV).2⟩⟩
  | .read a, ρ, vb, tb, o, σ, σ', _, _, _, hX, h => by
      have hc : IsLeafC (CExpr.read (S := R₀.signature) a) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      obtain ⟨hF, hA⟩ := witHyps_leaf hc h
      obtain ⟨v, E⟩ := eqs_shift (sm := sm) (CExpr.read (S := R₀.signature) a) o 1 σ σ' rfl rfl rfl
      exact ⟨v, fun V hV => ⟨witFacts_of_eqs hc (leafFacts_read ρ a vb tb y t σ hF) trivial hA hX V (E V hV).1
        (E V hV).2, leafSome_leaf hc (E V hV).1 (E V hV).2⟩⟩
  | .select ls, ρ, vb, tb, o, σ, σ', _, _, _, hX, h => by
      have hc : IsLeafC (CExpr.select (S := R₀.signature) ls) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      obtain ⟨hF, hA⟩ := witHyps_leaf hc h
      obtain ⟨v, E⟩ := eqs_shift (sm := sm) (CExpr.select (S := R₀.signature) ls) o ls.length σ σ' rfl rfl rfl
      exact ⟨v, fun V hV => ⟨witFacts_of_eqs hc (leafFacts_select ρ ls vb tb y t σ hF)
        (selIn_of_hyps ρ ls vb tb y t σ hF) hA hX V (E V hV).1 (E V hV).2, leafSome_leaf hc (E V hV).1 (E V hV).2⟩⟩
  | .table l s t', ρ, vb, tb, o, σ, σ', _, hP, _, hX, h => by
      have hc : IsLeafC (CExpr.table (S := R₀.signature) l s t') := ⟨fun _ _ h => (by cases h), fun _ _ h => (by
          cases h)⟩
      obtain ⟨hF, hA⟩ := witHyps_leaf hc h
      obtain ⟨v, E⟩ := eqs_shift (sm := sm) (CExpr.table (S := R₀.signature) l s t') o (portWordAt ws s).length σ σ'
        rfl (by simp [runTgt, outLettersC]) (by simp [inLettersC])
      exact ⟨v, fun V hV => ⟨witFacts_of_eqs hc (leafFacts_table ρ l s t' hP vb tb y t σ hF) trivial hA hX V
        (E V hV).1 (E V hV).2, leafSome_leaf hc (E V hV).1 (E V hV).2⟩⟩
  | .identity q, ρ, vb, tb, o, σ, σ', _, _, _, hX, h => by
      have hc : IsLeafC (CExpr.identity (S := R₀.signature) q) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      obtain ⟨-, hA⟩ := witHyps_leaf hc h
      obtain ⟨v, E⟩ := eqs_identity ρ q vb tb o y t σ σ' (hA rfl)
      exact ⟨v, fun V hV => ⟨witFacts_of_eqs hc trivial trivial hA hX V (E V hV).1 (E V hV).2, leafSome_leaf hc (E V
          hV).1 (E V hV).2⟩⟩
  | .cup q, ρ, vb, tb, o, σ, σ', _, _, _, hX, h => by
      have hc : IsLeafC (CExpr.cup (S := R₀.signature) q) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      obtain ⟨hF, hA⟩ := witHyps_leaf hc h
      have hLF := leafFacts_cup (passes := passes) (tabTurns := tabTurns) ρ q vb tb y t σ hF
      obtain ⟨v, E⟩ := eqs_cup hsmD ρ q vb tb o y t σ σ' hLF (hA rfl)
      exact ⟨v, fun V hV => ⟨witFacts_of_eqs hc hLF trivial hA hX V (E V hV).1 (E V hV).2, leafSome_leaf hc (E V hV).1
          (E V hV).2⟩⟩
  | .cap q, ρ, vb, tb, o, σ, σ', _, _, hC, hX, h => by
      have hc : IsLeafC (CExpr.cap (S := R₀.signature) q) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      obtain ⟨hF, hA⟩ := witHyps_leaf hc h
      by_cases hr : portWordAt ws q ≠ [] → turnCoords X letterCup ws (.cap q) ≠ []
      · have hLF := leafFacts_cap (passes := passes) (tabTurns := tabTurns) ρ q vb tb y t σ hr hF
        obtain ⟨v, E⟩ := eqs_cap (σ' := σ') hsmD ρ q vb tb o y t σ hLF
        exact ⟨v, fun V hV => ⟨witFacts_of_eqs hc hLF trivial hA hX V (E V hV).1 (E V hV).2, leafSome_leaf hc (E V
            hV).1 (E V hV).2⟩⟩
      · have hne : portWordAt ws q ≠ [] := fun e => hr fun h' => absurd e h'
        have hsum := (hC hne).resolve_left fun h0 => hr fun _ => h0
        refine ⟨fun _ => none, fun V hV => ⟨witFacts_cap_summed hsmD q hsum V fun x hx => ?_,
          leafSome_cap_summed hsmD q hsum V⟩⟩
        exact hV x (le_of_eq hx.symm) (by show x.1 < o + 1; omega)



/-- **A closed witnessed expression has masked positions at its letters, positions at its unsummed letters.** -/
theorem witFacts_rootS (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c)
    (hC : CapsReadSm sm X ws letterCup c) (hX : CrossMask sm X ws passes c) (hin : inLettersC X ws c = []) (ρ : H)
    (y t : List (Fin d)) (hy : ReadsRange c y) (ht : t.length = nTurns X ws letterCup c)
    (hw : PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] []) :
    ∃ v : ℕ × ℕ → Option ℕ, WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ c 0 0 0 y t [] [] v ∧
      LeafSome sm X ws v c 0 := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun hd => by
    subst hd
    exact (code 1).elim0
  have hyl : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, ← hy.1, List.take_length]
  have htl : (t.drop 0).take (nTurns X ws letterCup c) = t := by rw [List.drop_zero, ← ht, List.take_length]
  have hH : WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      (fun i => y.getD i ⟨0, hd⟩) ρ c 0 0 y t [] [] := by
    refine ⟨by rw [hin]; rfl, by rw [hy.1]; omega, fun i a hi => ?_, fun i hi => ?_, by
      rw [ht]; exact le_of_eq (Nat.zero_add _), ?_⟩
    · have := hy.2 i a hi
      simpa [slotVal] using this
    · have hil : i < y.length := by
        rw [hy.1]
        exact (List.getElem?_eq_some_iff.mp hi).1
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    · rw [hyl, htl]
      exact hw
  obtain ⟨v, H⟩ := exists_witFactsS hsmD y t c ρ 0 0 0 [] [] htyp hP hC hX hH
  exact ⟨v, H v fun _ _ _ => rfl⟩

/-- **A letter read unsummed has a position.** -/
theorem isSome_of_runLetterU {c : CExpr R₀.signature} {V : ℕ × ℕ → Option ℕ} (hS : LeafSome sm X ws V c 0)
    {x : ℕ × ℕ} (hx : RunLetterU sm X ws c x) : (V x).isSome := by
  rcases hx with ⟨e, he, k, hk, rfl, hs⟩ | ⟨e, he, k, hk, rfl, hs⟩
  · exact (hS e he).1 k hk hs
  · exact (hS e he).2 k hk hs

/-- **The masked position moves along a chain with share steps.** -/
theorem chain_someS (ρ : H) (c : CExpr R₀.signature) (y t : List (Fin d)) (V : ℕ × ℕ → Option ℕ)
    (hS : ∀ st x x', StepJoins ws passes c st x x' →
      V x' = (V x).map (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st)))
    (hturn : ∀ x k m, (x, k) ∈ turnLetters X ws letterCup tabTurns c 0 0 → V x = some m → m = slotVal t k)
    (hL : LeafSome sm X ws V c 0) :
    ∀ (steps : List (Option FlowStep × Bool)) (x x' : ℕ × ℕ) (n : ℕ),
      LetterChainS sm X ws letterCup passes tabTurns c x steps x' →
      V x = some n → V x' = some (chainTransportS T code act inProgram outP X ws ρ c y steps n)
  | [], x, x', n, hc, hv => by
      have e : x = x' := hc
      subst e
      exact hv
  | (some st, true) :: rest, x, x', n, hc, hv => by
      obtain ⟨z, hs, hr⟩ := hc
      have hz : V z = some (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st) n) := by
        rw [hS st x z hs, hv]
        rfl
      exact chain_someS ρ c y t V hS hturn hL rest z x' _ hr hz
  | (some st, false) :: rest, x, x', n, hc, hv => by
      obtain ⟨z, hs, hr⟩ := hc
      have e := hS st z x hs
      rw [hv] at e
      cases hz : V z with
      | none =>
          rw [hz] at e
          simp at e
      | some m =>
          rw [hz] at e
          have em : m = (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st))⁻¹ n := by
            have e' : n = movesPerm (stepMoves T code act inProgram outP X ws ρ c y st) m := Option.some.inj e
            rw [e']
            exact (Equiv.symm_apply_apply _ _).symm
          rw [em] at hz
          exact chain_someS ρ c y t V hS hturn hL rest z x' _ hr hz
  | (none, b) :: rest, x, x', n, hc, hv => by
      obtain ⟨z, ⟨k, hxk, hzk, -, hzu⟩, hr⟩ := hc
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (isSome_of_runLetterU hL hzu)
      have h1 := hturn x k n hxk hv
      have h2 := hturn z k m hzk hm
      have hz : V z = some n := by rw [hm, h2, h1]
      exact chain_someS ρ c y t V hS hturn hL rest z x' _ hr hz

/-- **The turn tuple read along chains with share steps by a masked assignment.** -/
theorem flowTurnsS_eq_of_vals (ρ : H) (c : CExpr R₀.signature) (Ch : ℕ → ℕ × List (Option FlowStep × Bool))
    (hCh : ChainsOKS sm X ws letterCup passes tabTurns c Ch) (y t : List (Fin d))
    (ht : t.length = nTurns X ws letterCup c) (V : ℕ × ℕ → Option ℕ)
    (hS : ∀ st x x', StepJoins ws passes c st x x' →
      V x' = (V x).map (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st)))
    (hvar : ∀ k < nTurns X ws letterCup c, ∀ x, (x, (Ch k).1) ∈ varLetters c 0 0 → V x = some (slotVal y (Ch k).1))
    (hturn : ∀ x k m, (x, k) ∈ turnLetters X ws letterCup tabTurns c 0 0 → V x = some m → m = slotVal t k)
    (hL : LeafSome sm X ws V c 0) :
    flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y = t := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rcases t with _ | ⟨a, _⟩
    · simp [flowTurnsS]
    · exact a.elim0
  simp only [flowTurnsS, hd, ↓reduceDIte]
  refine List.ext_get (by rw [List.length_map, List.length_range, ht]) fun k h₁ h₂ => Fin.ext ?_
  have hk : k < nTurns X ws letterCup c := by simpa using h₁
  obtain ⟨x₀, x₁, h0, hc, h1⟩ := hCh k hk
  have hv1 := chain_someS ρ c y t V hS hturn hL (Ch k).2 x₀ x₁ _ hc (hvar k hk x₀ h0)
  have e := hturn x₁ k _ h1 hv1
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  rw [e]
  have hv : slotVal t k = (t[k]).val := by simp [slotVal, List.getElem?_eq_getElem h₂]
  rw [hv]
  exact Nat.mod_eq_of_lt (t[k]).isLt

/-- **The turn tuple of a witnessed reading along chains with share steps** (as `flowTurnsC_eq_of_posWitSm`). -/
theorem flowTurnsS_eq_of_posWitSm (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c)
    (hC : CapsReadSm sm X ws letterCup c) (hX : CrossMask sm X ws passes c) (hin : inLettersC X ws c = []) (ρ : H)
    (Ch : ℕ → ℕ × List (Option FlowStep × Bool)) (hCh : ChainsOKS sm X ws letterCup passes tabTurns c Ch)
    (hvar : StartsUnsummedS sm X ws letterCup c Ch)
    (y t : List (Fin d)) (hy : ReadsRange c y) (ht : t.length = nTurns X ws letterCup c)
    (hw : PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] []) :
    flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y = t := by
  obtain ⟨v, H, hL⟩ := witFacts_rootS hsmD c htyp hP hC hX hin ρ y t hy ht hw
  exact flowTurnsS_eq_of_vals ρ c Ch hCh y t ht v (witFacts_step H)
    (fun k hk x h0 => H.2.2.2.2.2.1 x _ h0 (hvar k hk x h0)) H.2.2.2.2.2.2 hL

end Share

section Live

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} {inProgram outP : CExpr R₀.signature → H}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **The oracle names the forced turn slots when it reads the flow of chains with share steps** (Lemmas 14.46 and
14.47; the field `hlive` of the root data): as `turnsForced_of_posWitSm`, along a family
of
chains with share steps whose starts are read unsummed. -/
theorem turnsForced_of_posWitS
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hact1 : ∀ t, act t 1 = 1)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w))))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htabV : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
      (τ : List (Fin d)) (tu : TSel R₀.readerCount),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 → ¬ tabC l s t ρ τ tu →
      T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) tu.pos = 0)
    (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    {c : CExpr R₀.signature} {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    (hwc : ∀ p ∈ wordCoords ws X (turnCoords X letterCup ws) c, p < Expr.arity e)
    (htyp : LetTyped X ws c) (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c)
    (hC : CapsReadSm sm X ws letterCup c) (hX : CrossMask sm X ws passes c) (hin : inLettersC X ws c = [])
    (Ch : ℕ → ℕ × List (Option FlowStep × Bool)) (hCh : ChainsOKS sm X ws letterCup passes tabTurns c Ch)
    (hvar : StartsUnsummedS sm X ws letterCup c Ch) (y : List (Fin d))
    (hrT : ∀ a, RT.readerCount a ≤ d) (AO : SelAlg RT) (O : ℕ → AO.Sel)
    (hO : oracleTurns hrT AO O c 0 = flowTurnsS T code act inProgram outP X ws letterCup 1 c Ch y) :
    ∀ ℓ : Expr.Labels RT.Perms R₀.readerCount e,
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount 1 e ℓ →
      Agrees code hr e ℓ ps y →
      Expr.readRoot RT.comul RT.root RT.reading
        (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution RT A) R₀.readerCount
          (T.liftedReader R₀.readerCount hreaders) 1 e ℓ) ≠ 0 →
      Agrees code hr e ℓ (wordCoords ws X (turnCoords X letterCup ws) c) (oracleTurns hrT AO O c 0) := by
  intro ℓ hc hy hne
  obtain ⟨t, hw⟩ := exists_agrees_of_lt code hr e ℓ _ hwc
  have ht : t.length = nTurns X ws letterCup c := (List.Forall₂.length_eq hw).symm
  have hpw := posWit_of_liftRecord I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV h 1 ℓ y t hc hy hw hne
  have hf := flowTurnsS_eq_of_posWitSm hsmD c htyp hP hC hX hin 1 Ch hCh hvar y t
    (readsRange_of_agrees code hr X ws h ℓ y hy) ht hpw
  rw [hO, hf]
  exact hw

end Live

/-! ## Chains with share steps at the values of the oracle -/

section GenericS

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {sm : Fin R₀.letters → Bool}

/-- **The turn tuple of chains with share steps following the values is at the values** (Lemma 14.47): when at
every turn
coordinate `m` the chain `(Ch m).2` starts at the variable `sv m` of the start reader `xs` of the coordinate, whose slot
`is` the text tuple names, and its transport follows `V m` from a typed letter of the sort of `xs`, the turn tuple of
    the
chains is at the values `V`. -/
theorem turnValuesAt_flowTurnsS (hr : ∀ a, RT.readerCount a ≤ d) {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ}
    {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} (hlit : ∀ m, lit m = none) (ρ : H)
    (c : CExpr R₀.signature) (hwc : wc.length = nTurns X ws letterCup c) (Ch : ℕ → ℕ × List (Option FlowStep × Bool))
    (y : List (Fin d))
    (h : ∀ m < wc.length, ∃ (xs a a' : Fin RT.letters) (is : Fin (RT.readerCount xs)),
      kind (ps.getD (sv m) 0) = .reader xs ∧ (y[sv m]?).map Fin.val = some is.val ∧ (Ch m).1 = sv m ∧
        RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransportS T code act inProgram outP X ws ρ c y (Ch m).2) (V m) a a') :
    TurnValuesAt (fun _ => True) kind wc ps sv V lit y (flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y) := by
  by_cases hw : wc.length = 0
  · have hlen : (flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y).length = wc.length := by
      unfold flowTurnsS
      split <;> simp [hwc]
      omega
    exact turnValuesAt_of_follows hlit hlen (fun m hm => absurd hm (by omega))
  obtain ⟨xs0, -, -, is0, -⟩ := h 0 (by omega)
  have hd : 0 < d := lt_of_lt_of_le (Fin.pos is0) (hr xs0)
  have hlen : (flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y).length = wc.length := by
    simp [flowTurnsS, hd, hwc]
  refine turnValuesAt_of_follows hlit hlen fun m hm => ?_
  obtain ⟨xs, a, a', is, hk, hy, hch, hsa, hf⟩ := h m hm
  have hf' : Follows (chainTransportS T code act inProgram outP X ws ρ c y (Ch m).2) (V m) xs a' := hf.congr_sort hsa rfl
  have his : (is : ℕ) < RT.slots (RT.letterSort xs) := (RT.readerCount_eq_slots xs) ▸ is.isLt
  obtain ⟨hlt, -⟩ := hf' is his
  have hlt' : chainTransportS T code act inProgram outP X ws ρ c y (Ch m).2 is < d := by
    have := RT.readerCount_eq_slots a'
    have := hr a'
    omega
  have hsv : slotVal y (sv m) = is := by simp [slotVal, hy]
  refine ⟨chainTransportS T code act inProgram outP X ws ρ c y (Ch m).2, xs, a', is,
    ⟨chainTransportS T code act inProgram outP X ws ρ c y (Ch m).2 is % d, Nat.mod_lt _ hd⟩, hk, hy, hf', ?_, ?_⟩
  · simp only [flowTurnsS, hd, ↓reduceDIte, List.getElem?_map, List.getElem?_range (show m < nTurns X ws letterCup c by
      omega), Option.map_some, hch, hsv]
  · exact Nat.mod_eq_of_lt hlt'

/-- **Chains with share steps at every turn coordinate give a family of them at the values of the oracle** (Lemma
14.47):
when every turn coordinate `m` is carried by a letter `x` reached from a reader of the start variable `sv m` by a chain
of letters whose transport follows `V m` from a typed letter of the sort of the start reader `xs` of the coordinate,
there is a family of chains of the turn coordinates (`ChainsOK`) whose turn tuple is at the values `V`. -/
theorem chains_of_coordsS (hr : ∀ a, RT.readerCount a ≤ d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ}
    {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} (hlit : ∀ m, lit m = none) (ρ : H)
    (c : CExpr R₀.signature) (hwc : wc.length = nTurns X ws letterCup c) (y : List (Fin d))
    (hcoord : ∀ m < wc.length, ∃ (x₀ x : ℕ × ℕ) (s : List (Option FlowStep × Bool)) (xs a a' : Fin RT.letters)
      (is : Fin (RT.readerCount xs)), (x₀, sv m) ∈ varLetters c 0 0 ∧ LetterChainS sm X ws letterCup passes tabTurns c
          x₀ s x ∧
        (x, m) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧ kind (ps.getD (sv m) 0) = .reader xs ∧
        (y[sv m]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransportS T code act inProgram outP X ws ρ c y s) (V m) a a') :
    ∃ Ch : ℕ → ℕ × List (Option FlowStep × Bool), ChainsOKS sm X ws letterCup passes tabTurns c Ch ∧
      TurnValuesAt (fun _ => True) kind wc ps sv V lit y (flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y) := by
  choose x₀ x s xs a a' is hv hl ht hk hy hsa hf using hcoord
  let Ch : ℕ → ℕ × List (Option FlowStep × Bool) := fun m => if h : m < wc.length then (sv m, s m h) else (0, [])
  refine ⟨Ch, fun k hk => ?_, turnValuesAt_flowTurnsS hr hlit ρ c hwc Ch y fun m hm => ?_⟩
  · have hk' : k < wc.length := by omega
    refine ⟨x₀ k hk', x k hk', ?_, ?_, ht k hk'⟩
    · simp only [Ch, hk', ↓reduceDIte]
      exact hv k hk'
    · simp only [Ch, hk', ↓reduceDIte]
      exact hl k hk'
  · refine ⟨xs m hm, a m hm, a' m hm, is m hm, hk m hm, hy m hm, by simp [Ch, hm], hsa m hm, ?_⟩
    simp only [Ch, hm, ↓reduceDIte]
    exact hf m hm

/-- **A turn tuple at the values with every reference slot read is the flow of chains with share steps of the
coordinates**
(Lemma 14.47): the oracle reads every reference slot (`TurnRefOK` of the accepting test), and chains at every
coordinate give a family of chains of the turn coordinates whose turn tuple is the tuple of the oracle. -/
theorem eq_flowTurnsS_of_coords (hr : ∀ a, RT.readerCount a ≤ d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ}
    {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} (hlit : ∀ m, lit m = none) (ρ : H)
    (c : CExpr R₀.signature) (hwc : wc.length = nTurns X ws letterCup c) (y t : List (Fin d)) {refOK : ℕ → Prop}
    (href : ∀ m, refOK m) (ht : TurnValuesAt refOK kind wc ps sv V lit y t)
    (hcoord : ∀ m < wc.length, ∃ (x₀ x : ℕ × ℕ) (s : List (Option FlowStep × Bool)) (xs a a' : Fin RT.letters)
      (is : Fin (RT.readerCount xs)), (x₀, sv m) ∈ varLetters c 0 0 ∧ LetterChainS sm X ws letterCup passes tabTurns c
          x₀ s x ∧
        (x, m) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧ kind (ps.getD (sv m) 0) = .reader xs ∧
        (y[sv m]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransportS T code act inProgram outP X ws ρ c y s) (V m) a a') :
    ∃ Ch : ℕ → ℕ × List (Option FlowStep × Bool), ChainsOKS sm X ws letterCup passes tabTurns c Ch ∧
      t = flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y := by
  obtain ⟨Ch, hCh, hflow⟩ := chains_of_coordsS hr passes tabTurns hlit ρ c hwc y hcoord
  refine ⟨Ch, hCh, eq_of_turnValuesAt ?_ hflow⟩
  exact ⟨ht.1, fun m hm => by
    obtain ⟨u, x, i, h1, h2, h3, h4⟩ := ht.2 m hm
    exact ⟨u, x, i, h1, h2, h3, fun hl _ => h4 hl (href m)⟩⟩

end GenericS

end SymPlGH.Paper.Section14Record
