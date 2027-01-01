module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShareDegree
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCrossLetters

/-!
# The letters of `D⁺` meet at most two darts (Section 14.10, Lemma 14.47; Lemma 14.37)

In an expression whose tables pass, as the tables of `D⁺` do, the travelling letters `j ≥ 1` of their targets, each
continuing the letter `j - 1` of the source (`plusPasses`), and continue letters of their sources (`CrossLetters`), a
crossing continues one letter at one place and a reader reads one letter; with no share step, every letter has at most
two darts to other letters up to darts with the same ends and moves (`pubDegree`), a letter of an occurrence and the
first letter of the target of a table at most one (`pubBase_occ`, `pubBase_table`). So two chains of letters from a
letter reached from such a letter to a letter `z` carry one move (`pubChainTransport_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.WalkTransport

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d}
  {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram} {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {ρ : H} {c : CExpr R₀.signature} {y : List (Fin d)}

local notation "𝐨𝐤" => chainDartOK (fun _ => true) X ws letterCup (plusPasses ws) tabTurns c

theorem pub_no_share {x z : ℕ × ℕ} (h : ShareJoins (fun _ => true) X ws letterCup tabTurns c x z) : False := by
  obtain ⟨_, _, _, h3, _⟩ := h
  rcases h3 with ⟨_, _, _, _, _, h4⟩ | ⟨_, _, _, _, _, h4⟩ <;> exact Bool.noConfusion h4

theorem pubCrossDart_spec {x z : ℕ × ℕ} {o j : ℕ} {b : Bool} (h : 𝐨𝐤 (x, (some (.cross o j), b), z)) :
    ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom c 0 ∧ j < (portWordAt ws t).length ∧ plusPasses ws l s t j ∧
      (b = true → x = (o, tableCont ws s (portWordAt ws s).length j) ∧ z = (o, (portWordAt ws s).length + j)) ∧
      (b = false → x = (o, (portWordAt ws s).length + j) ∧ z = (o, tableCont ws s (portWordAt ws s).length j)) := by
  cases b with
  | true =>
      obtain ⟨l, s, t, hm, hj, hp, hx, hz⟩ := h
      exact ⟨l, s, t, hm, hj, hp, fun _ => ⟨hx, hz⟩, fun h => absurd h (by decide)⟩
  | false =>
      obtain ⟨l, s, t, hm, hj, hp, hz, hx⟩ := h
      exact ⟨l, s, t, hm, hj, hp, fun h => absurd h (by decide), fun _ => ⟨hx, hz⟩⟩

theorem pubReadDart_spec {x z : ℕ × ℕ} {o : ℕ} {b : Bool} (h : 𝐨𝐤 (x, (some (.read o), b), z)) :
    (∃ a, (o, CExpr.read a) ∈ leavesFrom c 0 ∨ (o, CExpr.select [a]) ∈ leavesFrom c 0) ∧
      (b = true → x = (o, 1) ∧ z = (o, 0)) ∧ (b = false → x = (o, 0) ∧ z = (o, 1)) := by
  have hl : ∀ {a : Fin R₀.letters}, ((o, CExpr.read a) ∈ leavesFrom c 0 ∨ (o, CExpr.select [a]) ∈ freeSelects c 0) →
      (o, CExpr.read a) ∈ leavesFrom c 0 ∨ (o, CExpr.select [a]) ∈ leavesFrom c 0 := fun ha =>
    ha.imp id (freeSelects_mem_leaves c 0)
  cases b with
  | true =>
      obtain ⟨⟨a, ha⟩, hx, hz⟩ := h
      exact ⟨⟨a, hl ha⟩, fun _ => ⟨hx, hz⟩, fun h => absurd h (by decide)⟩
  | false =>
      obtain ⟨⟨a, ha⟩, hz, hx⟩ := h
      exact ⟨⟨a, hl ha⟩, fun h => absurd h (by decide), fun _ => ⟨hx, hz⟩⟩

variable (hcl : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length →
  plusPasses ws l s t j → tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length)

include hcl in
/-- **The darts of a letter of `D⁺` inside its leaf agree.** -/
theorem pubInternal_same {v : ℕ × ℕ} {d₁ d₂ : ChainDart} (h₁ : 𝐨𝐤 d₁) (h₂ : 𝐨𝐤 d₂) (b₁ : chainDartBand d₁ = false)
    (b₂ : chainDartBand d₂ = false) (s₁ : d₁.1 = v) (s₂ : d₂.1 = v) :
    Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₁ d₂ := by
  obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, b⟩, z⟩ := d₁
  · exact (pub_no_share h₁).elim
  · simp [chainDartBand] at b₁
  all_goals obtain ⟨x', ⟨_ | ⟨i', k'⟩ | ⟨o', j'⟩ | o', b'⟩, z'⟩ := d₂
  all_goals first
    | exact (pub_no_share h₂).elim
    | (simp [chainDartBand] at b₂)
    | skip
  all_goals simp only at s₁ s₂
  all_goals subst s₁ s₂
  · -- two crossings
    obtain ⟨l, s, t, hm, hj, hp, H⟩ := pubCrossDart_spec h₁
    obtain ⟨l', s', t', hm', hj', hp', H'⟩ := pubCrossDart_spec h₂
    cases b <;> cases b'
    · obtain ⟨hx, hz⟩ := H.2 rfl
      obtain ⟨hx', hz'⟩ := H'.2 rfl
      rw [hx] at hx'
      simp only [Prod.mk.injEq] at hx'
      obtain ⟨rfl, e⟩ := hx'
      have := leaf_unique hm' hm; simp only [CExpr.table.injEq] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      obtain rfl : j' = j := by omega
      exact ⟨rfl, hz.trans hz'.symm, rfl⟩
    · obtain ⟨hx, -⟩ := H.2 rfl
      obtain ⟨hx', -⟩ := H'.1 rfl
      rw [hx] at hx'
      simp only [Prod.mk.injEq] at hx'
      obtain ⟨rfl, e⟩ := hx'
      have := leaf_unique hm' hm; simp only [CExpr.table.injEq] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      have := hcl _ _ _ _ _ hm' hj' hp'
      omega
    · obtain ⟨hx, -⟩ := H.1 rfl
      obtain ⟨hx', -⟩ := H'.2 rfl
      rw [hx] at hx'
      simp only [Prod.mk.injEq] at hx'
      obtain ⟨rfl, e⟩ := hx'
      have := leaf_unique hm' hm; simp only [CExpr.table.injEq] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      have := hcl _ _ _ _ _ hm hj hp
      omega
    · obtain ⟨hx, hz⟩ := H.1 rfl
      obtain ⟨hx', hz'⟩ := H'.1 rfl
      rw [hx] at hx'
      simp only [Prod.mk.injEq] at hx'
      obtain ⟨rfl, e⟩ := hx'
      have := leaf_unique hm' hm; simp only [CExpr.table.injEq] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      obtain rfl : j' = j := by
        have h1 := hp.2; have h2 := hp'.2; have h3 := hp.1; have h4 := hp'.1; omega
      exact ⟨rfl, hz.trans hz'.symm, rfl⟩
  · -- a crossing and a reader
    obtain ⟨l, s, t, hm, -, -, H⟩ := pubCrossDart_spec h₁
    obtain ⟨⟨a, ha⟩, H'⟩ := pubReadDart_spec h₂
    have ho : o = o' := by
      cases b <;> cases b' <;> first
        | exact congrArg Prod.fst ((H.2 rfl).1.symm.trans (H'.2 rfl).1)
        | exact congrArg Prod.fst ((H.2 rfl).1.symm.trans (H'.1 rfl).1)
        | exact congrArg Prod.fst ((H.1 rfl).1.symm.trans (H'.2 rfl).1)
        | exact congrArg Prod.fst ((H.1 rfl).1.symm.trans (H'.1 rfl).1)
    rw [← ho] at ha
    rcases ha with ha | ha <;> cases leaf_unique hm ha
  · -- a reader and a crossing
    obtain ⟨l, s, t, hm, -, -, H⟩ := pubCrossDart_spec h₂
    obtain ⟨⟨a, ha⟩, H'⟩ := pubReadDart_spec h₁
    have ho : o' = o := by
      cases b <;> cases b' <;> first
        | exact congrArg Prod.fst ((H.2 rfl).1.symm.trans (H'.2 rfl).1)
        | exact congrArg Prod.fst ((H.2 rfl).1.symm.trans (H'.1 rfl).1)
        | exact congrArg Prod.fst ((H.1 rfl).1.symm.trans (H'.2 rfl).1)
        | exact congrArg Prod.fst ((H.1 rfl).1.symm.trans (H'.1 rfl).1)
    rw [← ho] at ha
    rcases ha with ha | ha <;> cases leaf_unique hm ha
  · -- two readers
    obtain ⟨-, H⟩ := pubReadDart_spec h₁
    obtain ⟨-, H'⟩ := pubReadDart_spec h₂
    cases b <;> cases b'
    · obtain ⟨hx, hz⟩ := H.2 rfl
      obtain ⟨hx', hz'⟩ := H'.2 rfl
      rw [hx] at hx'
      simp only [Prod.mk.injEq] at hx'
      obtain ⟨rfl, -⟩ := hx'
      exact ⟨rfl, hz.trans hz'.symm, rfl⟩
    · obtain ⟨hx, -⟩ := H.2 rfl
      obtain ⟨hx', -⟩ := H'.1 rfl
      rw [hx] at hx'
      simp at hx'
    · obtain ⟨hx, -⟩ := H.1 rfl
      obtain ⟨hx', -⟩ := H'.2 rfl
      rw [hx] at hx'
      simp at hx'
    · obtain ⟨hx, hz⟩ := H.1 rfl
      obtain ⟨hx', hz'⟩ := H'.1 rfl
      rw [hx] at hx'
      simp only [Prod.mk.injEq] at hx'
      obtain ⟨rfl, -⟩ := hx'
      exact ⟨rfl, hz.trans hz'.symm, rfl⟩

/-- **A letter of `D⁺` with a dart inside its leaf has one port.** -/
theorem pubInternal_one {v : ℕ × ℕ} {dt : ChainDart} (h : 𝐨𝐤 dt) (b : chainDartBand dt = false) (hv : dt.1 = v) :
    (bandPortList ws c 0).count v ≤ 1 := by
  obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, b'⟩, z⟩ := dt
  · exact (pub_no_share h).elim
  · simp [chainDartBand] at b
  · obtain ⟨l, s, t, hm, -, -, H⟩ := pubCrossDart_spec h
    simp only at hv
    subst hv
    have hx : x.1 = o := by
      cases b'
      · rw [(H.2 rfl).1]
      · rw [(H.1 rfl).1]
    rw [count_portList_leaf c 0 hm x hx]
    exact count_leafPorts_le_one (Or.inl ⟨l, s, t, rfl⟩) _ x
  · obtain ⟨⟨a, ha⟩, H⟩ := pubReadDart_spec h
    simp only at hv
    subst hv
    have hx : x.1 = o := by
      cases b'
      · rw [(H.2 rfl).1]
      · rw [(H.1 rfl).1]
    rcases ha with hm | hm <;> rw [count_portList_leaf c 0 hm x hx]
    · exact count_leafPorts_le_one (Or.inr (Or.inl ⟨a, rfl⟩)) _ x
    · exact count_leafPorts_le_one (Or.inr (Or.inr (Or.inl ⟨[a], rfl⟩))) _ x

include hcl in
/-- **Every letter of `D⁺` has at most two darts to other letters**, up to darts with the same ends and moves. -/
theorem pubDegree (v : ℕ × ℕ) :
    ∀ d₁ d₂ d₃, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → 𝐨𝐤 d₃ → d₁.1 = v → d₂.1 = v → d₃.1 = v → d₁.2.2 ≠ v → d₂.2.2 ≠ v → d₃.2.2 ≠ v →
      Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₁ d₂ ∨
      Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₁ d₃ ∨
      Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₂ d₃ :=
  dart_degree_two (fun _ _ h₁ h₂ b₁ b₂ s₁ s₂ _ _ => pubInternal_same hcl h₁ h₂ b₁ b₂ s₁ s₂)
    (fun _ h b hv _ => pubInternal_one h b hv) (count_portList_le_two c v)

/-- **A letter of an occurrence of `D⁺` has at most one dart to other letters**, up to darts with the same ends and
moves. -/
theorem pubBase_occ {e : ℕ × ℕ} {k : Fin R₀.signature.coupons} (he : (e.1, CExpr.occ k) ∈ leavesFrom c 0) :
    ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₁ d₂ := by
  refine dart_degree_one (fun dt h b hv _ => ?_) ?_
  · obtain ⟨x, ⟨_ | ⟨i, k'⟩ | ⟨o, j⟩ | o, b'⟩, z⟩ := dt
    · exact pub_no_share h
    · simp [chainDartBand] at b
    · obtain ⟨l, s, t, hm, -, -, H⟩ := pubCrossDart_spec h
      simp only at hv
      subst hv
      have hx : x.1 = o := by
        cases b'
        · rw [(H.2 rfl).1]
        · rw [(H.1 rfl).1]
      rw [← hx] at hm
      cases leaf_unique hm he
    · obtain ⟨⟨a, ha⟩, H⟩ := pubReadDart_spec h
      simp only at hv
      subst hv
      have hx : x.1 = o := by
        cases b'
        · rw [(H.2 rfl).1]
        · rw [(H.1 rfl).1]
      rw [← hx] at ha
      rcases ha with hm | hm <;> cases leaf_unique hm he
  · rw [count_portList_leaf c 0 he e rfl]
    exact count_leafPorts_le_one (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))) _ e

include hcl in
/-- **The first letter of the target of a table of `D⁺` has at most one dart to other letters**, up to darts with
the same ends and moves. -/
theorem pubBase_table {o l : ℕ} {s t : ℕ × Bool} (he : (o, CExpr.table l s t) ∈ leavesFrom c 0) :
    ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = (o, (portWordAt ws s).length) → d₂.1 = (o, (portWordAt ws s).length) →
      d₁.2.2 ≠ (o, (portWordAt ws s).length) → d₂.2.2 ≠ (o, (portWordAt ws s).length) →
      Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₁ d₂ := by
  refine dart_degree_one (fun dt h b hv _ => ?_) ?_
  · obtain ⟨x, ⟨_ | ⟨i, k'⟩ | ⟨o', j⟩ | o', b'⟩, z⟩ := dt
    · exact pub_no_share h
    · simp [chainDartBand] at b
    · obtain ⟨l', s', t', hm, hj, hp, H⟩ := pubCrossDart_spec h
      simp only at hv
      subst hv
      cases b'
      · obtain ⟨hx, -⟩ := H.2 rfl
        simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, hx⟩ := hx
        have := leaf_unique hm he; simp only [CExpr.table.injEq] at this
        obtain ⟨rfl, rfl, rfl⟩ := this
        have h3 := hcl _ _ _ _ _ hm hj hp
        have h2 := hp.2
        have h1 := hp.1
        omega
      · obtain ⟨hx, -⟩ := H.1 rfl
        simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, hx⟩ := hx
        have := leaf_unique hm he; simp only [CExpr.table.injEq] at this
        obtain ⟨rfl, rfl, rfl⟩ := this
        have h3 := hcl _ _ _ _ _ hm hj hp
        have h2 := hp.2
        have h1 := hp.1
        omega
    · obtain ⟨⟨a, ha⟩, H⟩ := pubReadDart_spec h
      simp only at hv
      subst hv
      have hx : o = o' := by
        cases b'
        · exact congrArg Prod.fst (H.2 rfl).1
        · exact congrArg Prod.fst (H.1 rfl).1
      subst hx
      rcases ha with hm | hm <;> cases leaf_unique hm he
  · rw [count_portList_leaf c 0 he _ rfl]
    exact count_leafPorts_le_one (Or.inl ⟨l, s, t, rfl⟩) _ _

include hcl in
/-- **Chains of letters of `D⁺` carry one move** (Lemma 14.47): two chains of letters from a letter reached
from a letter `e` of at most one dart (a letter of an occurrence, or the first letter of the target of a table) to a
letter `z` have the same move. -/
theorem pubChainTransport_eq {e : ℕ × ℕ}
    (hbase : ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₁ d₂)
    {x z : ℕ × ℕ} {s₀ : List (FlowStep × Bool)} (hx : LetterChainOK ws (plusPasses ws) c e s₀ x)
    {s s' : List (FlowStep × Bool)} (hs : LetterChainOK ws (plusPasses ws) c x s z)
    (hs' : LetterChainOK ws (plusPasses ws) c x s' z) :
    chainTransport T code act inProgram outP X ws ρ c y s = chainTransport T code act inProgram outP X ws ρ c y s' := by
  rw [← chainTransportS_embed, ← chainTransportS_embed]
  exact chainTransportS_eq (sm := fun _ => true) (letterCup := letterCup) (tabTurns := tabTurns) hcl e
    (fun v _ _ => pubDegree hcl v) hbase
    (letterChainS_embed (fun _ => true) X ws letterCup (plusPasses ws) tabTurns c s₀ e x hx)
    (letterChainS_embed (fun _ => true) X ws letterCup (plusPasses ws) tabTurns c s x z hs)
    (letterChainS_embed (fun _ => true) X ws letterCup (plusPasses ws) tabTurns c s' x z hs')

end SymPlGH.Paper.Section14Record
