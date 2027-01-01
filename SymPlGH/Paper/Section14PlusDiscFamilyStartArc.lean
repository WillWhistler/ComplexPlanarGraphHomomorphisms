module

public import SymPlGH.Paper.Section14PlusOneStartArc

/-!
# The reader of a variable near a coupon has a starting point (Lemma 14.36)

A letter at a leaf that is no table has no dart through a crossing, one that reads nothing has none through a reader,
and one at a leaf of neither kind has none inside its leaf (`readerArc_no_cross`, `readerArc_no_read`,
`readerArc_no_inner`); a letter of a table, a reader, a selection or a local tensor has at most one place at the
composites (`readerArc_count_le`). So a variable within one band, and possibly one reader, of a coupon has a strict
starting point (`readerNear_arc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- The two ends of a composite band in a subexpression, before choosing its band index. -/
def ReaderBand {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (c : CExpr S) (o : ℕ) (x y : ℕ × ℕ) : Prop :=
  ∃ T Sr, (T, Sr) ∈ compPairs ws c o ∧ ∃ j : ℕ, T[j]? = some x ∧ Sr[j]? = some y

/-- The variable either faces a coupon directly, or its source does. -/
def ReaderNear {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (c : CExpr S) (o : ℕ) (x : ℕ × ℕ) : Prop :=
  x.2 = 1 ∧ ∃ (w : ℕ × ℕ) (k : Fin S.coupons), (w.1, CExpr.occ k) ∈ leavesFrom c o ∧
    (ReaderBand ws c o x w ∨ ReaderBand ws c o w (x.1, 0))

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram} {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {c : CExpr R₀.signature}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐨𝐤" => chainDartOK (fun _ => true) X ws letterCup (plusPasses ws) tabTurns c

/-- **A letter at a leaf that is no table has no dart through a crossing.** -/
theorem readerArc_no_cross {x z : ℕ × ℕ} {o j : ℕ} {b : Bool} (h : 𝐨𝐤 (x, (some (.cross o j), b), z))
    (hx : ∀ l s t, (x.1, CExpr.table l s t) ∉ leavesFrom c 0) : False := by
  obtain ⟨l, s, t, hm, -, -, H⟩ := pubCrossDart_spec h
  have e : x.1 = o := by
    cases b
    · exact congrArg Prod.fst (H.2 rfl).1
    · exact congrArg Prod.fst (H.1 rfl).1
  rw [e] at hx
  exact hx l s t hm

/-- **A letter at a leaf that reads nothing has no dart through a reader.** -/
theorem readerArc_no_read {x z : ℕ × ℕ} {o : ℕ} {b : Bool} (h : 𝐨𝐤 (x, (some (.read o), b), z))
    (hx : ∀ a, (x.1, CExpr.read a) ∉ leavesFrom c 0 ∧ (x.1, CExpr.select [a]) ∉ freeSelects c 0) : False := by
  cases b with
  | true =>
      obtain ⟨⟨a, ha⟩, rfl, -⟩ := h
      rcases ha with ha | ha
      · exact (hx a).1 ha
      · exact (hx a).2 ha
  | false =>
      obtain ⟨⟨a, ha⟩, -, rfl⟩ := h
      rcases ha with ha | ha
      · exact (hx a).1 ha
      · exact (hx a).2 ha

/-- **A letter of a table, a reader, a selection or a local tensor has at most one place at the composites.** -/
theorem readerArc_count_le {x : ℕ × ℕ} {d : CExpr R₀.signature} (hd : (x.1, d) ∈ leavesFrom c 0)
    (hk : (∃ l s t, d = .table l s t) ∨ (∃ a, d = .read a) ∨ (∃ ls, d = .select ls) ∨ ∃ k, d = .occ k) :
    (bandPortList ws c 0).count x ≤ 1 := by
  rw [count_portList_leaf c 0 hd x rfl]
  exact count_leafPorts_le_one hk _ x

/-- **A letter at a leaf that is no table and reads nothing has no dart inside its leaf.** -/
theorem readerArc_no_inner {x : ℕ × ℕ} (hx : ∀ l s t, (x.1, CExpr.table l s t) ∉ leavesFrom c 0)
    (hr : ∀ a, (x.1, CExpr.read a) ∉ leavesFrom c 0 ∧ (x.1, CExpr.select [a]) ∉ freeSelects c 0) :
    ∀ d, 𝐨𝐤 d → d.1 = x → d.2.2 ≠ x → chainDartBand d = false → False := by
  rintro ⟨y, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, b⟩, z⟩ h hy - hb
  · exact pub_no_share h
  · simp [chainDartBand] at hb
  · simp only at hy; subst hy; exact readerArc_no_cross h hx
  · simp only at hy; subst hy; exact readerArc_no_read h hr


/-- A variable within one band (and possibly one reader) of a coupon has a strict starting point. -/
theorem readerNear_arc {x : ℕ × ℕ} {v : ℕ} (hv : (x,v) ∈ varLetters c 0 0) (hn : ReaderNear ws c 0 x) :
    ∃ (e : ℕ × ℕ) (s₀ : List (Option FlowStep × Bool)),
      LetterChainS (fun _ => true) X ws letterCup (plusPasses ws) tabTurns c e s₀ x ∧
      ∀ d₁ d₂ : ChainDart, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e → d₁ = d₂ := by
  obtain ⟨hx, w, k, hk, hband⟩ := hn
  by_cases hfree : ∃ a, (x.1, CExpr.read a) ∈ leavesFrom c 0 ∨ (x.1, CExpr.select [a]) ∈ freeSelects c 0
  swap
  · push Not at hfree
    obtain ⟨ls, hs⟩ : ∃ ls, (x.1, CExpr.select ls) ∈ leavesFrom c 0 := by
      rcases varLetters_leaf c 0 0 x v hv with ⟨a, hl, h2⟩ | ⟨ls, j, hl, hj, h2⟩
      · exact ((hfree a).1 hl).elim
      · exact ⟨ls, hl⟩
    have hd : ∀ d, 𝐨𝐤 d → d.1 = x → d.2.2 ≠ x → chainDartBand d = false → False := by
      refine readerArc_no_inner (fun l s t hm => ?_) hfree
      have := leaf_unique hm hs
      cases this
    exact ⟨x, [], rfl, oneStart_strict (readerArc_count_le hs (Or.inr (Or.inr (Or.inl ⟨ls, rfl⟩))))
        (fun z o j b h hne => hd _ h rfl hne rfl)
        (fun d₁ d₂ h₁ h₂ s₁ s₂ t₁ t₂ _ b₂ => hd d₂ h₂ s₂ t₂ b₂)⟩
  have hdw : ∀ d, 𝐨𝐤 d → d.1 = w → d.2.2 ≠ w → chainDartBand d = false → False := by
    refine readerArc_no_inner (fun l s t hm => ?_) (fun a => ⟨fun hm => ?_, fun hm => ?_⟩)
    · have := leaf_unique hm hk; cases this
    · have := leaf_unique hm hk; cases this
    · have := leaf_unique (freeSelects_mem_leaves c 0 hm) hk; cases this
  have hstrict := oneStart_strict (X := X) (letterCup := letterCup) (tabTurns := tabTurns) (c := c)
    (readerArc_count_le hk (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))))
    (fun z o j b h hne => hdw _ h rfl hne rfl)
    (fun d₁ d₂ h₁ h₂ s₁ s₂ t₁ t₂ _ b₂ => hdw d₂ h₂ s₂ t₂ b₂)
  rcases hband with ⟨T, S, hTS, j, ht, hs⟩ | ⟨T, S, hTS, j, ht, hs⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hTS
    exact ⟨w, [(some (.band i j), false)], ⟨x, ⟨T,S,hi,ht,hs⟩, rfl⟩, hstrict⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hTS
    have hread : StepJoins ws (plusPasses ws) c (.read x.1) x (x.1, 0) :=
      ⟨hfree, by ext <;> simp [hx], rfl⟩
    exact ⟨w, [(some (.band i j), true), (some (.read x.1), false)],
      ⟨(x.1, 0), ⟨T,S,hi,ht,hs⟩, x, hread, rfl⟩, hstrict⟩

end SymPlGH.Paper.Section14Record
