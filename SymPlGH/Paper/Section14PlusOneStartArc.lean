module

public import SymPlGH.Paper.Section14PlusOneStartRuns
public import SymPlGH.Paper.Section14PlusOneStartDarts

/-!
# The run of a reader is an arc from a letter of one dart (Lemma 14.36)

The letter of every reader of a variable of `D⁺` is reached by a chain of letters from a letter `e` with at most one
dart to another letter (`Record.oneStart_arc`): the first letter of the target of the transport that the reader reads;
or, at a leg, the letter of the local tensor joined to the leg, the letter of the leg that meets nothing outside its
leaf, or the letter of a selection that reads nothing further.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {X' : CompressedExpansion P.R.signature}
  {lc : ∀ a : Letter, OExpr P.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tt : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

set_option quotPrecheck false
set_option hygiene false

/-- The expansion with markers. -/
local notation "𝐓" => (Record.plusTagged Cat K r).2
/-- The expansion `D⁺`. -/
local notation "𝐃" => Record.plusD Cat K r
/-- The program of the expansion. -/
local notation "𝐖" => Cat.plusProgram r.program
/-- The darts of the chains of letters of `D⁺`. -/
local notation "𝐨𝐤" => chainDartOK (fun _ => true) X' (Record.tws Cat K r) lc (plusPasses (Record.tws Cat K r)) tt 𝐃

/-! ## The darts of `D⁺` at a leaf -/

/-- **A letter at a leaf that is no table has no dart through a crossing.** -/
theorem plusD_no_cross {x z : ℕ × ℕ} {o j : ℕ} {b : Bool} (h : 𝐨𝐤 (x, (some (.cross o j), b), z))
    (hx : ∀ l s t, (x.1, CExpr.table l s t) ∉ leavesFrom 𝐃 0) : False := by
  obtain ⟨l, s, t, hm, -, -, H⟩ := pubCrossDart_spec h
  have e : x.1 = o := by
    cases b
    · exact congrArg Prod.fst (H.2 rfl).1
    · exact congrArg Prod.fst (H.1 rfl).1
  rw [e] at hx
  exact hx l s t hm

/-- **A letter at a leaf that reads nothing has no dart through a reader.** -/
theorem plusD_no_read {x z : ℕ × ℕ} {o : ℕ} {b : Bool} (h : 𝐨𝐤 (x, (some (.read o), b), z))
    (hx : ∀ a, (x.1, CExpr.read a) ∉ leavesFrom 𝐃 0 ∧ (x.1, CExpr.select [a]) ∉ freeSelects 𝐃 0) : False := by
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
theorem plusD_count_le {x : ℕ × ℕ} {d : CExpr P.R.signature} (hd : (x.1, d) ∈ leavesFrom 𝐃 0)
    (hk : (∃ l s t, d = .table l s t) ∨ (∃ a, d = .read a) ∨ (∃ ls, d = .select ls) ∨ ∃ k, d = .occ k) :
    (bandPortList (Record.tws Cat K r) 𝐃 0).count x ≤ 1 := by
  rw [count_portList_leaf 𝐃 0 hd x rfl]
  exact count_leafPorts_le_one hk _ x

variable (htr : Cat.TransColour) (hcov : r.Covered Cat K)

include htr hcov in
/-- **A dart along a band of `D⁺` is a good join of the expansion with markers** to a letter of another leaf. -/
theorem plusD_band_lift {w z : ℕ × ℕ} {i k : ℕ} {b : Bool} (h : 𝐨𝐤 (w, (some (.band i k), b), z))
    (hw : ¬ Record.IdLegD Cat K r w.1) : ∃ y', Record.GoodAdj Cat K r w y' ∧ y'.1 ≠ w.1 := by
  obtain ⟨hg, hz⟩ : Record.GoodAdjD Cat K r w z ∧ z.1 ≠ w.1 := by
    cases b with
    | true =>
        obtain ⟨Tl, Sr, hi, hT, hS⟩ := h
        have := compPairs_lt (Record.tws Cat K r) 𝐃 0 i k Tl Sr w z hi hT hS
        exact ⟨stepJoins_goodAdjD (st := .band i k) htr hcov ⟨Tl, Sr, hi, hT, hS⟩, by omega⟩
    | false =>
        obtain ⟨Tl, Sr, hi, hT, hS⟩ := h
        have := compPairs_lt (Record.tws Cat K r) 𝐃 0 i k Tl Sr z w hi hT hS
        exact ⟨Record.goodAdjD_symm (stepJoins_goodAdjD (st := .band i k) htr hcov ⟨Tl, Sr, hi, hT, hS⟩), by omega⟩
  obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q, Record.GoodAdj Cat K r p q ∧
      legLetterMap (Record.IdLegD Cat K r) p = w ∧ legLetterMap (Record.IdLegD Cat K r) q = z := by
    rcases hg with h' | h'
    · obtain ⟨x', y', hg', e1, e2⟩ := goodJoinD_lift htr hcov h'
      exact ⟨x', y', Or.inl hg', e1, e2⟩
    · obtain ⟨x', y', hg', e1, e2⟩ := goodJoinD_lift htr hcov h'
      exact ⟨y', x', Or.inr hg', e2, e1⟩
  have hfst : ∀ u, (legLetterMap (Record.IdLegD Cat K r) u).1 = u.1 := by
    intro u; unfold legLetterMap; split_ifs <;> rfl
  have hpw : p = w := by
    by_cases hq' : Record.IdLegD Cat K r p.1
    · rw [legMap_of_pos hq'] at hp
      exact absurd (by rw [← hp]; exact hq') hw
    · rwa [legMap_of_not hq'] at hp
  subst hpw
  refine ⟨q, hpq, ?_⟩
  rw [← hfst q, hq]
  exact hz

omit htr hcov in
/-- **A letter of a join at a marker** is a letter of the marker. -/
theorem marker_joinLetter {o i j off : ℕ} {a : Letter} (ha : a ∈ Cat.letters)
    (hc : (o, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0) {z : ℕ × ℕ} (hz : Record.JoinLetter Cat K r z)
    (hzo : z.1 = o) : z = (o, 0) ∨ z = (o, 1) := by
  have hp : (portWordAt 𝐖 (Cat.leafAddr r.program a, true)).length = 1 := by
    simp [portWordAt, Cat.word_leafAddr r.program a ha, WordNode.dualWord]
  have hat : ∀ {e : ℕ × CExpr P.R.signature}, e ∈ leavesFrom 𝐓 0 → e.1 = o →
      e = (o, Cat.legTag r.program i j off a) := fun he h => leaf_unique_of he hc h
  subst hzo
  obtain ⟨y, φ, hj | hj⟩ := hz
  · rcases runJoins_sides 𝐖 𝐓 0 hj with ⟨e, he, h'⟩ | ⟨⟨e, he, h1, h2⟩, -⟩
    · have hf := leaf_join_fst 𝐖 (leavesFrom_isLeaf _ 0 e he) h'
      obtain rfl := hat he hf.1.symm
      obtain ⟨j', hj', h1, -, -⟩ := h'
      simp only [hp, Nat.lt_one_iff] at hj' h1
      subst hj'
      right; rw [h1]
    · obtain rfl := hat he h1
      simp only [PlusCatalogue.legTag, runTgt, hp, List.map_map, List.mem_map, List.mem_range, Nat.lt_one_iff,
        Function.comp_def] at h2
      obtain ⟨k, rfl, hk⟩ := h2
      right; rw [← hk]
  · rcases runJoins_sides 𝐖 𝐓 0 hj with ⟨e, he, h'⟩ | ⟨-, ⟨e, he, h1, h2⟩⟩
    · have hf := leaf_join_fst 𝐖 (leavesFrom_isLeaf _ 0 e he) h'
      obtain rfl := hat he hf.2.symm
      obtain ⟨j', hj', -, h2, -⟩ := h'
      simp only [hp, Nat.lt_one_iff] at hj' h2
      subst hj'
      left; rw [h2]; simp [tableCont]
    · obtain rfl := hat he h1
      simp only [PlusCatalogue.legTag, runSrc, lettersAt, hp, List.map_map, List.mem_map, List.mem_range,
        Nat.lt_one_iff, Function.comp_def] at h2
      obtain ⟨k, rfl, hk⟩ := h2
      left; rw [← hk]

/-- **A letter at a leaf that is no table and reads nothing has no dart inside its leaf.** -/
theorem plusD_no_inner {x : ℕ × ℕ} (hx : ∀ l s t, (x.1, CExpr.table l s t) ∉ leavesFrom 𝐃 0)
    (hr : ∀ a, (x.1, CExpr.read a) ∉ leavesFrom 𝐃 0 ∧ (x.1, CExpr.select [a]) ∉ freeSelects 𝐃 0) :
    ∀ d, 𝐨𝐤 d → d.1 = x → d.2.2 ≠ x → chainDartBand d = false → False := by
  rintro ⟨y, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, b⟩, z⟩ h hy - hb
  · exact pub_no_share h
  · simp [chainDartBand] at hb
  · simp only at hy; subst hy; exact plusD_no_cross h hx
  · simp only at hy; subst hy; exact plusD_no_read h hr

include htr hcov in
/-- **A good join of the expansion with markers between letters of two leaves that are no identity legs of `D⁺` is a
band of `D⁺`.** -/
theorem tagged_good_band {p q : ℕ × ℕ} (h : Record.GoodAdj Cat K r p q) (hp : ¬ Record.IdLegD Cat K r p.1)
    (hq : ¬ Record.IdLegD Cat K r q.1) (hpq : p.1 ≠ q.1) :
    (∃ i k, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 𝐃 (.band i k) p q) ∨
      ∃ i k, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 𝐃 (.band i k) q p := by
  have hband : ∀ {x y : ℕ × ℕ} {φ : Bool}, RunJoins 𝐖 𝐓 0 x y φ → ¬ Record.IdLegD Cat K r x.1 →
      ¬ Record.IdLegD Cat K r y.1 → x.1 ≠ y.1 →
      ∃ i k, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 𝐃 (.band i k) x y := by
    intro x y φ hj hx hy hxy
    rcases runJoins_legMap (Record.tws Cat K r) legShapes_plusD (legRel_plusD Cat K r htr hcov) 0 legsQ_plusD hj
      with e | ⟨φ', hD⟩
    · rw [legMap_of_not hx, legMap_of_not hy] at e
      exact absurd (congrArg Prod.fst e) hxy
    · rw [legMap_of_not hx, legMap_of_not hy] at hD
      rcases runJoins_cases (Record.tws Cat K r) 𝐃 0 hD with ⟨i, T, Sr, k, hi, hT, hS⟩ | ⟨o', e, he, hj'⟩
      · exact ⟨i, k, T, Sr, hi, hT, hS⟩
      · have hf := leaf_join_fst (Record.tws Cat K r) (leavesFrom_isLeaf _ 0 _ he) hj'
        exact absurd (hf.1.trans hf.2.symm) hxy
  rcases h with ⟨⟨φ, hj⟩, -⟩ | ⟨⟨φ, hj⟩, -⟩
  · exact Or.inl (hband hj hp hq hpq)
  · exact Or.inr (hband hj hq hp (Ne.symm hpq))

include htr hcov in
/-- **The run of a reader of `D⁺` is an arc from a letter of one dart** (Lemma 14.36): the letter of every reader of
a variable is reached by a chain of letters from a letter with at most one dart to another letter. -/
theorem Record.oneStart_arc {x₀ : ℕ × ℕ} {v : ℕ} (hv : (x₀, v) ∈ varLetters 𝐃 0 0) :
    ∃ (e : ℕ × ℕ) (s₀ : List (Option FlowStep × Bool)),
      LetterChainS (fun _ => true) X' (Record.tws Cat K r) lc (plusPasses (Record.tws Cat K r)) tt 𝐃 e s₀ x₀ ∧
      ∀ d₁ d₂ : ChainDart, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e → d₁ = d₂ := by
  -- the leaf of the reader
  obtain ⟨d, hd, hx, hdk⟩ : ∃ d, (x₀.1, d) ∈ leavesFrom 𝐃 0 ∧ x₀ = (x₀.1, 1) ∧
      ((∃ a, d = CExpr.read a) ∨ ∃ a, d = CExpr.select [a]) := by
    rcases varLetters_leaf 𝐃 0 0 x₀ v hv with ⟨a, hl, h2⟩ | ⟨ls, j, hl, hj, h2⟩
    · exact ⟨_, hl, by ext <;> simp [h2], Or.inl ⟨a, rfl⟩⟩
    · obtain ⟨a, rfl⟩ := select_plusD htr hcov hl
      simp only [List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      exact ⟨_, hl, by ext <;> simp [h2], Or.inr ⟨a, rfl⟩⟩
  set o := x₀.1 with ho
  have hnid : ¬ Record.IdLegD Cat K r o := varLetter_not_idLeg hv
  have hkind : (∃ l s t, d = .table l s t) ∨ (∃ a, d = .read a) ∨ (∃ ls, d = .select ls) ∨ ∃ k, d = .occ k := by
    rcases hdk with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Or.inr (Or.inl ⟨a, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  have hnotab : ∀ l s t, (o, CExpr.table l s t) ∉ leavesFrom 𝐃 0 := by
    intro l s t hm
    have := leaf_unique_of hm hd rfl
    simp only [Prod.mk.injEq, true_and] at this
    rcases hdk with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> cases this
  have hcnt : ∀ y : ℕ × ℕ, y.1 = o → (bandPortList (Record.tws Cat K r) 𝐃 0).count y ≤ 1 := by
    intro y hy
    exact plusD_count_le (by rw [hy]; exact hd) hkind
  have hcr : ∀ y : ℕ × ℕ, y.1 = o → ∀ z o' j b, 𝐨𝐤 (y, (some (.cross o' j), b), z) → z ≠ y → False := by
    intro y hy z o' j b h _
    exact plusD_no_cross h (by rw [hy]; exact hnotab)
  -- a selection that reads nothing further: the letter of the reader itself
  by_cases hfree : ∃ a, d = CExpr.read a ∨ (o, CExpr.select [a]) ∈ freeSelects 𝐃 0
  swap
  · push Not at hfree
    have hr : ∀ a, (x₀.1, CExpr.read a) ∉ leavesFrom 𝐃 0 ∧ (x₀.1, CExpr.select [a]) ∉ freeSelects 𝐃 0 := by
      intro a
      refine ⟨fun hm => (hfree a).1 ?_, (hfree a).2⟩
      have := leaf_unique_of hm hd rfl
      simp only [Prod.mk.injEq] at this
      exact this.2.symm
    refine ⟨x₀, [], rfl, oneStart_strict (hcnt x₀ rfl) (hcr x₀ rfl) ?_⟩
    intro d₁ d₂ h₁ h₂ s₁ s₂ t₁ t₂ _ b₂
    exact plusD_no_inner (fun l s t => hnotab l s t) hr d₂ h₂ s₂ t₂ b₂
  obtain ⟨a₀, ha₀⟩ := hfree
  have hrs : StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 𝐃 (.read o) (o, 1) (o, 0) := by
    refine ⟨⟨a₀, ?_⟩, rfl, rfl⟩
    rcases ha₀ with rfl | h
    · exact Or.inl hd
    · exact Or.inr h
  have hread : LetterChainS (fun _ => true) X' (Record.tws Cat K r) lc (plusPasses (Record.tws Cat K r)) tt 𝐃
      (o, 0) [(some (.read o), false)] x₀ := ⟨(o, 1), hrs, hx.symm⟩
  obtain ⟨c, hc, hcd⟩ := leaf_tagged_of_plusD htr hcov hd
  rcases hcd with ⟨rfl, hplain⟩ | hpair
  · -- the reader of a transport: the first letter of the target of the transport
    obtain ⟨a, rfl⟩ : ∃ a, c = CExpr.read a := by
      rcases hdk with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨a, rfl⟩
      · exfalso
        rcases tagged_leaf htr hcov hc with h | ⟨k, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩
        · exact h
        · cases h
        · simp [PlusCatalogue.legTag] at h
    obtain ⟨ot, l, s, t, hot, hm, hs2, -, hj⟩ :=
      ReadTrans.read_before 𝐖 0 (Record.plusTagged_readTrans Cat K r) hc
    obtain ⟨Y, A, B, hsY, htY, -, -⟩ := goodTable_cutShape (tagged_table_good htr hcov hm hs2)
    have hsl : (portWordAt 𝐖 s).length = Y.length + 1 := by rw [hsY]; simp
    have htl : (portWordAt 𝐖 t).length = Y.length + 1 := by rw [htY]; simp
    have hjT := hj (by rw [htl]; omega)
    -- the table in `D⁺`
    have hmD : (ot, CExpr.table l s t) ∈ leavesFrom 𝐃 0 := by
      obtain ⟨e', he', h1, h2⟩ := forall₂_mem_left_r1 (leaves_plusD Cat K r htr hcov) hm
      rcases h2 with ⟨h3, -⟩ | ⟨⟨i, j, o', a', -, h3, -⟩, -⟩
      · obtain ⟨e1, e2⟩ := e'; simp only at h1 h3; rw [← h1, ← h3] at he'; exact he'
      · simp only [PlusCatalogue.legTag, CExpr.table.injEq] at h3
        rw [h3.2.1] at hs2; cases hs2
    have hnidT : ¬ Record.IdLegD Cat K r ot := by
      rintro ⟨c', d', -, hd', -, w, rfl⟩
      have := leaf_unique_of hd' hmD rfl
      simp at this
    have hncut : ¬ CutPair Cat r (leavesFrom 𝐓 0) (ot, (portWordAt 𝐖 s).length) (o, 0) := by
      rintro ⟨e, -, l', s', t', -, -, h1, h2⟩
      simp only [Prod.mk.injEq] at h1 h2
      omega
    have hne : (ot, (portWordAt 𝐖 s).length).1 ≠ (o, 0).1 := by
      show ot ≠ o
      omega
    obtain ⟨i, k, hband⟩ : ∃ i k, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 𝐃 (.band i k)
        (ot, (portWordAt 𝐖 s).length) (o, 0) := by
      rcases tagged_good_band htr hcov (p := (ot, (portWordAt 𝐖 s).length)) (q := (o, 0))
          (Or.inl ⟨⟨false, hjT⟩, hncut⟩) hnidT hnid hne with h | ⟨i, k, Tl, Sr, hi, hT, hS⟩
      · exact h
      · have := compPairs_lt (Record.tws Cat K r) 𝐃 0 i k Tl Sr _ _ hi hT hS
        simp only at this; omega
    have hslT : (portWordAt (Record.tws Cat K r) s).length = Y.length + 1 := hsl
    have htlT : (portWordAt (Record.tws Cat K r) t).length = Y.length + 1 := htl
    have hcrossB : ∀ z o' j b, 𝐨𝐤 ((ot, (portWordAt 𝐖 s).length), (some (.cross o' j), b), z) →
        z ≠ (ot, (portWordAt 𝐖 s).length) → False := by
      intro z o' j b h _
      obtain ⟨l', s', t', hm', hj', hp, H⟩ := pubCrossDart_spec h
      have hp1 := hp.1
      have hp2 := hp.2
      cases b
      · obtain ⟨h1, -⟩ := H.2 rfl
        simp only [Prod.mk.injEq] at h1
        obtain ⟨h1a, h1⟩ := h1
        rw [← h1a] at hm'
        have := leaf_unique hm' hmD
        simp only [CExpr.table.injEq] at this
        obtain ⟨-, hss, -⟩ := this
        rw [hss] at h1
        omega
      · obtain ⟨h1, -⟩ := H.1 rfl
        simp only [Prod.mk.injEq] at h1
        obtain ⟨h1a, h1⟩ := h1
        rw [← h1a] at hm'
        have := leaf_unique hm' hmD
        simp only [CExpr.table.injEq] at this
        obtain ⟨-, hss, htt⟩ := this
        rw [hss] at h1 hp2
        rw [htt] at hj'
        omega
    refine ⟨(ot, (portWordAt 𝐖 s).length), [(some (.band i k), true), (some (.read o), false)],
      ⟨(o, 0), hband, hread⟩, oneStart_strict (plusD_count_le hmD (Or.inl ⟨l, s, t, rfl⟩)) hcrossB ?_⟩
    intro d₁ d₂ h₁ h₂ s₁ s₂ t₁ t₂ _ b₂
    obtain ⟨y, ⟨_ | ⟨i', k'⟩ | ⟨o', j'⟩ | o', b⟩, z⟩ := d₂
    · exact pub_no_share h₂
    · simp [chainDartBand] at b₂
    · simp only at s₂; subst s₂; exact hcrossB _ _ _ _ h₂ t₂
    · simp only at s₂
      subst s₂
      refine plusD_no_read h₂ (fun a' => ⟨fun hm' => ?_, fun hm' => ?_⟩)
      · have := leaf_unique hm' hmD; cases this
      · have := leaf_unique (freeSelects_mem_leaves 𝐃 0 hm') hmD; cases this
  · -- a reader or a selection at a leg
    obtain ⟨⟨i, j, off, a, ha, rfl, -⟩, -⟩ := hpair
    obtain ⟨w, hrw, h1w, hw⟩ := marker_end htr hcov ha hc
    have hmk : ∀ z : ℕ × ℕ, (z = (o, 0) ∨ z = (o, 1)) → z.1 = o := by
      rintro z (rfl | rfl) <;> rfl
    rcases hw with hwo | ⟨⟨k, hk⟩, z, hz, hwz⟩
    · -- the letter of the leg that meets nothing outside its leaf
      have hwm : w = (o, 0) ∨ w = (o, 1) := by
        rcases Relation.ReflTransGen.cases_tail hrw with e | ⟨u, -, hu⟩
        · exact Or.inl e
        · refine marker_joinLetter ha hc ?_ hwo
          rcases hu with ⟨⟨φ, hj⟩, -⟩ | ⟨⟨φ, hj⟩, -⟩
          · exact ⟨u, φ, Or.inr hj⟩
          · exact ⟨u, φ, Or.inl hj⟩
      have hg := (marker_goodAdj (K := K) ha hc).2
      -- no dart along a band at `w`
      have hnb : ∀ d', 𝐨𝐤 d' → d'.1 = w → d'.2.2 ≠ w → chainDartBand d' = true → False := by
        rintro ⟨y, ⟨_ | ⟨i', k'⟩ | ⟨o', j'⟩ | o', b⟩, z'⟩ h hy hz' hb <;> simp [chainDartBand] at hb
        simp only at hy
        subst hy
        obtain ⟨y', hy', hy'1⟩ := plusD_band_lift htr hcov h (by rw [hmk _ hwm]; exact hnid)
        -- the other letter of the marker is a neighbour of `w`
        obtain ⟨w', hw'g, hw'1, hw'ne⟩ : ∃ w', Record.GoodAdj Cat K r y w' ∧ w'.1 = o ∧ w' ≠ y := by
          rcases hwm with rfl | rfl
          · exact ⟨(o, 1), Or.symm hg, rfl, by simp⟩
          · exact ⟨(o, 0), hg, rfl, by simp⟩
        have := h1w y' w' hy' hw'g (fun e => hy'1 (by rw [e])) hw'ne
        rw [this, hw'1, hmk _ hwm] at hy'1
        exact hy'1 rfl
      have hstr := oneStart_strict (hcnt w (hmk _ hwm)) (hcr w (hmk _ hwm))
        (fun d₁ d₂ h₁ h₂ s₁ s₂ t₁ t₂ b₁ _ => hnb d₁ h₁ s₁ t₁ b₁)
      rcases hwm with rfl | rfl
      · exact ⟨(o, 0), [(some (.read o), false)], hread, hstr⟩
      · exact ⟨(o, 1), [], hx.symm, hstr⟩
    · -- the letter of the local tensor joined to the leg
      have hzm : z = (o, 0) ∨ z = (o, 1) := by
        refine marker_joinLetter ha hc ?_ hz
        rcases hwz with ⟨⟨φ, hj⟩, -⟩ | ⟨⟨φ, hj⟩, -⟩
        · exact ⟨w, φ, Or.inr hj⟩
        · exact ⟨w, φ, Or.inl hj⟩
      have hkD : (w.1, CExpr.occ k) ∈ leavesFrom 𝐃 0 := by
        obtain ⟨e', he', h1, h2⟩ := forall₂_mem_left_r1 (leaves_plusD Cat K r htr hcov) hk
        rcases h2 with ⟨h3, -⟩ | ⟨⟨i', j', o', a', -, h3, -⟩, -⟩
        · obtain ⟨e1, e2⟩ := e'; simp only at h1 h3; rw [← h1, ← h3] at he'; exact he'
        · simp [PlusCatalogue.legTag] at h3
      have hnidw : ¬ Record.IdLegD Cat K r w.1 := by
        rintro ⟨c', d', -, hd', -, w'', rfl⟩
        have := leaf_unique_of hd' hkD rfl
        simp at this
      have hwo : w.1 ≠ o := by
        intro e
        rw [e] at hk
        have := leaf_unique_of hk hc rfl
        simp [PlusCatalogue.legTag] at this
      have hdw : ∀ d', 𝐨𝐤 d' → d'.1 = w → d'.2.2 ≠ w → chainDartBand d' = false → False := by
        refine plusD_no_inner (fun l s t hm' => ?_) (fun a' => ⟨fun hm' => ?_, fun hm' => ?_⟩)
        · have := leaf_unique hm' hkD; cases this
        · have := leaf_unique hm' hkD; cases this
        · have := leaf_unique (freeSelects_mem_leaves 𝐃 0 hm') hkD; cases this
      have hstrict := oneStart_strict (X := X') (letterCup := lc) (tabTurns := tt) (c := 𝐃)
        (plusD_count_le hkD (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))))
        (fun z' o' j' b h hne => hdw _ h rfl hne rfl)
        (fun d₁ d₂ h₁ h₂ s₁ s₂ t₁ t₂ _ b₂ => hdw d₂ h₂ s₂ t₂ b₂)
      have hzo := hmk z hzm
      rcases tagged_good_band htr hcov hwz hnidw (by rw [hzo]; exact hnid) (by rw [hzo]; exact hwo) with
        ⟨i', k', hb⟩ | ⟨i', k', hb⟩
      · rcases hzm with rfl | rfl
        · exact ⟨w, [(some (.band i' k'), true), (some (.read o), false)], ⟨(o, 0), hb, hread⟩, hstrict⟩
        · exact ⟨w, [(some (.band i' k'), true)], ⟨(o, 1), hb, hx.symm⟩, hstrict⟩
      · rcases hzm with rfl | rfl
        · exact ⟨w, [(some (.band i' k'), false), (some (.read o), false)], ⟨(o, 0), hb, hread⟩, hstrict⟩
        · exact ⟨w, [(some (.band i' k'), false)], ⟨(o, 1), hb, hx.symm⟩, hstrict⟩

end SymPlGH.Paper.Section14Record
