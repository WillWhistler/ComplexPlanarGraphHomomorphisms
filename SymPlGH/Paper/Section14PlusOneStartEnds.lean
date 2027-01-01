module

public import SymPlGH.Paper.Section14PlusOneStartGraph
public import SymPlGH.Paper.Section14RecordPlusRunsChainCutStarts
public import SymPlGH.Paper.Section14RecordPlusRunsChainDegT
public import SymPlGH.Paper.Section14RecordPlusRunsChainLegFaces
public import SymPlGH.Paper.Section14RibbonEndsLegs

/-!
# One start in every cut component of the expansion with markers (Lemma 14.36)

In the expansion with markers, a cut component (the letters reached by the joins that are not cut at a through
current, `Record.GoodAdj`) holds at most one end of positive orientation (`Record.posEnd_unique`). The ends are the
markers, with the value `1` where the wire leaves its local tensor and `-1` where it enters, and the two letters of
every cut, with the orientations of their letters (`flow_balance_cut` for `orientW`). Their values add up to `0` over
the component, so two positive ends give a third, negative, end. Every end has a letter of its own with at most one
neighbour on the component: the letter of a cut itself (its other join is the cut), and at a marker the letter of the
marker inside its local tensor, or the letter of the local tensor next to it (`occ_nbrs_le_one`). A component has at
most two neighbours at every letter (`nbrs_le_two`), so it cannot hold three such letters (`three_ends_false`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

/-! ## Joins inside one leaf or forwards -/

section Generic

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **A join is inside one leaf, or goes forwards to a later leaf.** -/
theorem runJoins_leaf_or_lt : ∀ (c : CExpr S) (o : ℕ) {x y : ℕ × ℕ} {φ : Bool}, RunJoins ws c o x y φ →
    (∃ e ∈ leavesFrom c o, RunJoins ws e.2 e.1 x y φ) ∨ x.1 < y.1
  | .comp f g, o, x, y, φ, h => by
      rcases h with h | h | ⟨k, a, b, hx, hy, -⟩
      · rcases runJoins_leaf_or_lt f o h with ⟨e, he, h'⟩ | h'
        · exact Or.inl ⟨e, by simp [leavesFrom, he], h'⟩
        · exact Or.inr h'
      · rcases runJoins_leaf_or_lt g _ h with ⟨e, he, h'⟩ | h'
        · exact Or.inl ⟨e, by simp [leavesFrom, he], h'⟩
        · exact Or.inr h'
      · right
        have h1 := tgt_range ws f o x (List.mem_map.mpr ⟨(x, a), List.mem_of_getElem? hx, rfl⟩)
        have h2 := src_range ws g _ y (List.mem_map.mpr ⟨(y, b), List.mem_of_getElem? hy, rfl⟩)
        omega
  | .tensor f g, o, x, y, φ, h => by
      rcases h with h | h
      · rcases runJoins_leaf_or_lt f o h with ⟨e, he, h'⟩ | h'
        · exact Or.inl ⟨e, by simp [leavesFrom, he], h'⟩
        · exact Or.inr h'
      · rcases runJoins_leaf_or_lt g _ h with ⟨e, he, h'⟩ | h'
        · exact Or.inl ⟨e, by simp [leavesFrom, he], h'⟩
        · exact Or.inr h'
  | .occ k, o, _, _, _, h => Or.inl ⟨(o, .occ k), by simp [leavesFrom], h⟩
  | .read a, o, _, _, _, h => Or.inl ⟨(o, .read a), by simp [leavesFrom], h⟩
  | .select ls, o, _, _, _, h => Or.inl ⟨(o, .select ls), by simp [leavesFrom], h⟩
  | .table l s t, o, _, _, _, h => Or.inl ⟨(o, .table l s t), by simp [leavesFrom], h⟩
  | .identity w, o, _, _, _, h => Or.inl ⟨(o, .identity w), by simp [leavesFrom], h⟩
  | .cup w, o, _, _, _, h => Or.inl ⟨(o, .cup w), by simp [leavesFrom], h⟩
  | .cap w, o, _, _, _, h => Or.inl ⟨(o, .cap w), by simp [leavesFrom], h⟩

end Generic

/-! ## The degrees of the cut components -/

section Tagged

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

set_option quotPrecheck false
set_option hygiene false

/-- The expansion with markers. -/
local notation "𝐓" => (Record.plusTagged Cat K r).2
/-- The program of the expansion. -/
local notation "𝐖" => Cat.plusProgram r.program

theorem goodAdj_joins {x y : ℕ × ℕ} (h : Record.GoodAdj Cat K r x y) :
    (x, y) ∈ joinsL 𝐖 𝐓 0 ∨ (y, x) ∈ joinsL 𝐖 𝐓 0 := by
  rcases h with ⟨⟨φ, h⟩, -⟩ | ⟨⟨φ, h⟩, -⟩
  · exact Or.inl (runJoins_mem _ _ 0 h)
  · exact Or.inr (runJoins_mem _ _ 0 h)

variable (htr : Cat.TransColour) (hcov : r.Covered Cat K)

include htr hcov in
/-- **Every letter of the expansion with markers has at most two neighbours on its cut component.** -/
theorem goodAdj_two (v : ℕ × ℕ) : AtMostTwoNbrs (Record.GoodAdj Cat K r) v :=
  fun _ _ _ h₁ h₂ h₃ n₁ n₂ n₃ => nbrs_le_two 𝐖 (allDeg_plusTagged K htr r hcov) (goodAdj_joins h₁)
    (goodAdj_joins h₂) (goodAdj_joins h₃) n₁ n₂ n₃

/-- **A letter of a local tensor has at most one neighbour on its cut component.** -/
theorem goodAdj_occ {y : ℕ × ℕ} (hy : ∃ k, (y.1, CExpr.occ k) ∈ leavesFrom 𝐓 0) :
    AtMostOneNbr (Record.GoodAdj Cat K r) y :=
  fun _ _ h₁ h₂ n₁ n₂ => occ_nbrs_le_one 𝐖 hy (goodAdj_joins h₁) (goodAdj_joins h₂) n₁ n₂

include htr hcov in
/-- **A letter of a cut has at most one neighbour on its cut component**: its other join is the cut. -/
theorem goodAdj_cut {o l : ℕ} {s t : ℕ × Bool} (he : (o, CExpr.table l s t) ∈ leavesFrom 𝐓 0) (hs : s.2 = false)
    {w : ℕ × ℕ} (hw : w = (o, (portWordAt 𝐖 s).length) ∨ w = (o, (portWordAt 𝐖 s).length - 1)) :
    AtMostOneNbr (Record.GoodAdj Cat K r) w := by
  obtain ⟨Y, A, B, hsY, htY, hcont, -⟩ := goodTable_cutShape (tagged_table_good htr hcov he hs)
  have hsl : (portWordAt 𝐖 s).length = Y.length + 1 := by rw [hsY]; simp
  have htl : (portWordAt 𝐖 t).length = Y.length + 1 := by rw [htY]; simp
  have hc0 : tableCont 𝐖 s (portWordAt 𝐖 s).length 0 = Y.length := by
    rw [hsl, hcont]; simp
  -- the cut join
  have hjoin : RunJoins 𝐖 𝐓 0 (o, Y.length + 1) (o, Y.length) false := by
    refine runJoins_of_mem_leaf _ _ 0 he ⟨0, by rw [htl]; omega, by rw [hsl], by rw [hc0], rfl⟩
  have hjm : ((o, Y.length + 1), (o, Y.length)) ∈ joinsL 𝐖 𝐓 0 := runJoins_mem _ _ 0 hjoin
  have hcut : CutPair Cat r (leavesFrom 𝐓 0) (o, Y.length + 1) (o, Y.length) :=
    ⟨_, he, l, s, t, rfl, hs, by rw [hsl], by rw [hc0]⟩
  -- no good join between the two letters of the cut
  have hno : ¬ Record.GoodAdj Cat K r (o, Y.length + 1) (o, Y.length) := by
    have key : ∀ x y φ, RunJoins 𝐖 𝐓 0 x y φ → (x = (o, Y.length + 1) ∧ y = (o, Y.length) ∨
        x = (o, Y.length) ∧ y = (o, Y.length + 1)) → x = (o, Y.length + 1) ∧ y = (o, Y.length) := by
      intro x y φ hj hxy
      have hx1 : x.1 = o := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hy1 : y.1 = o := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rcases runJoins_leaf_or_lt 𝐖 𝐓 0 hj with ⟨e, hem, hj'⟩ | hlt
      · have hf := leaf_join_fst 𝐖 (leavesFrom_isLeaf _ 0 e hem) hj'
        have hee : e = (o, CExpr.table l s t) := leaf_unique_of hem he (by rw [← hf.1, hx1])
        subst hee
        obtain ⟨j, hj, h1, h2, -⟩ := hj'
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · simp only [Prod.mk.injEq] at h1; rw [hsl] at h1; omega
      · omega
    rintro (⟨⟨φ, hj⟩, hn⟩ | ⟨⟨φ, hj⟩, hn⟩)
    · exact hn hcut
    · obtain ⟨h1, -⟩ := key _ _ φ hj (Or.inr ⟨rfl, rfl⟩)
      simp at h1
  intro y₁ y₂ h₁ h₂ n₁ n₂
  rw [hsl] at hw
  simp only [Nat.add_sub_cancel] at hw
  rcases hw with rfl | rfl
  · have a₁ : y₁ ≠ (o, Y.length) := by rintro rfl; exact hno h₁
    have a₂ : y₂ ≠ (o, Y.length) := by rintro rfl; exact hno h₂
    rcases nbrs_le_two 𝐖 (allDeg_plusTagged K htr r hcov) (Or.inl hjm) (goodAdj_joins h₁) (goodAdj_joins h₂)
      (by simp) n₁ n₂ with e | e | e
    · exact absurd e.symm a₁
    · exact absurd e.symm a₂
    · exact e
  · have a₁ : y₁ ≠ (o, Y.length + 1) := by rintro rfl; exact hno ((Or.symm h₁))
    have a₂ : y₂ ≠ (o, Y.length + 1) := by rintro rfl; exact hno ((Or.symm h₂))
    rcases nbrs_le_two 𝐖 (allDeg_plusTagged K htr r hcov) (Or.inr hjm) (goodAdj_joins h₁) (goodAdj_joins h₂)
      (by simp) n₁ n₂ with e | e | e
    · exact absurd e.symm a₁
    · exact absurd e.symm a₂
    · exact e

omit htr hcov in
/-- **The join of a marker**, from its target letter to its source letter, is good. -/
theorem marker_goodAdj {o i j off : ℕ} {a : Letter} (ha : a ∈ Cat.letters)
    (he : (o, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0) :
    RunJoins 𝐖 𝐓 0 (o, 1) (o, 0) false ∧ Record.GoodAdj Cat K r (o, 1) (o, 0) := by
  have hp : (portWordAt 𝐖 (Cat.leafAddr r.program a, true)).length = 1 := by
    simp [portWordAt, Cat.word_leafAddr r.program a ha, WordNode.dualWord]
  have hj : RunJoins 𝐖 𝐓 0 (o, 1) (o, 0) false :=
    runJoins_of_mem_leaf _ _ 0 he ⟨0, by rw [hp]; exact Nat.one_pos, by rw [hp], by simp [tableCont], rfl⟩
  refine ⟨hj, Or.inl ⟨⟨false, hj⟩, ?_⟩⟩
  rintro ⟨e, hem, l, s, t, he2, hs, hx, -⟩
  have hee : e = (o, Cat.legTag r.program i j off a) :=
    leaf_unique_of hem he (by simp only [Prod.mk.injEq] at hx; exact hx.1.symm)
  subst hee
  simp only [PlusCatalogue.legTag, CExpr.table.injEq] at he2
  rw [← he2.2.1] at hs
  cases hs

omit htr hcov in
/-- **A join between two letters of a marker** goes from its target letter to its source letter. -/
theorem marker_join_eq {o i j off : ℕ} {a : Letter} (ha : a ∈ Cat.letters)
    (he : (o, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0) {x y : ℕ × ℕ} {φ : Bool}
    (hj : RunJoins 𝐖 𝐓 0 x y φ) (hx : x.1 = o) (hy : y.1 = o) : x = (o, 1) ∧ y = (o, 0) := by
  have hp : (portWordAt 𝐖 (Cat.leafAddr r.program a, true)).length = 1 := by
    simp [portWordAt, Cat.word_leafAddr r.program a ha, WordNode.dualWord]
  rcases runJoins_leaf_or_lt 𝐖 𝐓 0 hj with ⟨e, hem, hj'⟩ | hlt
  · have hf := leaf_join_fst 𝐖 (leavesFrom_isLeaf _ 0 e hem) hj'
    have hee : e = (o, Cat.legTag r.program i j off a) := leaf_unique_of hem he (by rw [← hf.1, hx])
    subst hee
    obtain ⟨j', hj', h1, h2, -⟩ := hj'
    rw [hp] at hj'
    have : j' = 0 := by omega
    subst this
    refine ⟨by rw [h1, hp], by rw [h2]; simp [tableCont]⟩
  · omega

include htr hcov in
/-- **A marker has a letter with at most one neighbour on its cut component**: its letter inside its local tensor,
or the letter of the local tensor joined to it. -/
theorem marker_end {o i j off : ℕ} {a : Letter} (ha : a ∈ Cat.letters)
    (he : (o, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0) :
    ∃ v, Relation.ReflTransGen (Record.GoodAdj Cat K r) (o, 0) v ∧ AtMostOneNbr (Record.GoodAdj Cat K r) v ∧
      (v.1 = o ∨ ((∃ k, (v.1, CExpr.occ k) ∈ leavesFrom 𝐓 0) ∧ ∃ w, w.1 = o ∧ Record.GoodAdj Cat K r v w)) := by
  obtain ⟨-, hg⟩ := marker_goodAdj (K := K) ha he
  have hin := (blk_inner Cat r.program (Record.plusTagged_blk htr r hcov) 0 _ he).1
    ⟨legCode i j off, Cat.leafAddr r.program a, by simp [PlusCatalogue.legTag]⟩
  -- the inner letter `w` of the marker, and the other letter `w'`
  obtain ⟨w, w', hw, hww, hreach, hinw⟩ : ∃ w w' : ℕ × ℕ, w.1 = o ∧ ({w, w'} : Set (ℕ × ℕ)) = {(o, 0), (o, 1)} ∧
      Relation.ReflTransGen (Record.GoodAdj Cat K r) (o, 0) w ∧ OccInner Cat r.program 𝐓 0 w := by
    rcases hin with h | h
    · exact ⟨(o, 0), (o, 1), rfl, rfl, Relation.ReflTransGen.refl, h⟩
    · exact ⟨(o, 1), (o, 0), rfl, Set.pair_comm _ _, Relation.ReflTransGen.single (Or.symm hg), h⟩
  obtain ⟨-, -, -, hjw⟩ := inner_facts Cat r.program hinw
  have hwl : ¬ ∃ k, (w.1, CExpr.occ k) ∈ leavesFrom 𝐓 0 := by
    rintro ⟨k, hk⟩
    have := leaf_unique_of hk he (by simp [hw])
    simp [PlusCatalogue.legTag] at this
  -- a good neighbour of `w` at the leaf `o` is a letter of the marker
  have hsame : ∀ y, Record.GoodAdj Cat K r w y → y.1 = o → y = (o, 0) ∨ y = (o, 1) := by
    intro y hy hy1
    rcases hy with ⟨⟨φ, hj⟩, -⟩ | ⟨⟨φ, hj⟩, -⟩
    · exact Or.inl (marker_join_eq ha he hj hw hy1).2
    · exact Or.inr (marker_join_eq ha he hj hy1 hw).1
  by_cases hex : ∃ y, Record.GoodAdj Cat K r w y ∧ y ≠ w ∧ y.1 ≠ o
  · obtain ⟨y, hy, hyw, hyo⟩ := hex
    have hocc : ∃ k, (y.1, CExpr.occ k) ∈ leavesFrom 𝐓 0 := by
      rcases goodAdj_joins hy with hm | hm
      · rcases hjw _ hm (Or.inl rfl) with e | e | e
        · exact absurd (e.symm.trans hw) hyo
        · exact absurd e hwl
        · exact e
      · rcases hjw _ hm (Or.inr rfl) with e | e | e
        · exact absurd (e.trans hw) hyo
        · exact e
        · exact absurd e hwl
    exact ⟨y, hreach.tail hy, goodAdj_occ hocc, Or.inr ⟨hocc, w, hw, Or.symm hy⟩⟩
  · push Not at hex
    refine ⟨w, hreach, fun y₁ y₂ h₁ h₂ n₁ n₂ => ?_, Or.inl hw⟩
    have e₁ := hex y₁ h₁ n₁
    have e₂ := hex y₂ h₂ n₂
    have m₁ := hsame y₁ h₁ e₁
    have m₂ := hsame y₂ h₂ e₂
    have hpair : ∀ y, (y = (o, 0) ∨ y = (o, 1)) → y ≠ w → y = w' := by
      intro y hy hyw
      have hy' : y ∈ ({w, w'} : Set (ℕ × ℕ)) := by rw [hww]; rcases hy with rfl | rfl <;> simp
      rcases hy' with h | h
      · exact absurd h hyw
      · exact h
    rw [hpair y₁ m₁ n₁, hpair y₂ m₂ n₂]

/-! ## The ends of the expansion with markers -/

/-- **The ends of the expansion with markers** for the orientation: its markers and the letters of its cuts. -/
abbrev Record.orientEnds (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) : List ((ℕ × ℕ) × ℤ) :=
  tagEnds Cat K r (orientW Cat) (Record.plusTagged Cat K r).2 0 ++
    cutEnds Cat r (orientW Cat) (Record.plusTagged Cat K r).2 0

include htr hcov in
/-- **An end is a marker or a letter of a cut.** -/
theorem orientEnd_cases {e : (ℕ × ℕ) × ℤ} (he : e ∈ Record.orientEnds Cat K r) :
    (∃ i j off a u v, Record.legWords Cat K r i j = some (u, v) ∧ (∀ b ∈ u ++ v, b ∈ Cat.letters) ∧
      (u ++ v)[off]? = some a ∧ (e.1.1, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0 ∧ e.1.2 = 0 ∧
      e.2 = markerVal Cat K r (orientW Cat) (legCode i j off)) ∨
    (∃ l s t, (e.1.1, CExpr.table l s t) ∈ leavesFrom 𝐓 0 ∧ s.2 = false ∧
      ((e.1.2 = (portWordAt 𝐖 s).length - 1 ∧
          e.2 = -orientW Cat (P.X.letterOf ((portWordAt 𝐖 s).getLastD (0, false)))) ∨
        (e.1.2 = (portWordAt 𝐖 s).length ∧ e.2 = orientW Cat (P.X.letterOf ((portWordAt 𝐖 t).headD (0, false)))))) := by
  rcases List.mem_append.mp he with he | he
  · simp only [tagEnds, List.mem_flatMap] at he
    obtain ⟨g, hg, hpg⟩ := he
    rcases endEntries_blk (orientW Cat) (tagged_leaf htr hcov hg) with h | ⟨i, j, off, a, u, v, hQ, hl', ha', h2, h⟩
    · rw [h] at hpg; simp at hpg
    · rw [h, List.mem_singleton] at hpg
      subst hpg
      left
      refine ⟨i, j, off, a, u, v, hQ, hl', ha', ?_, rfl, rfl⟩
      obtain ⟨g1, g2⟩ := g; simp only at h2 ⊢; rw [← h2]; exact hg
  · simp only [cutEnds, List.mem_flatMap] at he
    obtain ⟨g, hg, hpg⟩ := he
    obtain ⟨l, s, t, hg2, hs, h⟩ := cutEntries_mem hpg
    have hgm : (g.1, CExpr.table l s t) ∈ leavesFrom 𝐓 0 := by
      obtain ⟨g1, g2⟩ := g; simp only at hg2; rw [← hg2]; exact hg
    right
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨l, s, t, by rw [h1]; exact hgm, hs, Or.inl ⟨by rw [h1], h2⟩⟩
    · exact ⟨l, s, t, by rw [h1]; exact hgm, hs, Or.inr ⟨by rw [h1], h2⟩⟩

include htr hcov in
/-- **An end is determined by its letter.** -/
theorem orientEnd_eq_of_fst {e e' : (ℕ × ℕ) × ℤ} (he : e ∈ Record.orientEnds Cat K r)
    (he' : e' ∈ Record.orientEnds Cat K r) (h : e.1 = e'.1) : e = e' := by
  obtain ⟨⟨o, k⟩, val⟩ := e
  obtain ⟨⟨o', k'⟩, val'⟩ := e'
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hlen : ∀ l s t, (o, CExpr.table l s t) ∈ leavesFrom 𝐓 0 → s.2 = false → 1 ≤ (portWordAt 𝐖 s).length := by
    intro l s t hm hs
    obtain ⟨Y, A, B, hsY, -⟩ := goodTable_cutShape (tagged_table_good htr hcov hm hs)
    rw [hsY]; simp
  rcases orientEnd_cases htr hcov he with ⟨i, j, off, a, u, v, -, -, -, hm, -, hv⟩ |
      ⟨l, s, t, hm, hs, hv⟩ <;>
    rcases orientEnd_cases htr hcov he' with ⟨i', j', off', a', u', v', -, -, -, hm', -, hv'⟩ |
      ⟨l', s', t', hm', hs', hv'⟩
  · have := leaf_unique_of hm hm' rfl
    simp only [Prod.mk.injEq, PlusCatalogue.legTag, CExpr.table.injEq] at this
    simp only at hv hv'
    rw [hv, hv', this.2.1]
  · have := leaf_unique_of hm hm' rfl
    simp only [Prod.mk.injEq, PlusCatalogue.legTag, CExpr.table.injEq] at this
    rw [← this.2.2.1] at hs'; cases hs'
  · have := leaf_unique_of hm hm' rfl
    simp only [Prod.mk.injEq, PlusCatalogue.legTag, CExpr.table.injEq] at this
    rw [this.2.2.1] at hs; cases hs
  · have := leaf_unique_of hm hm' rfl
    simp only [Prod.mk.injEq, CExpr.table.injEq] at this
    obtain ⟨-, rfl, rfl, rfl⟩ := this
    have h1 := hlen l s t hm hs
    simp only at hv hv'
    rcases hv with ⟨hk, hv⟩ | ⟨hk, hv⟩ <;> rcases hv' with ⟨hk', hv'⟩ | ⟨hk', hv'⟩
    · rw [hv, hv']
    · omega
    · omega
    · rw [hv, hv']

variable (Cat K r) in
/-- **The letter of its own of an end**: at a marker, a letter of the marker or a letter of a local tensor joined to
one; at a cut, its letter. -/
def Record.EndLetter (e : (ℕ × ℕ) × ℤ) (w : ℕ × ℕ) : Prop :=
  ((∃ i j off a, (e.1.1, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0) ∧
    (w.1 = e.1.1 ∨ ((∃ k, (w.1, CExpr.occ k) ∈ leavesFrom 𝐓 0) ∧ ∃ z, z.1 = e.1.1 ∧ Record.GoodAdj Cat K r w z))) ∨
  ((∃ l s t, (e.1.1, CExpr.table l s t) ∈ leavesFrom 𝐓 0 ∧ s.2 = false) ∧ w = e.1)

include htr hcov in
/-- **Every end has a letter of its own with at most one neighbour**, on its cut component. -/
theorem orientEnd_letter {e : (ℕ × ℕ) × ℤ} (he : e ∈ Record.orientEnds Cat K r) :
    ∃ w, Relation.ReflTransGen (Record.GoodAdj Cat K r) e.1 w ∧ AtMostOneNbr (Record.GoodAdj Cat K r) w ∧
      Record.EndLetter Cat K r e w := by
  rcases orientEnd_cases htr hcov he with ⟨i, j, off, a, u, v, -, hl', ha', hm, hk, -⟩ | ⟨l, s, t, hm, hs, hv⟩
  · have hal : a ∈ Cat.letters := hl' a (List.mem_of_getElem? ha')
    obtain ⟨w, hr, h1, hw⟩ := marker_end htr hcov hal hm
    have e1 : e.1 = (e.1.1, 0) := by ext <;> simp [hk]
    exact ⟨w, by rw [e1]; exact hr, h1, Or.inl ⟨⟨i, j, off, a, hm⟩, hw⟩⟩
  · refine ⟨e.1, Relation.ReflTransGen.refl, ?_, Or.inr ⟨⟨l, s, t, hm, hs⟩, rfl⟩⟩
    have e1 : e.1 = (e.1.1, e.1.2) := rfl
    rw [e1]
    refine goodAdj_cut htr hcov hm hs ?_
    rcases hv with ⟨hk, -⟩ | ⟨hk, -⟩
    · right; rw [hk]
    · left; rw [hk]

include htr hcov in
/-- **Two ends with one letter of their own are one end.** -/
theorem endLetter_inj {e e' : (ℕ × ℕ) × ℤ} (he : e ∈ Record.orientEnds Cat K r)
    (he' : e' ∈ Record.orientEnds Cat K r) {w : ℕ × ℕ} (h : Record.EndLetter Cat K r e w)
    (h' : Record.EndLetter Cat K r e' w) : e = e' := by
  -- a marker end sits at the letter `0` of its leaf
  have mk : ∀ {e : (ℕ × ℕ) × ℤ}, e ∈ Record.orientEnds Cat K r →
      (∃ i j off a, (e.1.1, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0) → e.1.2 = 0 := by
    intro e he ⟨i, j, off, a, hm⟩
    rcases orientEnd_cases htr hcov he with ⟨-, -, -, -, -, -, -, -, -, -, hk, -⟩ | ⟨l, s, t, hm', hs, -⟩
    · exact hk
    · have := leaf_unique_of hm hm' rfl
      simp only [Prod.mk.injEq, PlusCatalogue.legTag, CExpr.table.injEq] at this
      rw [← this.2.2.1] at hs; cases hs
  have occ_mk : ∀ {o : ℕ} {k : Fin P.R.signature.coupons} {i j off : ℕ} {a : Letter},
      (o, CExpr.occ k) ∈ leavesFrom 𝐓 0 → (o, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0 → False := by
    intro o k i j off a h1 h2
    have := leaf_unique_of h1 h2 rfl
    simp [PlusCatalogue.legTag] at this
  have occ_tab : ∀ {o : ℕ} {k : Fin P.R.signature.coupons} {l : ℕ} {s t : ℕ × Bool},
      (o, CExpr.occ k) ∈ leavesFrom 𝐓 0 → (o, CExpr.table l s t) ∈ leavesFrom 𝐓 0 → False := by
    intro o k l s t h1 h2
    have := leaf_unique_of h1 h2 rfl
    simp at this
  have mk_tab : ∀ {o i j off : ℕ} {a : Letter} {l : ℕ} {s t : ℕ × Bool},
      (o, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0 → (o, CExpr.table l s t) ∈ leavesFrom 𝐓 0 →
        s.2 = false → False := by
    intro o i j off a l s t h1 h2 hs
    have := leaf_unique_of h1 h2 rfl
    simp only [Prod.mk.injEq, PlusCatalogue.legTag, CExpr.table.injEq] at this
    rw [← this.2.2.1] at hs; cases hs
  have fst_mk : ∀ {e e' : (ℕ × ℕ) × ℤ}, e ∈ Record.orientEnds Cat K r → e' ∈ Record.orientEnds Cat K r →
      (∃ i j off a, (e.1.1, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0) →
      (∃ i j off a, (e'.1.1, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0) → e.1.1 = e'.1.1 → e = e' := by
    intro e e' he he' hm hm' h1
    refine orientEnd_eq_of_fst htr hcov he he' ?_
    ext
    · exact h1
    · rw [mk he hm, mk he' hm']
  rcases h with ⟨hm, hw | ⟨⟨k, hk⟩, z, hz, hwz⟩⟩ | ⟨⟨l, s, t, ht, hs⟩, rfl⟩ <;>
    rcases h' with ⟨hm', hw' | ⟨⟨k', hk'⟩, z', hz', hwz'⟩⟩ | ⟨⟨l', s', t', ht', hs'⟩, hw'⟩
  · exact fst_mk he he' hm hm' (hw.symm.trans hw')
  · obtain ⟨i, j, off, a, hm⟩ := hm
    rw [← hw] at hm; exact (occ_mk hk' hm).elim
  · obtain ⟨i, j, off, a, hm⟩ := hm
    have e1 : e'.1.1 = e.1.1 := by rw [← hw']; exact hw
    rw [e1] at ht'
    exact (mk_tab hm ht' hs').elim
  · obtain ⟨i, j, off, a, hm'⟩ := hm'
    rw [← hw'] at hm'; exact (occ_mk hk hm').elim
  · refine fst_mk he he' hm hm' ?_
    have hzw : z ≠ w := by
      rintro rfl; obtain ⟨i, j, off, a, hm⟩ := hm; rw [← hz] at hm; exact occ_mk hk hm
    have hzw' : z' ≠ w := by
      rintro rfl; obtain ⟨i, j, off, a, hm'⟩ := hm'; rw [← hz'] at hm'; exact occ_mk hk hm'
    rw [← hz, ← hz', goodAdj_occ ⟨k, hk⟩ z z' hwz hwz' hzw hzw']
  · rw [hw'] at hk; exact (occ_tab hk ht').elim
  · obtain ⟨i, j, off, a, hm'⟩ := hm'
    rw [← hw'] at hm'
    exact (mk_tab hm' ht hs).elim
  · exact (occ_tab hk' ht).elim
  · exact orientEnd_eq_of_fst htr hcov he he' hw'

/-- **A sum of values that are never negative, one positive, is positive.** -/
theorem endSum_pos_of_nonneg {C : ℕ × ℕ → Prop} : ∀ {L : List ((ℕ × ℕ) × ℤ)}, (∀ e ∈ L, C e.1 → 0 ≤ e.2) →
    (∃ e ∈ L, C e.1 ∧ 0 < e.2) → 0 < endSum C L
  | [], _, ⟨e, he, _⟩ => by simp at he
  | e :: L, h, ⟨e', he', hc', hv'⟩ => by
      have hrest : 0 ≤ endSum C L := by
        unfold endSum
        refine List.sum_nonneg fun z hz => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
        split_ifs with hcp
        · exact h p (List.mem_cons_of_mem _ hp) hcp
        · exact le_rfl
      have hsplit : endSum C (e :: L) = (if C e.1 then e.2 else 0) + endSum C L := by simp [endSum]
      rw [hsplit]
      rcases List.mem_cons.mp he' with rfl | he'
      · rw [if_pos hc']; omega
      · have h0 : 0 ≤ (if C e.1 then e.2 else 0) := by
          split_ifs with hce
          · exact h e (List.mem_cons_self ..) hce
          · exact le_rfl
        have := endSum_pos_of_nonneg (fun z hz => h z (List.mem_cons_of_mem _ hz)) ⟨e', he', hc', hv'⟩
        omega

variable (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hwt : r.WellTyped K)
  (hroot : r.rootNode < r.exprs.length)
  (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
include hinj htr hl hold hwt hcov hroot hwords

/-- **A cut component of the expansion with markers holds at most one end of positive orientation.** -/
theorem Record.posEnd_unique {x : ℕ × ℕ} {e₁ e₂ : (ℕ × ℕ) × ℤ} (h₁ : e₁ ∈ Record.orientEnds Cat K r)
    (h₂ : e₂ ∈ Record.orientEnds Cat K r) (p₁ : 0 < e₁.2) (p₂ : 0 < e₂.2)
    (r₁ : Relation.ReflTransGen (Record.GoodAdj Cat K r) x e₁.1)
    (r₂ : Relation.ReflTransGen (Record.GoodAdj Cat K r) x e₂.1) : e₁ = e₂ := by
  by_contra hne
  -- the balance over the cut component of `x`
  have hB := Record.plusTagged_blk htr r hcov
  have hLeg : LegRel (LegPair (Cat.legTag r.program) (Cat.idLeg r.program)) (Record.plusTagged Cat K r).2
      (Record.plusWithG Cat (Cat.idLeg r.program) K r).2 := plusWithG_legRel Cat K r
  have hleg : ∀ i j o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram r.program) (Cat.idLeg r.program i j o a)
      [P.X.letterOf a] [P.X.letterOf a] := fun i j o a ha =>
    typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
  obtain ⟨E, ps, hE⟩ := Record.plusWithG_closes Cat K r (Cat.idLeg r.program) hleg hl hold hwt hcov hroot hwords
  have hTy : CExpr.Typed P.X (Cat.plusProgram r.program) (Record.plusWithG Cat (Cat.idLeg r.program) K r).2 [] [] :=
    ⟨E, ps, hE⟩
  have hnd : ((leavesFrom 𝐓 0).map Prod.fst).Nodup := leavesFrom_nodup 𝐓 0
  set C : ℕ × ℕ → Prop := fun y => Relation.ReflTransGen (Record.GoodAdj Cat K r) x y with hCdef
  have hC : ∀ x' y' φ, RunJoins (Cat.plusProgram r.program) 𝐓 0 x' y' φ → ¬ CutPair Cat r (leavesFrom 𝐓 0) x' y' →
      (C x' ↔ C y') := fun x' y' φ h hn =>
    ⟨fun h1 => Relation.ReflTransGen.tail h1 (Or.inl ⟨⟨φ, h⟩, hn⟩),
      fun h2 => Relation.ReflTransGen.tail h2 (Or.inr ⟨⟨φ, h⟩, hn⟩)⟩
  obtain ⟨-, -, hbal⟩ := flow_balance_cut (C := C) (wt := orientW Cat) (K := K) (weightOK_orient hinj) hl hnd
    hB hLeg hTy (fun e he => he) hC
  simp only [slotSum_nil_right, sub_self] at hbal
  have hsum : endSum C (Record.orientEnds Cat K r) = 0 := by
    rw [endSum_append]; exact hbal.symm
  -- a negative end on the component
  obtain ⟨n, hn, hCn, hneg⟩ : ∃ n ∈ Record.orientEnds Cat K r, C n.1 ∧ n.2 < 0 := by
    by_contra hno
    push Not at hno
    have := endSum_pos_of_nonneg (C := C) (fun e he hc => hno e he hc) ⟨e₁, h₁, r₁, p₁⟩
    omega
  have hn₁ : n ≠ e₁ := by rintro rfl; omega
  have hn₂ : n ≠ e₂ := by rintro rfl; omega
  -- three letters with at most one neighbour
  obtain ⟨w₁, rw₁, a₁, k₁⟩ := orientEnd_letter htr hcov h₁
  obtain ⟨w₂, rw₂, a₂, k₂⟩ := orientEnd_letter htr hcov h₂
  obtain ⟨w₃, rw₃, a₃, k₃⟩ := orientEnd_letter htr hcov hn
  have d₁₂ : w₁ ≠ w₂ := fun h => hne (endLetter_inj htr hcov h₁ h₂ k₁ (h ▸ k₂))
  have d₁₃ : w₁ ≠ w₃ := fun h => hn₁ (endLetter_inj htr hcov hn h₁ (h ▸ k₃) k₁)
  have d₂₃ : w₂ ≠ w₃ := fun h => hn₂ (endLetter_inj htr hcov hn h₂ (h ▸ k₃) k₂)
  let U : Finset (ℕ × ℕ) := (((joinsL 𝐖 𝐓 0).flatMap fun pr => [pr.1, pr.2]) ++ [x]).toFinset
  have hU : ∀ y, Relation.ReflTransGen (Record.GoodAdj Cat K r) x y → y ∈ U := by
    intro y hy
    induction hy with
    | refl => simp [U]
    | @tail b c _ hbc _ =>
        simp only [U, List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false]
        left
        rcases goodAdj_joins hbc with hm | hm
        · exact ⟨_, hm, Or.inr rfl⟩
        · exact ⟨_, hm, Or.inl rfl⟩
  exact three_ends_false (R := Record.GoodAdj Cat K r) (fun a b h => Or.symm h) U hU
    (fun v _ => goodAdj_two htr hcov v) (r₁.trans rw₁) (r₂.trans rw₂) (hCn.trans rw₃) d₁₂ d₁₃ d₂₃ a₁ a₂ a₃

end Tagged

end SymPlGH.Paper.Section14Record
