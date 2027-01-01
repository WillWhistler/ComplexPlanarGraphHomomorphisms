module

public import SymPlGH.Paper.Section14RecordPlusRunsR1

/-!
# (R1): the readers of the expansion at the starts of the runs

The readers of `Record.plusWith Cat starts K r` at the markers of `Record.plusTagged Cat K r` stand at the markers
whose legs `starts` names, other than the outputs read forwards (`read_iff_marker`); at those the expansion selects the
label (`select_iff_marker`). The expansion also reads the current at the output of a transport of a bank; those
readers stand at no marker. **(R1)** (`runs_R1`): under `Record.RunsArcs`, every run with an auxiliary leg has exactly
one reader at a marker of `Record.plusWith Cat (Record.runStarts Cat K r) K r` (`Record.ReaderD`), at the leg where its
wire leaves its local tensor; every reader at a marker stands at an auxiliary leg (`read_aux`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

theorem legOfCode_injective {m m' : ℕ} (h : legOfCode m = legOfCode m') : m = m' := by
  simp only [legOfCode, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e2 : (Nat.unpair m).2 = (Nat.unpair m').2 := by
    rw [← Nat.pair_unpair (Nat.unpair m).2, ← Nat.pair_unpair (Nat.unpair m').2, h2, h3]
  rw [← Nat.pair_unpair m, ← Nat.pair_unpair m', h1, e2]

theorem legLE_total (t t' : ℕ × ℕ × ℕ) : legLE t t' ∨ legLE t' t := by
  unfold legLE; omega

theorem legLE_antisymm {t t' : ℕ × ℕ × ℕ} (h : legLE t t') (h' : legLE t' t) : t = t' := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := t'
  unfold legLE at h h'
  simp only at h h'
  simp only [Prod.mk.injEq]
  omega

/-- The legs of `D⁺` (`PlusCatalogue.stdLegS`) at the outputs read forwards (`Record.fwdOut`) and the starts. -/
abbrev Record.legD (r : Record) (starts : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature :=
  Cat.stdLegS r.program (Record.fwdOut Cat K r) starts

/-- The legs of a record, side by side in the tagged expansion and in the expansion with readers. -/
theorem legPair_leaf (r : Record) (starts : ℕ → ℕ → ℕ → Bool) (c d : CExpr P.R.signature)
    (h : LegPair (Cat.legTag r.program) (Record.legD Cat K r starts) c d) : IsLeaf c ∧ IsLeaf d := by
  obtain ⟨i, j, o, a, rfl, rfl⟩ := h
  refine ⟨trivial, ?_⟩
  unfold Record.legD PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split
  · trivial
  · split <;> trivial

theorem leavesFrom_fst {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (o : ℕ), (leavesFrom c o).map Prod.fst = List.range' o (leafCount c)
  | .comp f g, o => by
      simp only [leavesFrom, leafCount, List.map_append, leavesFrom_fst f, leavesFrom_fst g]
      exact List.range'_append_1
  | .tensor f g, o => by
      simp only [leavesFrom, leafCount, List.map_append, leavesFrom_fst f, leavesFrom_fst g]
      exact List.range'_append_1
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .select _, _ => rfl

theorem leavesFrom_eq_of_fst {n : ℕ} {S : CouponSignature n} {c : CExpr S} {o : ℕ} {e e' : ℕ × CExpr S}
    (he : e ∈ leavesFrom c o) (he' : e' ∈ leavesFrom c o) (h : e.1 = e'.1) : e = e' := by
  have hnd : ((leavesFrom c o).map Prod.fst).Nodup := by rw [leavesFrom_fst]; exact List.nodup_range'
  exact List.inj_on_of_nodup_map hnd he he' h

theorem markers_eq_of_fst {n : ℕ} {S : CouponSignature n} {c : CExpr S} {e e' : ℕ × ℕ × (ℕ × Bool)}
    (he : e ∈ markers c) (he' : e' ∈ markers c) (h : e.1 = e'.1) : e = e' := by
  unfold markers at he he'
  obtain ⟨f, hf, hfe⟩ := List.mem_filterMap.mp he
  obtain ⟨f', hf', hfe'⟩ := List.mem_filterMap.mp he'
  have key : ∀ g : ℕ × CExpr S, ∀ m, (match g.2 with
      | .table l s t => if s.2 && t.2 && s == t then some (g.1, l, s) else none
      | _ => none) = some m → m.1 = g.1 := by
    intro g m hm
    revert hm
    cases g.2 with
    | table l s t =>
        simp only
        split
        · intro hm; cases hm; rfl
        · intro hm; cases hm
    | _ => intro hm; cases hm
  have h1 := key f e hfe
  have h2 := key f' e' hfe'
  have : f = f' := leavesFrom_eq_of_fst hf hf' (by rw [← h1, ← h2, h])
  subst this
  rw [hfe] at hfe'
  exact Option.some.inj hfe'

theorem marker_leaf {n : ℕ} {S : CouponSignature n} {c : CExpr S} {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers c) :
    ∃ f ∈ leavesFrom c 0, f.1 = e.1 ∧ f.2 = .table e.2.1 e.2.2 e.2.2 ∧ e.2.2.2 = true := by
  unfold markers at he
  obtain ⟨f, hf, hfe⟩ := List.mem_filterMap.mp he
  refine ⟨f, hf, ?_⟩
  revert hfe
  cases hf2 : f.2 with
  | table l s t =>
      simp only
      intro hfe
      by_cases hst : (s.2 && t.2 && s == t) = true
      · rw [if_pos hst] at hfe
        simp only [Bool.and_eq_true, beq_iff_eq] at hst
        obtain ⟨⟨hs2, -⟩, rfl⟩ := hst
        cases hfe
        exact ⟨rfl, rfl, hs2⟩
      · rw [if_neg hst] at hfe; cases hfe
  | _ => intro hfe; cases hfe

/-- **A leaf of the expansion with readers** is a leaf of the tagged expansion that the expansion writes for itself, or
the leg of a marker. -/
theorem plusWith_leaf (r : Record) (starts : ℕ → ℕ → ℕ → Bool) {g : ℕ × CExpr P.R.signature}
    (hg : g ∈ leavesFrom (Record.plusWith Cat starts K r).2 0) :
    (g ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧ PlainLeaf g.2) ∨
      ∃ e ∈ markers (Record.plusTagged Cat K r).2, e.1 = g.1 ∧ ∃ a,
        g.2 = Record.legD Cat K r starts (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 a := by
  have hrel := (plusWithG_legRel Cat K r (leg₁ := Cat.legTag r.program)
    (leg₂ := Record.legD Cat K r starts)).leaves (legPair_leaf Cat K r starts) 0
  unfold Record.plusTagged
  unfold Record.plusWith at hg
  obtain ⟨f, hf, hfg, hc⟩ := forall₂_mem_right_r1 hrel.2 hg
  rcases hc with ⟨h1, h2⟩ | ⟨i, j, o, a, h1, h2⟩
  · left
    obtain ⟨f1, f2⟩ := f
    obtain ⟨g1, g2⟩ := g
    simp only at hfg h1 h2
    subst hfg h1
    exact ⟨hf, h2⟩
  · right
    refine ⟨(f.1, legCode i j o, (Cat.leafAddr r.program a, true)), ?_, hfg, a, ?_⟩
    · unfold markers
      refine List.mem_filterMap.mpr ⟨f, hf, ?_⟩
      rw [h1]
      simp [PlusCatalogue.legTag]
    · simp only [legOfCode_legCode]
      exact h2

/-- **The leaf of the expansion with readers at a marker** is the leg of the marker. -/
theorem marker_plusWith (r : Record) (starts : ℕ → ℕ → ℕ → Bool) {e : ℕ × ℕ × (ℕ × Bool)}
    (he : e ∈ markers (Record.plusTagged Cat K r).2) : ∃ a,
      (e.1, Record.legD Cat K r starts (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 a) ∈
        leavesFrom (Record.plusWith Cat starts K r).2 0 := by
  have hrel := (plusWithG_legRel Cat K r (leg₁ := Cat.legTag r.program)
    (leg₂ := Record.legD Cat K r starts)).leaves (legPair_leaf Cat K r starts) 0
  obtain ⟨f, hf, hfe, hf2, hs2⟩ := marker_leaf he
  unfold Record.plusTagged at hf
  obtain ⟨g, hg, hfg, hc⟩ := forall₂_mem_left_r1 hrel.2 hf
  rcases hc with ⟨h1, h2⟩ | ⟨i, j, o, a, h1, h2⟩
  · rw [hf2] at h2; simp [PlainLeaf, hs2] at h2
  · rw [hf2] at h1
    simp only [PlusCatalogue.legTag, CExpr.table.injEq] at h1
    obtain ⟨hc1, -, -⟩ := h1
    refine ⟨a, ?_⟩
    rw [hc1, legOfCode_legCode]
    have : g = (e.1, Record.legD Cat K r starts i j o a) := by
      obtain ⟨g1, g2⟩ := g
      simp only at hfg h2
      rw [h2, ← hfg, hfe]
    rw [← this]
    exact hg

/-- **The readers of the expansion at the markers stand at the markers whose legs `starts` names**, other than the
outputs read forwards. -/
theorem read_iff_marker (r : Record) (starts : ℕ → ℕ → ℕ → Bool) (o : ℕ) :
    ((∃ a, (o, CExpr.read a) ∈ leavesFrom (Record.plusWith Cat starts K r).2 0) ∧
      ∃ e ∈ markers (Record.plusTagged Cat K r).2, e.1 = o) ↔
      ∃ e ∈ markers (Record.plusTagged Cat K r).2, e.1 = o ∧
        starts (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true ∧
        Record.fwdOut Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = false := by
  constructor
  · rintro ⟨⟨a, ha⟩, e, he, rfl⟩
    refine ⟨e, he, rfl, ?_⟩
    obtain ⟨a', ha'⟩ := marker_plusWith Cat K r starts he
    have := leavesFrom_eq_of_fst ha ha' rfl
    simp only [Prod.mk.injEq, true_and] at this
    revert this
    simp only [Record.legD, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg]
    split
    · intro h; cases h
    · split
      · rename_i h3 h4; intro; exact ⟨h4, by simpa using h3⟩
      · intro h; cases h
  · rintro ⟨e, he, rfl, hs, hf⟩
    obtain ⟨a, ha⟩ := marker_plusWith Cat K r starts he
    refine ⟨⟨P.X.letterOf a, ?_⟩, e, he, rfl⟩
    simpa [Record.legD, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg, hs, hf] using ha

/-- **The selections of the expansion at the outputs read forwards stand at the markers of those legs.** -/
theorem select_iff_marker (r : Record) (starts : ℕ → ℕ → ℕ → Bool) (o : ℕ) :
    ((∃ ls, (o, CExpr.select ls) ∈ leavesFrom (Record.plusWith Cat starts K r).2 0) ∧
      ∃ e ∈ markers (Record.plusTagged Cat K r).2, e.1 = o) ↔
      ∃ e ∈ markers (Record.plusTagged Cat K r).2, e.1 = o ∧
        Record.fwdOut Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true := by
  constructor
  · rintro ⟨⟨ls, hl⟩, e, he, rfl⟩
    refine ⟨e, he, rfl, ?_⟩
    obtain ⟨a, ha⟩ := marker_plusWith Cat K r starts he
    have := leavesFrom_eq_of_fst hl ha rfl
    simp only [Prod.mk.injEq, true_and] at this
    revert this
    simp only [Record.legD, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg]
    split
    · intro; assumption
    · split <;> intro h <;> cases h
  · rintro ⟨e, he, rfl, hf⟩
    obtain ⟨a, ha⟩ := marker_plusWith Cat K r starts he
    refine ⟨⟨[P.X.letterOf a], ?_⟩, e, he, rfl⟩
    simpa [Record.legD, PlusCatalogue.stdLegS, hf] using ha

theorem flatMap_eq_of_forall₂ {α β : Type} {Q : α → α → Prop} (g : α → List β) (hg : ∀ a b, Q a b → g a = g b) :
    ∀ {l l' : List α}, List.Forall₂ Q l l' → l.flatMap g = l'.flatMap g
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp only [List.flatMap_cons, hg _ _ h, flatMap_eq_of_forall₂ g hg t]

/-- **The selections of the expansion with readers** are those of the expansion with markers and the selections at
the outputs read forwards. -/
theorem selectLetters_plusWith (r : Record) (starts : ℕ → ℕ → ℕ → Bool) (x : ℕ × ℕ) :
    x ∈ selectLetters (Record.plusWith Cat starts K r).2 ↔ x ∈ selectLetters (Record.plusTagged Cat K r).2 ∨
      (x.2 = 0 ∧ ∃ e ∈ markers (Record.plusTagged Cat K r).2, e.1 = x.1 ∧
        Record.fwdOut Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true) := by
  unfold selectLetters
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, hx⟩
    rcases plusWith_leaf Cat K r starts hg with ⟨hgT, -⟩ | ⟨e, he, heq, a, h2⟩
    · exact Or.inl ⟨g, hgT, hx⟩
    · right
      rw [h2] at hx
      cases hf : Record.fwdOut Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2
      · cases hs : starts (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 <;>
          simp [Record.legD, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg, hf, hs] at hx
      · simp [Record.legD, PlusCatalogue.stdLegS, hf] at hx
        subst hx
        exact ⟨rfl, e, he, heq, hf⟩
  · rintro (⟨f, hf, hx⟩ | ⟨hx0, e, he, heq, hfo⟩)
    · have hrel := (plusWithG_legRel Cat K r (leg₁ := Cat.legTag r.program)
        (leg₂ := Record.legD Cat K r starts)).leaves (legPair_leaf Cat K r starts) 0
      unfold Record.plusTagged at hf
      obtain ⟨g, hg, hfg, hc⟩ := forall₂_mem_left_r1 hrel.2 hf
      rcases hc with ⟨h1, -⟩ | ⟨i, j, o, a, h1, -⟩
      · refine ⟨g, hg, ?_⟩
        rw [← h1, ← hfg]; exact hx
      · rw [h1] at hx; simp [PlusCatalogue.legTag] at hx
    · obtain ⟨a, ha⟩ := marker_plusWith Cat K r starts he
      refine ⟨_, ha, ?_⟩
      obtain ⟨x1, x2⟩ := x
      simp only at hx0 heq
      subst hx0 heq
      simp [Record.legD, PlusCatalogue.stdLegS, hfo]

/-- **A reader of the expansion `Record.plusWith Cat (Record.runStarts Cat K r) K r` at a leg**, at a letter: a reader
leaf at a marker, at its letter, or the selection at an output read forwards that starts a run. -/
def Record.ReaderD (r : Record) (y : ℕ × ℕ) : Prop :=
  y.2 = 0 ∧ (((∃ a, (y.1, CExpr.read a) ∈ leavesFrom (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 0) ∧
      ∃ e ∈ markers (Record.plusTagged Cat K r).2, e.1 = y.1) ∨
    ((∃ ls, (y.1, CExpr.select ls) ∈ leavesFrom (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 0) ∧
      ∃ e ∈ markers (Record.plusTagged Cat K r).2, e.1 = y.1 ∧
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true))

/-- **The readers of the expansion stand at the starts of the runs.** -/
theorem readerD_iff (r : Record) (y : ℕ × ℕ) : Record.ReaderD Cat K r y ↔ Record.RunStart Cat K r y := by
  unfold Record.ReaderD Record.RunStart
  obtain ⟨y1, y2⟩ := y
  constructor
  · rintro ⟨hy, h | ⟨-, e, he, hfst, hs⟩⟩
    · obtain ⟨e, he, hfst, hs, -⟩ := (read_iff_marker Cat K r _ y1).mp h
      simp only at hy ⊢
      exact ⟨e, he, by rw [hy, hfst], hs⟩
    · simp only at hy ⊢
      exact ⟨e, he, by rw [hy, hfst], hs⟩
  · rintro ⟨e, he, hy, hs⟩
    simp only [Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    refine ⟨rfl, ?_⟩
    cases hf : Record.fwdOut Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2
    · exact Or.inl ((read_iff_marker Cat K r _ e.1).mpr ⟨e, he, rfl, hs, hf⟩)
    · obtain ⟨⟨ls, hl⟩, -⟩ := (select_iff_marker Cat K r (Record.runStarts Cat K r) e.1).mpr ⟨e, he, rfl, hf⟩
      exact Or.inr ⟨⟨ls, hl⟩, e, he, rfl, hs⟩

/-- **(R1)**: under `Record.RunsArcs`, every run of the expansion with an auxiliary end carries exactly one reader of
`Record.plusWith Cat (Record.runStarts Cat K r) K r`, at the leg where its wire leaves its local tensor. -/
theorem runs_R1 (r : Record) (hA : Record.RunsArcs Cat K r) {x : ℕ × ℕ}
    (hx : RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a) :
    ∃! y, Record.ReaderD Cat K r y ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x y := by
  obtain ⟨y, ⟨hy, hl⟩, hu⟩ := hA.2.2 x hx haux
  exact ⟨y, ⟨(readerD_iff Cat K r y).mpr hy, hl⟩, fun y' ⟨hy', hl'⟩ => hu y' ⟨(readerD_iff Cat K r y').mp hy', hl'⟩⟩

/-- **Every reader leaf of `Record.plusWith Cat (Record.runStarts Cat K r) K r` at a marker stands at an auxiliary
leg.** -/
theorem read_aux (r : Record) {o : ℕ} {a : Fin P.R.letters}
    (h : (o, CExpr.read a) ∈ leavesFrom (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 0)
    (hm : ∃ e ∈ markers (Record.plusTagged Cat K r).2, e.1 = o) :
    ∃ e ∈ markers (Record.plusTagged Cat K r).2, e.1 = o ∧ Record.markerAux Cat K r e = true := by
  obtain ⟨e, he, hfst, hs, -⟩ := (read_iff_marker Cat K r _ o).mp ⟨⟨a, h⟩, hm⟩
  refine ⟨e, he, hfst, ?_⟩
  unfold Record.runStarts at hs
  unfold Record.markerAux
  exact (Bool.and_eq_true _ _).mp hs |>.2

open Classical in
/-- **The variable of the start of the run of the letter `k` of the node `i` of the program**: the variable, in
`Record.plusWith Cat (Record.runStarts Cat K r) K r`, of the reader on the run of an occurrence of that letter
(`0` where there is none). -/
def Record.runVar (r : Record) (i k : ℕ) : ℕ :=
  if h : ∃ y, Record.ReaderD Cat K r y ∧
      ∃ x, OccLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program i) k x ∧
        RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x y then
    varIndex (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 (Classical.choose h).1 + (Classical.choose h).2
  else 0

/-- **The variable of the start of a run** (with (R1) and (R3)): for an occurrence letter `x` of the letter `k` of the
node `i` of the program on a run with an auxiliary end, `Record.runVar` is the variable of the one reader of the
run. -/
theorem runVar_spec (r : Record) (hA : Record.RunsArcs Cat K r) (hR : Record.Ribbons Cat K r) {i k : ℕ}
    (hi : i < r.program.length) (hsh : ¬ Record.SharedLeaf K r i) {x : ℕ × ℕ}
    (hx : RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x)
    (hocc : OccLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program i) k x)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a) :
    ∃ y, Record.ReaderD Cat K r y ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x y ∧
      Record.runVar Cat K r i k = varIndex (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 y.1 + y.2 := by
  obtain ⟨y₀, ⟨hy₀, hl₀⟩, huniq⟩ := runs_R1 Cat K r hA hx haux
  have h : ∃ y, Record.ReaderD Cat K r y ∧
      ∃ x, OccLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program i) k x ∧
        RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x y :=
    ⟨y₀, hy₀, x, hocc, hl₀⟩
  refine ⟨y₀, hy₀, hl₀, ?_⟩
  unfold Record.runVar
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨hc, z, hz, hzl⟩ := Classical.choose_spec h
  have : Classical.choose h = y₀ :=
    huniq _ ⟨hc, Relation.EqvGen.trans _ _ _ (hR i hi hsh k x z hocc hz) hzl⟩
  rw [this]

end SymPlGH.Paper.Section14Record
