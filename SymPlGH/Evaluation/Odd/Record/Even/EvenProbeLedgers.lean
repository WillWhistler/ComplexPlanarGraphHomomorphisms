module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeTables
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTablesLedgers
public import SymPlGH.Evaluation.Odd.Record.ReducedFamily

/-!
# The tables of the probe constructor from ledgers of their factors

Lemma 14.37 (the transition tables give the value of each local multilinear map as `0` or `c v'` with `c` a
nonzero number and `v'` a representative; for every probe column, the fixed closure `Λ_N` is applied to every
representative; the group of the ledger).

At fixed representatives of the probe rows, of the local matrices and of the full rows, the nonzero factors of the
composite and tensor tables of the probe constructor (`probeTableFactors`) and of the read-off table
(`readTableFactors`) are finitely many. When they are values of a ledger, the tables are built by choice
(`ProbeTables.ofLedgers`, `ReadTables.ofLedgers`), as the tables of the row evaluator (`EvenTables.ofLedgers`): on a
ledger whose values contain the factors of the five tables (`probeLedgerFactors`) the tables exist with the given
representatives (`probeTables_of_ledger`), and one faithful scalar ledger in the units of a finite set of primes covers
these factors together with any further finite list of constants (`exists_probeTables`). The probe representatives of
the tables are the given ones, so the tables are reduced (`ReducedLinesP`, Lemma 14.37: one representative of every
line) when the given representatives are (`probeTables_of_ledgerR`); every bank of nonzero probe rows has a reduced
sub-bank with the same lines (`exists_reducedLinesP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker
open SymPlGH.UnitEquation

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The representatives of a bank of probe rows span distinct lines** (Lemma 14.37: one representative of every
line). -/
abbrev ReducedLinesP {M : MoritaLines R laws} {n : ℕ} (rep : Fin n → M.PRow) : Prop := ReducedFamily L.K rep

/-- **Every bank of nonzero probe rows has a reduced sub-bank with the same lines** (Lemma 14.37): the least
representative of every line (`exists_reducedSubfamily`), every representative a nonzero multiple of one of the
sub-bank. -/
theorem exists_reducedLinesP {M : MoritaLines R laws} {n : ℕ} (rep : Fin n → M.PRow) (hne : ∀ r, rep r ≠ 0) :
    ∃ (n' : ℕ) (ι : Fin n' → Fin n), ReducedLinesP (rep ∘ ι) ∧
      ∀ r, ∃ (r' : Fin n') (s : L.K), s ≠ 0 ∧ rep r = s • rep (ι r') :=
  exists_reducedSubfamily L.K rep hne

section Entry

variable {M : MoritaLines R laws} {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ) {n : ℕ} (rep : Fin n → M.PRow)

open Classical in
/-- The table entry of a probe row: zero, a ledger with a representative, or undefined. -/
def probeEntry (v : M.PRow)
    (hled : ∀ (s : L.K) (r : Fin n), s ≠ 0 → v = s • rep r → ∃ g : Λ, ((val g : L.Kˣ) : L.K) = s) :
    Option (Option (Λ × Fin n)) :=
  if v = 0 then some none
  else if h : ∃ (s : L.K) (r : Fin n), s ≠ 0 ∧ v = s • rep r then
    some (some (Classical.choose (hled (Classical.choose h) (Classical.choose (Classical.choose_spec h))
        (Classical.choose_spec (Classical.choose_spec h)).1 (Classical.choose_spec (Classical.choose_spec h)).2),
      Classical.choose (Classical.choose_spec h)))
  else none

/-- A probe row with entry `some none` is zero. -/
theorem probeEntry_zero (v : M.PRow) (hled) (h : probeEntry val rep v hled = some none) : v = 0 := by
  by_cases h1 : v = 0
  · exact h1
  · simp only [probeEntry, h1, ↓reduceIte] at h
    split at h <;> simp at h

/-- A probe row with entry `some (some (g, r))` is `g` times the representative row `r`. -/
theorem probeEntry_line (v : M.PRow) (hled) (g : Λ) (r : Fin n)
    (h : probeEntry val rep v hled = some (some (g, r))) : v = ((val g : L.Kˣ) : L.K) • rep r := by
  by_cases h1 : v = 0
  · simp [probeEntry, h1] at h
  · simp only [probeEntry, h1, ↓reduceIte] at h
    by_cases h2 : ∃ (s : L.K) (r : Fin n), s ≠ 0 ∧ v = s • rep r
    · rw [dite_eq_left h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hg, hr⟩ := h
      have spec := Classical.choose_spec (Classical.choose_spec h2)
      have gspec := Classical.choose_spec (hled (Classical.choose h2)
        (Classical.choose (Classical.choose_spec h2)) spec.1 spec.2)
      rw [← hg, ← hr, gspec]
      exact spec.2
    · rw [dite_eq_right h2] at h
      simp at h

/-- The probe entry of a row in the lines is defined. -/
theorem probeEntry_defined (v : M.PRow) (hled) (h : InLinesP rep v) : probeEntry val rep v hled ≠ none := by
  unfold probeEntry
  split_ifs with h1 h2
  · simp
  · simp
  · rcases h with h | h
    · exact absurd h h1
    · exact absurd h h2

end Entry

/-- The factor of a probe row on a nonzero multiple of another, read at a nonzero coordinate. -/
theorem prow_factor_eq_div {M : MoritaLines R laws} {v u : M.PRow} {s : L.K} (e : v = s • u)
    {p : Σ w : List (Fin R.letters), M.BasisIdx w} {o q : M.UnitIdx} (hi : u p o q ≠ 0) : s = v p o q / u p o q := by
  rw [e, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- **The nonzero factors of the composite and tensor tables of the probe constructor** at the representatives. -/
def probeTableFactors (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) {n nL : ℕ} (rep : Fin n → M.PRow)
    (word : Fin n → List (Fin R.letters)) (outLeft : Fin n → Fin M.blocks) (lrep : Fin nL → M.LMat)
    (lout : Fin nL → List (Fin R.letters)) : Set L.K :=
  {s | s ≠ 0 ∧
    ((∃ (a : Fin nL) (r r' : Fin n), M.compP (lout a) (lrep a) (rep r) = s • rep r') ∨
      (∃ r r' r'' : Fin n, M.tensP hsize (word r) (word r') (outLeft r') (rep r) (rep r') = s • rep r''))}

/-- A nonzero probe row has a nonzero coordinate. -/
theorem exists_prow_ne {M : MoritaLines R laws} {v : M.PRow} (hv : v ≠ 0) :
    ∃ i : (Σ w : List (Fin R.letters), M.BasisIdx w) × M.UnitIdx × M.UnitIdx, v i.1 i.2.1 i.2.2 ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (funext fun p => funext fun o => funext fun q => h ⟨p, o, q⟩)

/-- **The table factors of the probe constructor are finitely many.** -/
theorem probeTableFactors_finite (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) {n nL : ℕ}
    (rep : Fin n → M.PRow) (hrep : ∀ r, rep r ≠ 0) (word : Fin n → List (Fin R.letters))
    (outLeft : Fin n → Fin M.blocks) (lrep : Fin nL → M.LMat) (lout : Fin nL → List (Fin R.letters)) :
    (probeTableFactors M hsize rep word outLeft lrep lout).Finite := by
  classical
  choose i hi using fun r => exists_prow_ne (hrep r)
  let f₁ : Fin nL × Fin n × Fin n → L.K := fun t =>
    M.compP (lout t.1) (lrep t.1) (rep t.2.1) (i t.2.2).1 (i t.2.2).2.1 (i t.2.2).2.2 /
      rep t.2.2 (i t.2.2).1 (i t.2.2).2.1 (i t.2.2).2.2
  let f₂ : Fin n × Fin n × Fin n → L.K := fun t =>
    M.tensP hsize (word t.1) (word t.2.1) (outLeft t.2.1) (rep t.1) (rep t.2.1) (i t.2.2).1 (i t.2.2).2.1
        (i t.2.2).2.2 /
      rep t.2.2 (i t.2.2).1 (i t.2.2).2.1 (i t.2.2).2.2
  refine ((Set.finite_range f₁).union (Set.finite_range f₂)).subset ?_
  rintro s ⟨_, (⟨a, r, r', e⟩ | ⟨r, r', r'', e⟩)⟩
  · exact Or.inl ⟨⟨a, r, r'⟩, (prow_factor_eq_div e (hi r')).symm⟩
  · exact Or.inr ⟨⟨r, r', r''⟩, (prow_factor_eq_div e (hi r'')).symm⟩

/-- **The tables of the probe constructor from representatives whose table factors are ledgers** (Lemma 14.37). -/
def ProbeTables.ofLedgers (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) {Λ : Type} [CommGroup Λ]
    (val : Λ →* L.Kˣ) (n : ℕ) (rep : Fin n → M.PRow) (hrep : ∀ r, rep r ≠ 0) (word : Fin n → List (Fin R.letters))
    (outLeft : Fin n → Fin M.blocks)
    (hsupp : ∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), rep r p o q ≠ 0 →
      p.1 = word r ∧ o.1 = outLeft r)
    (nL : ℕ) (lrep : Fin nL → M.LMat) (lout : Fin nL → List (Fin R.letters))
    (hled : ∀ s ∈ probeTableFactors M hsize rep word outLeft lrep lout, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = s) :
    ProbeTables M hsize Λ val where
  n := n
  rep := rep
  rep_ne := hrep
  word := word
  outLeft := outLeft
  rep_support := hsupp
  nL := nL
  lrep := lrep
  lout := lout
  comp a r := probeEntry val rep (M.compP (lout a) (lrep a) (rep r))
    (fun s r' hs e => hled s ⟨hs, Or.inl ⟨a, r, r', e⟩⟩)
  comp_zero _ _ h := probeEntry_zero val rep _ _ h
  comp_line _ _ g r' h := probeEntry_line val rep _ _ g r' h
  comp_defined _ _ h := probeEntry_defined val rep _ _ h
  tens r r' := probeEntry val rep (M.tensP hsize (word r) (word r') (outLeft r') (rep r) (rep r'))
    (fun s r'' hs e => hled s ⟨hs, Or.inr ⟨r, r', r'', e⟩⟩)
  tens_zero _ _ h := probeEntry_zero val rep _ _ h
  tens_line _ _ g r'' h := probeEntry_line val rep _ _ g r'' h
  tens_defined _ _ h := probeEntry_defined val rep _ _ h

/-- **The nonzero factors of the read-off table** at the representatives of the probe rows and of the full rows. -/
def readTableFactors (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) {n nT : ℕ} (rep : Fin n → M.PRow)
    (trep : Fin nT → M.FullRow) : Set L.K :=
  {s | s ≠ 0 ∧ ∃ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) (r : Fin n) (r' : Fin nT),
    M.readRow hsize [x] rfl c (rep r) = s • trep r'}

/-- **The read-off factors are finitely many.** -/
theorem readTableFactors_finite (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) {n nT : ℕ}
    (rep : Fin n → M.PRow) (trep : Fin nT → M.FullRow) (htrep : ∀ r, trep r ≠ 0) :
    (readTableFactors M hsize rep trep).Finite := by
  classical
  choose i hi using fun r => Function.ne_iff.mp (htrep r)
  let f : (Σ a : Fin R.letters, Fin (R.readerCount a)) × Fin M.blocks × Fin n × Fin nT → L.K := fun t =>
    M.readRow hsize [t.1] rfl t.2.1 (rep t.2.2.1) (i t.2.2.2) / trep t.2.2.2 (i t.2.2.2)
  refine (Set.finite_range f).subset ?_
  rintro s ⟨_, x, c, r, r', e⟩
  exact ⟨⟨x, c, r, r'⟩, (fullRow_factor_eq_div e (hi r')).symm⟩

/-- **The read-off table from representatives whose read-off factors are ledgers** (Lemma 14.37). -/
def ReadTables.ofLedgers {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
    {val : Λ →* L.Kˣ} (P : ProbeTables M hsize Λ val) (T : EvenTables M hsize Λ val)
    (hled : ∀ s ∈ readTableFactors M hsize P.rep T.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = s) :
    ReadTables P T where
  rd x c r := fullEntry val T.rep (M.readRow hsize [x] rfl c (P.rep r))
    (fun s r' hs e => hled s ⟨hs, x, c, r, r', e⟩)
  rd_zero _ _ _ h := fullEntry_zero val T.rep _ _ h
  rd_line _ _ _ g r' h := fullEntry_line val T.rep _ _ g r' h
  rd_defined _ _ _ h := fullEntry_defined val T.rep _ _ h

/-- **The factors of the tables of the row evaluator and of the probe constructor, with the read-off table**: the
nonzero factors of the composite, tensor and root tables of the full rows, of the composite and tensor tables of the
probe rows and of the read-off table. -/
def probeLedgerFactors (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) {n : ℕ} (rep : Fin n → M.FullRow)
    {np : ℕ} (prep : Fin np → M.PRow) (word : Fin np → List (Fin R.letters)) (outLeft : Fin np → Fin M.blocks)
    {nL : ℕ} (lrep : Fin nL → M.LMat) (lout : Fin nL → List (Fin R.letters)) : Set L.K :=
  evenTableFactors M hsize rep ∪ probeTableFactors M hsize prep word outLeft lrep lout ∪
    readTableFactors M hsize prep rep

/-- The factors of the five tables are finitely many. -/
theorem probeLedgerFactors_finite (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) {n : ℕ}
    (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0) {np : ℕ} (prep : Fin np → M.PRow) (hprep : ∀ r, prep r ≠ 0)
    (word : Fin np → List (Fin R.letters)) (outLeft : Fin np → Fin M.blocks) {nL : ℕ} (lrep : Fin nL → M.LMat)
    (lout : Fin nL → List (Fin R.letters)) :
    (probeLedgerFactors M hsize rep prep word outLeft lrep lout).Finite :=
  ((evenTableFactors_finite M hsize rep hrep).union
    (probeTableFactors_finite M hsize prep hprep word outLeft lrep lout)).union
    (readTableFactors_finite M hsize prep rep hrep)

/-- The factors of the five tables are nonzero. -/
theorem zero_not_mem_probeLedgerFactors (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) {n : ℕ}
    (rep : Fin n → M.FullRow) {np : ℕ} (prep : Fin np → M.PRow) (word : Fin np → List (Fin R.letters))
    (outLeft : Fin np → Fin M.blocks) {nL : ℕ} (lrep : Fin nL → M.LMat) (lout : Fin nL → List (Fin R.letters)) :
    (0 : L.K) ∉ probeLedgerFactors M hsize rep prep word outLeft lrep lout := by
  rintro ((h | h) | h)
  · exact h.1 rfl
  · exact h.1 rfl
  · exact h.1 rfl

/-- **The tables of the row evaluator and of the probe constructor, with the read-off table, on a given ledger**
(Lemma 14.37): for nonzero representatives of the full rows, of the probe rows and given local
matrices, and a ledger whose values contain the factors of the five tables, the tables with this ledger whose
representatives of the full rows are the given ones, whose probe representatives include the given ones and whose local
representatives include the given local matrices; the lines of the row evaluator contain the read-offs of the probe
representatives when the given full rows do. The probe representatives are the given ones, so they span distinct lines
when the given ones do. -/
theorem probeTables_of_ledgerR (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b)
    (n : ℕ) (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0)
    (inBlock outCol : Fin n → Fin M.blocks) (hin : ∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r)
    (hout : ∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r)
    (np : ℕ) (prep : Fin np → M.PRow) (hprep : ∀ r, prep r ≠ 0) (word : Fin np → List (Fin R.letters))
    (outLeft : Fin np → Fin M.blocks)
    (hsupp : ∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), prep r p o q ≠ 0 →
      p.1 = word r ∧ o.1 = outLeft r)
    (nL : ℕ) (lrep : Fin nL → M.LMat) (lout : Fin nL → List (Fin R.letters))
    (hread : ∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) (r : Fin np),
      InLines rep (M.readRow hsize [x] rfl c (prep r)))
    {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ)
    (hled : ∀ s ∈ probeLedgerFactors M hsize rep prep word outLeft lrep lout, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = s) :
    ∃ (T : EvenTables M hsize Λ val) (P : ProbeTables M hsize Λ val) (_ : ReadTables P T),
      (∀ x, InLines rep x → InLines T.rep x) ∧ (∀ r' : Fin T.n, ∃ r, T.rep r' = rep r) ∧
        (∀ r, ∃ r' : Fin P.n, P.rep r' = prep r) ∧
        (∀ a : Fin nL, ∃ a' : Fin P.nL, P.lrep a' = lrep a ∧ P.lout a' = lout a) ∧
        (∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) (r : Fin P.n),
          InLines T.rep (M.readRow hsize [x] rfl c (P.rep r))) ∧ (ReducedLinesP prep → ReducedLinesP P.rep) := by
  let T := EvenTables.ofLedgers M hsize val n rep hrep inBlock outCol hin hout
    (fun s hs => hled s (Or.inl (Or.inl hs)))
  let P := ProbeTables.ofLedgers M hsize val np prep hprep word outLeft hsupp nL lrep lout
    (fun s hs => hled s (Or.inl (Or.inr hs)))
  exact ⟨T, P, ReadTables.ofLedgers P T (fun s hs => hled s (Or.inr hs)), fun x hx => hx, fun r' => ⟨r', rfl⟩,
    fun r => ⟨r, rfl⟩, fun a => ⟨a, rfl, rfl⟩, fun x c r => hread x c r, fun h => h⟩

end SymPlGH.Evaluation.Odd.Record
