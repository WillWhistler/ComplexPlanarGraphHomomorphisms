module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenOccurrenceScalars

/-!
# The rows of the row evaluator read off the probe representatives

Lemma 14.37 (for every probe column, the fixed closure `Λ_N` is applied to every representative).

The read-off of a probe row at the input lines of a one-letter word `[s]` at a column `c` (`MoritaLines.readRow`) is a
full row at one input block, the left block of `[s]` at `c` (`MoritaLines.readRow_ne_zero`). When the probe row sits at
one output column, so does its read-off. Hence:

* `exists_fullRows_readOff`: a finite family of full rows, each at one input block and one output column, is enlarged by
  the nonzero read-offs of finitely many probe representatives, each at one output column; the enlarged family keeps the
  lines of the given one and contains the lines of every read-off.
* `exists_probeTables_readOff_factors`: a finite set of nonzero numbers such that on every ledger whose values contain
  it there are the tables of the row evaluator, of the probe constructor and of the read-off
  (`probeTablesWithCouponScales_of_ledger` at the enlarged family), the lines of the row evaluator containing the
  read-offs of the probe representatives, for probe representatives at one output column each; the ledger values
  contain the proportionality coefficients of the rows of the occurrences against the representatives of the row
  evaluator, and their conjugates. One ledger covers the set together with further constants
  (`exists_probeTables_readOff`). The probe representatives of the tables are the given ones, so the tables are reduced
  when the given representatives are (`exists_probeTables_readOff_factorsR`).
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

namespace MoritaLines

variable {M : MoritaLines R laws} (hsize : ∀ b, 0 < M.size b)

/-- **A nonzero entry of a read-off** sits at the left block of the input word at the column, and at a nonzero entry of
the probe row with the same output indices. -/
theorem readRow_ne_zero {u : List (Fin R.letters)} (su : SelWord R) (eu : su.letters = u) (c : Fin M.blocks)
    (G : M.PRow) (q : M.UnitIdx × (M.UnitIdx × M.UnitIdx)) (h : M.readRow hsize su eu c G q ≠ 0) :
    M.leftOf su c = some q.1.1 ∧ ∃ p, G p q.2.1 q.2.2 ≠ 0 := by
  unfold readRow at h
  split_ifs at h with hb
  · exact ⟨hb, _, h⟩
  · exact absurd rfl h

end MoritaLines

/-- **The full rows enlarged by the read-offs of the probe representatives** (Lemma 14.37): a finite
family of nonzero full rows, each at one input block and one output column, and finitely many probe rows, each at one
output column, give a finite family of nonzero full rows, each at one input block and one output column, whose lines
contain those of the given family and every read-off of the probe rows at the input lines of a one-letter word. -/
theorem exists_fullRows_readOff (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b)
    (n : ℕ) (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0)
    (inBlock outCol : Fin n → Fin M.blocks) (hin : ∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r)
    (hout : ∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r)
    (np : ℕ) (prep : Fin np → M.PRow) (pcol : Fin np → Fin M.blocks)
    (hpcol : ∀ r p o q, prep r p o q ≠ 0 → q.1 = pcol r) :
    ∃ (n' : ℕ) (rep' : Fin n' → M.FullRow) (inBlock' outCol' : Fin n' → Fin M.blocks), (∀ r, rep' r ≠ 0) ∧
      (∀ r q, rep' r q ≠ 0 → q.1.1 = inBlock' r) ∧ (∀ r q, rep' r q ≠ 0 → q.2.2.1 = outCol' r) ∧
      (∀ x, InLines rep x → InLines rep' x) ∧
      ∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) (r : Fin np),
        InLines rep' (M.readRow hsize [x] rfl c (prep r)) := by
  classical
  let f : (Σ a : Fin R.letters, Fin (R.readerCount a)) × Fin M.blocks × Fin np → M.FullRow :=
    fun t => M.readRow hsize [t.1] rfl t.2.1 (prep t.2.2)
  obtain ⟨m, rr, hrr, hmem, hbank⟩ := exists_bank_of_fintype_mem f
  choose ix hix using hmem
  refine ⟨n + m, Fin.append rep rr,
    Fin.append inBlock (fun i => (M.leftOf [(ix i).1] (ix i).2.1).getD (ix i).2.1),
    Fin.append outCol (fun i => pcol (ix i).2.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    refine Fin.addCases (fun r => ?_) (fun i => ?_) r
    · rw [Fin.append_left]
      exact hrep r
    · rw [Fin.append_right]
      exact hrr i
  · intro r
    refine Fin.addCases (fun r => ?_) (fun i => ?_) r
    · intro q hq
      rw [Fin.append_left] at hq ⊢
      exact hin r q hq
    · intro q hq
      rw [Fin.append_right] at hq ⊢
      rw [hix i] at hq
      obtain ⟨hb, -⟩ := MoritaLines.readRow_ne_zero hsize _ _ _ _ q hq
      rw [hb, Option.getD_some]
  · intro r
    refine Fin.addCases (fun r => ?_) (fun i => ?_) r
    · intro q hq
      rw [Fin.append_left] at hq ⊢
      exact hout r q hq
    · intro q hq
      rw [Fin.append_right] at hq ⊢
      rw [hix i] at hq
      obtain ⟨-, p, hp⟩ := MoritaLines.readRow_ne_zero hsize _ _ _ _ q hq
      exact hpcol _ p q.2.1 q.2.2 hp
  · rintro x (h | ⟨s, r, hs, e⟩)
    · exact Or.inl h
    · refine Or.inr ⟨s, Fin.castAdd m r, hs, ?_⟩
      rw [Fin.append_left]
      exact e
  · intro x c r
    have hb := hbank (x, c, r) 1
    rw [one_smul] at hb
    rcases hb with h | ⟨s, i, hs, e⟩
    · exact Or.inl h
    · refine Or.inr ⟨s, Fin.natAdd n i, hs, ?_⟩
      rw [Fin.append_right]
      exact e

/-- **The factors of the tables with the read-offs of the probe representatives, paying the coefficients of a finite
set of rows** (Lemma 14.37, with the occurrence factors of the ledger): as
`exists_probeTables_readOff_factorsR`, the ledger paying moreover the proportionality coefficients of the rows of a
finite set `rows` against the representatives of the row evaluator. The representatives of the row evaluator are fixed
before the ledger, so these coefficients are finitely many numbers fixed with the factors. -/
theorem exists_probeTables_readOff_factorsRows (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b)
    {nT : ℕ} {S : CouponSignature nT} {H : Type} [Finite H] {readers : Fin nT → ℕ}
    (rowL : H → ∀ {u v : List (Fin nT)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
      ∀ tu tv : List (Σ a : Fin nT, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
        Fin M.blocks → M.FullRow)
    (n : ℕ) (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0)
    (inBlock outCol : Fin n → Fin M.blocks) (hin : ∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r)
    (hout : ∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r)
    (np : ℕ) (prep : Fin np → M.PRow) (hprep : ∀ r, prep r ≠ 0) (word : Fin np → List (Fin R.letters))
    (outLeft pcol : Fin np → Fin M.blocks)
    (hsupp : ∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), prep r p o q ≠ 0 →
      p.1 = word r ∧ o.1 = outLeft r ∧ q.1 = pcol r)
    (nL : ℕ) (lrep : Fin nL → M.LMat) (lout : Fin nL → List (Fin R.letters)) (rows : Set M.FullRow)
    (hrows : rows.Finite) :
    ∃ F : Set L.K, F.Finite ∧ (0 : L.K) ∉ F ∧ ∀ {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ),
      (∀ s ∈ F, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = s) →
      ∃ (T : EvenTables M hsize Λ val) (P : ProbeTables M hsize Λ val) (_ : ReadTables P T),
        (∀ c ∈ couponScales rowL T.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
        (∀ c ∈ couponScales rowL T.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = R.conj c) ∧
        (∀ c ∈ rowScales rows T.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
        (∀ x, InLines rep x → InLines T.rep x) ∧ (∀ r, ∃ r' : Fin P.n, P.rep r' = prep r) ∧
          (∀ a : Fin nL, ∃ a' : Fin P.nL, P.lrep a' = lrep a ∧ P.lout a' = lout a) ∧
          (∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) (r : Fin P.n),
            InLines T.rep (M.readRow hsize [x] rfl c (P.rep r))) ∧ (ReducedLinesP prep → ReducedLinesP P.rep) := by
  obtain ⟨n', rep', inBlock', outCol', hrep', hin', hout', hsub, hread⟩ :=
    exists_fullRows_readOff M hsize n rep hrep inBlock outCol hin hout np prep pcol
      (fun r p o q h => (hsupp r p o q h).2.2)
  obtain ⟨hfin, hzero⟩ := couponLedgerFactors_finite rowL hsize rep' hrep' prep hprep word outLeft lrep lout
  obtain ⟨hfinR, -⟩ := rowScales_finite hrows rep' hrep'
  refine ⟨_ ∪ rowScales rows rep', hfin.union hfinR, fun h => h.elim hzero fun h => h.1 rfl, fun val hled => ?_⟩
  obtain ⟨T, P, Rd, hT, hTrep, hP, hPl, hR, hred⟩ :=
    probeTables_of_ledgerR M hsize n' rep' hrep' inBlock' outCol' hin' hout' np prep hprep word outLeft
      (fun r p o q h => ⟨(hsupp r p o q h).1, (hsupp r p o q h).2.1⟩) nL lrep lout hread val
      fun s hs => hled s (Or.inl (Or.inl (Or.inl hs)))
  -- the coefficients of the occurrences against the representatives of the row evaluator
  have hsc : ∀ c ∈ couponScales rowL T.rep, c ∈ couponScales rowL rep' := by
    rintro c ⟨hc, x, hx, r', e⟩
    obtain ⟨r, hr⟩ := hTrep r'
    exact ⟨hc, x, hx, r, by rw [e, hr]⟩
  -- the coefficients of the given rows against the representatives of the row evaluator
  have hsr : ∀ c ∈ rowScales rows T.rep, c ∈ rowScales rows rep' := by
    rintro c ⟨hc, x, hx, r', e⟩
    obtain ⟨r, hr⟩ := hTrep r'
    exact ⟨hc, x, hx, r, by rw [e, hr]⟩
  exact ⟨T, P, Rd, fun c hc => hled c (Or.inl (Or.inl (Or.inr (hsc c hc)))),
    fun c hc => hled (R.conj c) (Or.inl (Or.inr ⟨c, hsc c hc, rfl⟩)), fun c hc => hled c (Or.inr (hsr c hc)),
    fun x hx => hT x (hsub x hx), hP, hPl, hR, hred⟩

end SymPlGH.Evaluation.Odd.Record
