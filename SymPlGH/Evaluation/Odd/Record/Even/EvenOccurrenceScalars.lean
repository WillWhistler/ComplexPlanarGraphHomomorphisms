module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLedgers

/-!
# The proportionality coefficients of the occurrences, paid by the ledger

Lemma 14.37 (the line representatives and the occurrence factors of the ledger).

The rows of the occurrences at the lifts (`rowL`: a function of the right lift, the coupon, its label, the label of the
move, the twist, the selected input and output words and the column) are fixed before the ledger is chosen. Over a
finite group of lifts they take finitely many values (`couponRows`, `couponRows_finite`): every coupon, label, lift,
move label, twist and column is allowed, and every pair of selected words over the input and output words of the
coupon, whose lengths the coupon fixes. Against a nonzero representative a row has at most one proportionality
coefficient, so the nonzero coefficients of finitely many rows against all the representatives form a finite set
(`rowScales`, `rowScales_finite`), with no choice of pivot and no condition on repeated lines; those of the rows of
the occurrences are `couponScales` (`couponScales_finite`). The conjugates of finitely many nonzero numbers are
finitely many and nonzero (`RecordDatum.conj_image_finite`).

The tables are built on a ledger whose values contain these coefficients and their conjugates with the factors of the
tables (`couponLedgerFactors`, `probeTablesWithCouponScales_of_ledger`; one such ledger exists,
`exists_probeTablesWithCouponScales`), at the representatives of the returned row evaluator: these are the given
representatives themselves, so a coefficient is never changed by a rescaling of a representative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.UnitEquation

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} {n : ℕ}
  {S : CouponSignature n} {H : Type} {readers : Fin n → ℕ}

variable (R) in
/-- **The conjugates of finitely many nonzero numbers** are finitely many and nonzero. -/
theorem RecordDatum.conj_image_finite {F : Set L.K} (hF : F.Finite) (h0 : (0 : L.K) ∉ F) :
    (R.conj '' F).Finite ∧ (0 : L.K) ∉ R.conj '' F :=
  ⟨hF.image _, fun ⟨_, hc, e⟩ => h0 ((map_eq_zero R.conj).mp e ▸ hc)⟩

/-- The selected words over a word are finitely many. -/
theorem selections_finite (w : List (Fin n)) :
    Finite {tu : List (Σ a : Fin n, Fin (readers a)) // tu.map Sigma.fst = w} := by
  have hs : {tu : List (Σ a : Fin n, Fin (readers a)) | tu.map Sigma.fst = w}.Finite := by
    apply (List.finite_length_eq _ w.length).subset
    intro tu htu
    change tu.length = w.length
    simpa only [List.length_map] using congrArg List.length htu
  exact hs.to_subtype

/-- **The proportionality coefficients of a set of rows** against the representatives `rep`: the nonzero `c` with a
row of the set equal to `c` times a representative. -/
def rowScales {m : ℕ} (rows : Set M.FullRow) (rep : Fin m → M.FullRow) : Set L.K :=
  {c | c ≠ 0 ∧ ∃ x ∈ rows, ∃ r, x = c • rep r}

/-- **The proportionality coefficients of finitely many rows are finitely many and nonzero**: a row has at most one
coefficient against a nonzero representative, whatever the repetitions among the representatives. -/
theorem rowScales_finite {m : ℕ} {rows : Set M.FullRow} (hrows : rows.Finite) (rep : Fin m → M.FullRow)
    (hne : ∀ r, rep r ≠ 0) : (rowScales rows rep).Finite ∧ (0 : L.K) ∉ rowScales rows rep := by
  refine ⟨?_, fun h => h.1 rfl⟩
  let A (x : M.FullRow) (r : Fin m) := {c : L.K | x = c • rep r}
  have small (x : M.FullRow) (r : Fin m) : (A x r).Subsingleton := by
    intro a ha b hb
    exact smul_left_injective L.K (hne r) (Eq.trans (Eq.symm ha) hb)
  have fin := hrows.biUnion (fun x _ => Set.finite_iUnion fun r => (small x r).finite)
  apply fin.subset
  rintro c ⟨_, x, hx, r, e⟩
  exact Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_iUnion.mpr ⟨r, e⟩⟩

variable (rowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow)

/-- **The rows of the occurrences at every key**: at every coupon, label, right lift, label of the move, twist and
column, and at every pair of selected words over the input and output words of the coupon. The output selected word of
a legal occurrence is one of them, so no decision of which keys are realised enters. -/
def couponRows : Set M.FullRow :=
  ⋃ (k : Fin S.coupons) (ρ : H) (g : R.Perms) (h : R.Perms) (s : H)
    (u : {u : List (Σ a : Fin n, Fin (readers a)) // u.map Sigma.fst = S.input k})
    (v : {v : List (Σ a : Fin n, Fin (readers a)) // v.map Sigma.fst = S.output k})
    (j : Fin M.blocks), {rowL ρ (Expr.coupon k) g h s u.val v.val u.property v.property j}

/-- The row of an occurrence at a key is one of the rows of the occurrences. -/
theorem mem_couponRows (k : Fin S.coupons) (ρ : H) (g h : R.Perms) (s : H)
    (tu tv : List (Σ a : Fin n, Fin (readers a))) (eu : tu.map Sigma.fst = S.input k)
    (ev : tv.map Sigma.fst = S.output k) (j : Fin M.blocks) :
    rowL ρ (Expr.coupon k) g h s tu tv eu ev j ∈ couponRows rowL := by
  simp only [couponRows, Set.mem_iUnion]
  exact ⟨k, ρ, g, h, s, ⟨tu, eu⟩, ⟨tv, ev⟩, j, rfl⟩

/-- **The rows of the occurrences are finitely many** over a finite group of lifts. -/
theorem couponRows_finite [Finite H] : (couponRows rowL).Finite := by
  unfold couponRows
  refine Set.finite_iUnion fun k => ?_
  have := selections_finite (readers := readers) (S.input k)
  have := selections_finite (readers := readers) (S.output k)
  repeat' (apply Set.finite_iUnion; intro)
  exact Set.finite_singleton _

/-- **The proportionality coefficients of the occurrences**: the nonzero `c` with a row of an occurrence equal to `c`
times a representative. -/
def couponScales {m : ℕ} (rep : Fin m → M.FullRow) : Set L.K :=
  {c | c ≠ 0 ∧ ∃ x ∈ couponRows rowL, ∃ r, x = c • rep r}

/-- **The proportionality coefficients of the occurrences are finitely many and nonzero**: a row has at most one
coefficient against a nonzero representative, whatever the repetitions among the representatives. -/
theorem couponScales_finite [Finite H] {m : ℕ} (rep : Fin m → M.FullRow) (hne : ∀ r, rep r ≠ 0) :
    (couponScales rowL rep).Finite ∧ (0 : L.K) ∉ couponScales rowL rep :=
  rowScales_finite (couponRows_finite rowL) rep hne

/-- **The factors of the tables with the proportionality coefficients of the occurrences**: the factors of the five
tables (`probeLedgerFactors`), the proportionality coefficients of the rows of the occurrences against the given
representatives and their conjugates. -/
def couponLedgerFactors (hsize : ∀ b, 0 < M.size b) {m : ℕ} (rep : Fin m → M.FullRow) {np : ℕ}
    (prep : Fin np → M.PRow) (word : Fin np → List (Fin R.letters)) (outLeft : Fin np → Fin M.blocks) {nL : ℕ}
    (lrep : Fin nL → M.LMat) (lout : Fin nL → List (Fin R.letters)) : Set L.K :=
  probeLedgerFactors M hsize rep prep word outLeft lrep lout ∪ couponScales rowL rep ∪ R.conj '' couponScales rowL rep

/-- The factors of the tables with the proportionality coefficients are finitely many and nonzero. -/
theorem couponLedgerFactors_finite [Finite H] (hsize : ∀ b, 0 < M.size b) {m : ℕ} (rep : Fin m → M.FullRow)
    (hrep : ∀ r, rep r ≠ 0) {np : ℕ} (prep : Fin np → M.PRow) (hprep : ∀ r, prep r ≠ 0)
    (word : Fin np → List (Fin R.letters)) (outLeft : Fin np → Fin M.blocks) {nL : ℕ} (lrep : Fin nL → M.LMat)
    (lout : Fin nL → List (Fin R.letters)) :
    (couponLedgerFactors rowL hsize rep prep word outLeft lrep lout).Finite ∧
      (0 : L.K) ∉ couponLedgerFactors rowL hsize rep prep word outLeft lrep lout := by
  obtain ⟨hfin, hzero⟩ := couponScales_finite rowL rep hrep
  obtain ⟨hcfin, hczero⟩ := R.conj_image_finite hfin hzero
  refine ⟨((probeLedgerFactors_finite M hsize rep hrep prep hprep word outLeft lrep lout).union hfin).union hcfin, ?_⟩
  rintro ((h | h) | h)
  · exact zero_not_mem_probeLedgerFactors M hsize rep prep word outLeft lrep lout h
  · exact hzero h
  · exact hczero h

end SymPlGH.Evaluation.Odd.Record
