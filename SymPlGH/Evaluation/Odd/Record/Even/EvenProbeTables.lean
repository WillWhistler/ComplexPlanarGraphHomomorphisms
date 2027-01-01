module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeRows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalSteps

/-!
# The tables of the probe constructor

Lemma 14.37 (for each port type, enlarged ports included, and each column `(a, c)`, the bank of lines that
the rows realised at that column span; the transition tables: for each node of kind F and each tuple of
representatives realised together at one node of some instance, the value of the local multilinear map of the
node, as `0` or `c v'`; for each probe column, the fixed closure `Λ_N` applied to each representative).

Probe rows are kept as zero or a ledger times one of finitely many representatives (`ProbeTables.rep`), each a probe
row of one input word at one left output block (`word`, `outLeft`). The local matrices of the local maps of an island
are kept in the same form (`lrep`, with their output word `lout`). Two transition tables:

* `comp`: a local matrix followed by a probe row, contracted over the basis of the middle word (`MoritaLines.compP`);
* `tens`: two probe rows, contracted at the output left block of the second (`MoritaLines.tensP`).

Each entry is `none` (not needed), `some none` (zero) or `some (some (g, r))` (the ledger `g` times the representative
`r`); it is correct when given and given whenever the value is zero or a nonzero multiple of a representative. The
steps `compE`, `tensE` with their specifications are the evaluator's steps on these entries (Lemma 14.37)Lemma

The read-off table `ReadTables.rd` passes from the probe constructor to the row evaluator: for a selected letter `s`, a
column `c` and a probe representative, the full row read off the representative at the input lines of the one-letter
word `[s]` (`MoritaLines.readRow`), as zero or a ledger times a representative of the row evaluator (`readE`,
`readE_spec`). The input of an island core is the one letter of the dual of its current, so the closure of Lemma 14.37
is the composite step of the chart followed by this read-off.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}

/-- A probe row is zero or a nonzero multiple of a representative. -/
def InLinesP {n : ℕ} (rep : Fin n → M.PRow) (x : M.PRow) : Prop :=
  x = 0 ∨ ∃ (s : L.K) (r : Fin n), s ≠ 0 ∧ x = s • rep r

namespace MoritaLines

variable (hsize : ∀ b, 0 < M.size b)

/-- The composition row is bilinear in scalars: scaling the map by `a` and the row by `b` scales the result by `a *
b`. -/
theorem compProgram_smul (v : List (Fin R.letters)) (a b : L.K) (A : M.LMat) (G : M.PRow) :
    M.compP v (a • A) (b • G) = (a * b) • M.compP v A G := by
  funext p o q
  simp only [compP, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The composition row with the zero map is zero. -/
theorem compProgram_zero_left (v : List (Fin R.letters)) (G : M.PRow) : M.compP v 0 G = 0 := by
  funext p o q
  simp [compP]

/-- The composition row of the zero row is zero. -/
theorem compProgram_zero_right (v : List (Fin R.letters)) (A : M.LMat) : M.compP v A 0 = 0 := by
  funext p o q
  simp [compP]

/-- The tensor row is bilinear in scalars: scaling the two rows by `a` and `b` scales the result by `a * b`. -/
theorem tensP_smul (u₁ u₂ : List (Fin R.letters)) (c₁ : Fin M.blocks) (a b : L.K) (X₁ X₂ : M.PRow) :
    M.tensP hsize u₁ u₂ c₁ (a • X₁) (b • X₂) = (a * b) • M.tensP hsize u₁ u₂ c₁ X₁ X₂ := by
  funext p o q
  simp only [tensP, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · ring

/-- The tensor row with the zero left row is zero. -/
theorem tensP_zero_left (u₁ u₂ : List (Fin R.letters)) (c₁ : Fin M.blocks) (X₂ : M.PRow) :
    M.tensP hsize u₁ u₂ c₁ 0 X₂ = 0 := by
  funext p o q
  simp only [tensP, Pi.zero_apply, zero_mul, Finset.sum_const_zero, dite_eq_ite, ite_self]

/-- The tensor row with the zero right row is zero. -/
theorem tensP_zero_right (u₁ u₂ : List (Fin R.letters)) (c₁ : Fin M.blocks) (X₁ : M.PRow) :
    M.tensP hsize u₁ u₂ c₁ X₁ 0 = 0 := by
  funext p o q
  simp only [tensP, Pi.zero_apply, mul_zero, Finset.sum_const_zero, dite_eq_ite, ite_self]

end MoritaLines

/-- A row whose nonzero multiple lies on one of the lines of `rep` lies on one of them itself. -/
theorem inLinesP_smul {n : ℕ} {rep : Fin n → M.PRow} {x : M.PRow} {a : L.K} (ha : a ≠ 0)
    (h : InLinesP rep (a • x)) : InLinesP rep x := by
  rcases h with h | ⟨s, r, hs, e⟩
  · left
    funext p o q
    have := congrFun (congrFun (congrFun h p) o) q
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h' | h'
    · exact absurd h' ha
    · exact h'
  · right
    refine ⟨a⁻¹ * s, r, mul_ne_zero (inv_ne_zero ha) hs, ?_⟩
    funext p o q
    have := congrFun (congrFun (congrFun e p) o) q
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [mul_assoc, ← this]
    field_simp

/-- **The tables of the probe constructor** (Lemma 14.37 on the enlarged ports of Lemma 14.37), over a ledger group
`Λ` with values `val`. -/
structure ProbeTables (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) (Λ : Type) [CommGroup Λ]
    (val : Λ →* L.Kˣ) where
  /-- The representatives of the lines of probe rows. -/
  n : ℕ
  rep : Fin n → M.PRow
  rep_ne : ∀ r, rep r ≠ 0
  /-- Every representative is a probe row of one input word, with one left output block. -/
  word : Fin n → List (Fin R.letters)
  outLeft : Fin n → Fin M.blocks
  rep_support : ∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), rep r p o q ≠ 0 →
    p.1 = word r ∧ o.1 = outLeft r
  /-- The representatives of the local matrices, each into one output word. -/
  nL : ℕ
  lrep : Fin nL → M.LMat
  lout : Fin nL → List (Fin R.letters)
  /-- The composite table. -/
  comp : Fin nL → Fin n → Option (Option (Λ × Fin n))
  comp_zero : ∀ a r, comp a r = some none → M.compP (lout a) (lrep a) (rep r) = 0
  comp_line : ∀ a r g r', comp a r = some (some (g, r')) →
    M.compP (lout a) (lrep a) (rep r) = ((val g : L.Kˣ) : L.K) • rep r'
  comp_defined : ∀ a r, InLinesP rep (M.compP (lout a) (lrep a) (rep r)) → comp a r ≠ none
  /-- The tensor table, at the output left block of the second row. -/
  tens : Fin n → Fin n → Option (Option (Λ × Fin n))
  tens_zero : ∀ r r', tens r r' = some none → M.tensP hsize (word r) (word r') (outLeft r') (rep r) (rep r') = 0
  tens_line : ∀ r r' g r'', tens r r' = some (some (g, r'')) →
    M.tensP hsize (word r) (word r') (outLeft r') (rep r) (rep r') = ((val g : L.Kˣ) : L.K) • rep r''
  tens_defined : ∀ r r', InLinesP rep (M.tensP hsize (word r) (word r') (outLeft r') (rep r) (rep r')) →
    tens r r' ≠ none

namespace ProbeTables

variable {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (P : ProbeTables M hsize Λ val)

/-- An entry of a probe row. -/
abbrev Entry := Option (Option (Λ × Fin P.n))

/-- An entry of a local matrix. -/
abbrev LEntry := Option (Option (Λ × Fin P.nL))

/-- The probe row of an entry. -/
def entryVal : P.Entry → M.PRow
  | some (some (g, r)) => ((val g : L.Kˣ) : L.K) • P.rep r
  | _ => 0

/-- An entry represents a probe row: it is defined and has that value. -/
def Represents (x : P.Entry) (v : M.PRow) : Prop := x ≠ none ∧ P.entryVal x = v

/-- A local entry represents a local matrix into the word `w`. -/
def LRepresents (x : P.LEntry) (w : List (Fin R.letters)) (A : M.LMat) : Prop :=
  (x = some none ∧ A = 0) ∨ ∃ g a, x = some (some (g, a)) ∧ P.lout a = w ∧ ((val g : L.Kˣ) : L.K) • P.lrep a = A

/-- **The composite step**: a local matrix followed by a probe row. -/
def compE (x : P.LEntry) (y : P.Entry) : P.Entry :=
  match x, y with
  | some none, _ => some none
  | some (some _), some none => some none
  | some (some (g₁, a)), some (some (g₂, r)) =>
      match P.comp a r with
      | none => none
      | some none => some none
      | some (some (g₃, r')) => some (some (g₁ * g₂ * g₃, r'))
  | _, _ => none

/-- **The tensor step**, the second probe row given: the first is read at the output left block of the second. -/
def tensE (x : Fin M.blocks → P.Entry) (y : P.Entry) : P.Entry :=
  match y with
  | none => none
  | some none => some none
  | some (some (g₂, r')) =>
      match x (P.outLeft r') with
      | none => none
      | some none => some none
      | some (some (g₁, r)) =>
          match P.tens r r' with
          | none => none
          | some none => some none
          | some (some (g₃, r'')) => some (some (g₁ * g₂ * g₃, r''))

omit P in
/-- The value of a product of three group elements is the product of their values. -/
alias val_mul3 := SymPlGH.Evaluation.Odd.Record.EvenTables.val_mul3

/-- **The composite step represents the composite** (Lemma 14.37), when the value is in the bank. -/
theorem compE_spec {x : P.LEntry} {y : P.Entry} {w : List (Fin R.letters)} {A : M.LMat} {G : M.PRow}
    (hx : P.LRepresents x w A) (hy : P.Represents y G) (bank : InLinesP P.rep (M.compP w A G)) :
    P.Represents (P.compE x y) (M.compP w A G) := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g₁, a, rfl, hw, rfl⟩
  · refine ⟨by simp [compE], ?_⟩
    rw [M.compProgram_zero_left]
    rfl
  · obtain ⟨hy0, hyv⟩ := hy
    subst hw
    match y, hy0, hyv with
    | some none, _, hyv =>
        refine ⟨by simp [compE], ?_⟩
        rw [← hyv]
        change 0 = M.compP (P.lout a) _ (P.entryVal (some none))
        simp [entryVal, M.compProgram_zero_right]
    | some (some (g₂, r)), _, hyv =>
        subst hyv
        have key := M.compProgram_smul (P.lout a) ((val g₁ : L.Kˣ) : L.K) ((val g₂ : L.Kˣ) : L.K) (P.lrep a) (P.rep r)
        change P.Represents (P.compE (some (some (g₁, a))) (some (some (g₂, r))))
          (M.compP (P.lout a) (((val g₁ : L.Kˣ) : L.K) • P.lrep a) (((val g₂ : L.Kˣ) : L.K) • P.rep r))
        rw [key]
        change InLinesP P.rep (M.compP (P.lout a) (((val g₁ : L.Kˣ) : L.K) • P.lrep a)
          (((val g₂ : L.Kˣ) : L.K) • P.rep r)) at bank
        rw [key] at bank
        have hb := inLinesP_smul (mul_ne_zero ((val g₁).ne_zero) ((val g₂).ne_zero)) bank
        have hdef := P.comp_defined a r hb
        cases hc : P.comp a r with
        | none => exact absurd hc hdef
        | some o =>
            cases o with
            | none =>
                refine ⟨by simp [compE, hc], ?_⟩
                simp only [compE, hc, entryVal]
                rw [P.comp_zero a r hc, smul_zero]
            | some gr =>
                obtain ⟨g₃, r'⟩ := gr
                refine ⟨by simp [compE, hc], ?_⟩
                simp only [compE, hc, entryVal]
                rw [P.comp_line a r g₃ r' hc, smul_smul, val_mul3]

/-- The tensor step on a second entry of value zero is zero. -/
theorem tensE_of_zero (x : Fin M.blocks → P.Entry) {y : P.Entry} (hy : P.Represents y 0) :
    P.Represents (P.tensE x y) 0 := by
  obtain ⟨hy0, hyv⟩ := hy
  match y, hy0, hyv with
  | some none, _, _ => exact ⟨by simp [tensE], by simp [tensE, entryVal]⟩
  | some (some (g₂, r)), _, hyv =>
      exfalso
      apply P.rep_ne r
      have hv' : ((val g₂ : L.Kˣ) : L.K) • P.rep r = 0 := hyv
      funext p o q
      have := congrFun (congrFun (congrFun hv' p) o) q
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
      rcases this with h0 | h0
      · exact absurd h0 (val g₂).ne_zero
      · exact h0

/-- **The tensor step represents the tensor product** (Lemma 14.37: the first factor is read at the one column forced by
the output line of the second), when the value is in the bank. -/
theorem tensE_spec {x : Fin M.blocks → P.Entry} {y : P.Entry} {u₁ u₂ : List (Fin R.letters)} {c₁ : Fin M.blocks}
    {X₁ : Fin M.blocks → M.PRow} {X₂ : M.PRow} (hx : ∀ c, P.Represents (x c) (X₁ c)) (hy : P.Represents y X₂)
    (hsupp : ∀ p o q, X₂ p o q ≠ 0 → o.1 = c₁ ∧ p.1 = u₂) (hw₁ : ∀ p o q, X₁ c₁ p o q ≠ 0 → p.1 = u₁)
    (bank : InLinesP P.rep (M.tensP hsize u₁ u₂ c₁ (X₁ c₁) X₂)) :
    P.Represents (P.tensE x y) (M.tensP hsize u₁ u₂ c₁ (X₁ c₁) X₂) := by
  obtain ⟨hy0, hyv⟩ := hy
  match y, hy0, hyv with
  | some none, _, hyv =>
      refine ⟨by simp [tensE], ?_⟩
      rw [← hyv]
      change 0 = M.tensP hsize u₁ u₂ c₁ (X₁ c₁) 0
      rw [M.tensP_zero_right]
  | some (some (g₂, r')), _, hyv =>
      have hX₂ : X₂ = ((val g₂ : L.Kˣ) : L.K) • P.rep r' := hyv.symm
      obtain ⟨p₀, o₀, q₀, h0⟩ : ∃ p o q, P.rep r' p o q ≠ 0 := by
        by_contra hne
        push Not at hne
        exact P.rep_ne r' (funext fun p => funext fun o => funext fun q => hne p o q)
      have hX₂ne : X₂ p₀ o₀ q₀ ≠ 0 := by
        rw [hX₂]
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_ne_zero ((val g₂).ne_zero) h0
      obtain ⟨hc₁, hu₂⟩ := hsupp p₀ o₀ q₀ hX₂ne
      obtain ⟨hw', hl'⟩ := P.rep_support r' p₀ o₀ q₀ h0
      have hcol : P.outLeft r' = c₁ := hl'.symm.trans hc₁
      have hword₂ : P.word r' = u₂ := hw'.symm.trans hu₂
      obtain ⟨hx0, hxv⟩ := hx c₁
      unfold tensE
      simp only [hcol]
      match hxc : x c₁, hx0, hxv with
      | some none, _, hxv =>
          refine ⟨by simp, ?_⟩
          change 0 = _
          rw [← hxv]
          change 0 = M.tensP hsize u₁ u₂ c₁ 0 X₂
          rw [M.tensP_zero_left]
      | some (some (g₁, r)), _, hxv =>
          have hX₁ : X₁ c₁ = ((val g₁ : L.Kˣ) : L.K) • P.rep r := hxv.symm
          obtain ⟨p₁, o₁, q₁, h1⟩ : ∃ p o q, P.rep r p o q ≠ 0 := by
            by_contra hne
            push Not at hne
            exact P.rep_ne r (funext fun p => funext fun o => funext fun q => hne p o q)
          have hX₁ne : X₁ c₁ p₁ o₁ q₁ ≠ 0 := by
            rw [hX₁]
            simp only [Pi.smul_apply, smul_eq_mul]
            exact mul_ne_zero ((val g₁).ne_zero) h1
          have hword₁ : P.word r = u₁ := (P.rep_support r p₁ o₁ q₁ h1).1.symm.trans (hw₁ p₁ o₁ q₁ hX₁ne)
          have key := M.tensP_smul hsize u₁ u₂ c₁ ((val g₁ : L.Kˣ) : L.K) ((val g₂ : L.Kˣ) : L.K) (P.rep r) (P.rep r')
          rw [hX₁, hX₂, key] at bank ⊢
          have hb := inLinesP_smul (mul_ne_zero ((val g₁).ne_zero) ((val g₂).ne_zero)) bank
          rw [← hword₁, ← hword₂, ← hcol] at hb
          have hdef := P.tens_defined r r' hb
          cases hc : P.tens r r' with
          | none => exact absurd hc hdef
          | some o =>
              cases o with
              | none =>
                  refine ⟨by simp [hc], ?_⟩
                  have hz := P.tens_zero r r' hc
                  rw [hword₁, hword₂, hcol] at hz
                  simp only [hc, entryVal]
                  rw [hz, smul_zero]
              | some gr =>
                  obtain ⟨g₃, r''⟩ := gr
                  refine ⟨by simp [hc], ?_⟩
                  have hl := P.tens_line r r' g₃ r'' hc
                  rw [hword₁, hword₂, hcol] at hl
                  simp only [hc, entryVal]
                  rw [hl, smul_smul, val_mul3]

end ProbeTables

/-- **The read-off tables** (Lemma 14.37): for a selected letter `s`, a column `c` and a probe representative
`r`, the full row read off `r` at the input lines of the one-letter word `[s]` at the column `c`, as zero or a ledger
times a representative of the row evaluator. -/
structure ReadTables {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
    (P : ProbeTables M hsize Λ val) (T : EvenTables M hsize Λ val) where
  rd : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin M.blocks → Fin P.n → Option (Option (Λ × Fin T.n))
  rd_zero : ∀ s c r, rd s c r = some none → M.readRow hsize [s] rfl c (P.rep r) = 0
  rd_line : ∀ s c r g r', rd s c r = some (some (g, r')) →
    M.readRow hsize [s] rfl c (P.rep r) = ((val g : L.Kˣ) : L.K) • T.rep r'
  rd_defined : ∀ s c r, InLines T.rep (M.readRow hsize [s] rfl c (P.rep r)) → rd s c r ≠ none

/-- The lines of a family are closed under scalars. -/
theorem inLines_smul_of {n : ℕ} {rep : Fin n → M.FullRow} {x : M.FullRow} (a : L.K) (h : InLines rep x) :
    InLines rep (a • x) := by
  by_cases ha : a = 0
  · left
    rw [ha, zero_smul]
  · rcases h with h | ⟨b, r, hb, e⟩
    · left
      rw [h, smul_zero]
    · exact Or.inr ⟨a * b, r, mul_ne_zero ha hb, by rw [e, smul_smul]⟩

namespace ReadTables

variable {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {P : ProbeTables M hsize Λ val}
  {T : EvenTables M hsize Λ val} (Rd : ReadTables P T)

/-- **The read-off step**: the entry of the row evaluator read off a probe entry at the input lines of `[s]` at the
column `c`. -/
def readE (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) (x : P.Entry) : T.Entry :=
  match x with
  | none => none
  | some none => some none
  | some (some (g, r)) =>
      match Rd.rd s c r with
      | none => none
      | some none => some none
      | some (some (g', r')) => some (some (g * g', r'))

/-- **The read-off step represents the full row read off the probe row** (Lemma 14.37), when that
row is in the bank of the
row evaluator. -/
theorem readE_spec (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) {x : P.Entry} {G : M.PRow}
    (hx : P.Represents x G) (bank : InLines T.rep (M.readRow hsize [s] rfl c G)) :
    T.Represents (Rd.readE s c x) (M.readRow hsize [s] rfl c G) := by
  obtain ⟨hx0, hxv⟩ := hx
  match x, hx0, hxv with
  | some none, _, hxv =>
      refine ⟨by simp [readE], ?_⟩
      rw [← hxv]
      change 0 = M.readRow hsize [s] rfl c 0
      rw [M.readRow_zero]
  | some (some (g, r)), _, hxv =>
      subst hxv
      change InLines T.rep (M.readRow hsize [s] rfl c (((val g : L.Kˣ) : L.K) • P.rep r)) at bank
      change T.Represents (Rd.readE s c (some (some (g, r))))
        (M.readRow hsize [s] rfl c (((val g : L.Kˣ) : L.K) • P.rep r))
      rw [M.readRow_smul] at bank ⊢
      have hb := inLines_smul (val g).ne_zero bank
      have hdef := Rd.rd_defined s c r hb
      cases hc : Rd.rd s c r with
      | none => exact absurd hc hdef
      | some o =>
          cases o with
          | none =>
              refine ⟨by simp [readE, hc], ?_⟩
              simp only [readE, hc, EvenTables.entryVal]
              rw [Rd.rd_zero s c r hc, smul_zero]
          | some gr =>
              obtain ⟨g', r'⟩ := gr
              refine ⟨by simp [readE, hc], ?_⟩
              simp only [readE, hc, EvenTables.entryVal]
              rw [Rd.rd_line s c r g' r' hc, smul_smul, map_mul, Units.val_mul]

end ReadTables

end SymPlGH.Evaluation.Odd.Record
