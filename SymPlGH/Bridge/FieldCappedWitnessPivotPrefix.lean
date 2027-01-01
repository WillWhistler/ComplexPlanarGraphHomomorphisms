module

public import SymPlGH.Bridge.FieldCappedWitnessPivotStepProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic

/-!
# Uniform prefix size of the capped witnessed row fold

The unary cap is part of the public input. Every noninitial state
contains the same cap and either an at-most-cap field state or the
fixed empty field state. This proves the generic all-input prefix
certificate needed by `threadedListFold`; no algebraic validity of
the supplied pivot rows is assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private theorem cappedWitnessPivotFold_cap
    {d : ℕ} (P : Presentation d)
    {A : Type} (aEncoding : BitEncoding A)
    (cap : ℕ) (current : List P.K × List (A × P.K))
    (rows : List (ℕ × (List P.K × List (A × P.K)))) :
    (stateAfter (cappedWitnessPivotStepProgram P aEncoding).run
      (cap, current) rows).1 = cap := by
  induction rows generalizing current with
  | nil => rfl
  | cons row rows ih =>
      let next := (fieldWitnessPivotStepProgram P aEncoding).run
        (current, row)
      let S := prodBitEncoding (listBitEncoding P.bitEncoding)
        (listBitEncoding
          (prodBitEncoding aEncoding P.bitEncoding))
      have hstep :
          (cappedWitnessPivotStepProgram P aEncoding).run
            ((cap, current), row) =
          (cap, if cap < S.size next then ([], []) else next) := by
        exact cappedWitnessPivotStepProgram_run
          P aEncoding cap current row
      change (stateAfter
        (cappedWitnessPivotStepProgram P aEncoding).run
        ((cappedWitnessPivotStepProgram P aEncoding).run
          ((cap, current), row)) rows).1 = cap
      rw [hstep]
      exact ih _

private theorem cappedWitnessPivotFold_payload_size
    {d : ℕ} (P : Presentation d)
    {A : Type} (aEncoding : BitEncoding A)
    (cap : ℕ) (current : List P.K × List (A × P.K))
    (rows : List (ℕ × (List P.K × List (A × P.K)))) :
    let S := prodBitEncoding (listBitEncoding P.bitEncoding)
      (listBitEncoding
        (prodBitEncoding aEncoding P.bitEncoding))
    S.size (stateAfter
        (cappedWitnessPivotStepProgram P aEncoding).run
        (cap, current) rows).2 ≤
      max (S.size current) (max cap (S.size ([], []))) := by
  induction rows generalizing current with
  | nil =>
      simp [stateAfter]
  | cons row rows ih =>
      let next := (fieldWitnessPivotStepProgram P aEncoding).run
        (current, row)
      let S := prodBitEncoding (listBitEncoding P.bitEncoding)
        (listBitEncoding
          (prodBitEncoding aEncoding P.bitEncoding))
      let selected := if cap < S.size next then
        ([], []) else next
      have hselected :
          S.size selected ≤ max cap (S.size ([], [])) := by
        by_cases hlarge : cap < S.size next
        · simp [selected, hlarge]
        · simp [selected, hlarge]
          omega
      have htail := ih selected
      change S.size (stateAfter
        (cappedWitnessPivotStepProgram P aEncoding).run
        ((cappedWitnessPivotStepProgram P aEncoding).run
          ((cap, current), row)) rows).2 ≤ _
      rw [cappedWitnessPivotStepProgram_run]
      change S.size (stateAfter
        (cappedWitnessPivotStepProgram P aEncoding).run
        (cap, selected) rows).2 ≤ _
      simp only [S] at hselected htail ⊢
      exact htail.trans (by omega)

/-- The capped physical witnessed fold satisfies a uniform linear
all-input prefix envelope. The constant is deliberately loose; its
role is to certify the standard TM2 host on malformed input too. -/
theorem cappedWitnessPivotStep_prefixBound
    {d : ℕ} (P : Presentation d)
    {A : Type} (aEncoding : BitEncoding A) :
    IntermediateStateSizeBound
      (cappedWitnessStateEncoding P aEncoding)
      (cappedWitnessEntryEncoding P aEncoding)
      (cappedWitnessPivotStepProgram P aEncoding).run
      (monomialMajorant 16 1) := by
  intro initial entries consumed remaining hsplit
  rcases initial with ⟨cap, current⟩
  let S := prodBitEncoding (listBitEncoding P.bitEncoding)
    (listBitEncoding
      (prodBitEncoding aEncoding P.bitEncoding))
  let publicBits :=
    (inputEncoding
      (cappedWitnessStateEncoding P aEncoding)
      (cappedWitnessEntryEncoding P aEncoding)).size
        ((cap, current), entries)
  have hcap := cappedWitnessPivotFold_cap P aEncoding
    cap current consumed
  have hpayload := cappedWitnessPivotFold_payload_size
    P aEncoding cap current consumed
  have hunary : cap ≤ unaryNatBitEncoding.size cap :=
    value_le_unaryNatBitEncoding_size cap
  have hinitial : S.size current ≤ publicBits := by
    simp only [publicBits,
      cappedWitnessStateEncoding, S, prodBitEncoding_size]
    omega
  have hcapBits : unaryNatBitEncoding.size cap ≤ publicBits := by
    simp only [publicBits,
      cappedWitnessStateEncoding, prodBitEncoding_size]
    omega
  have hsize :
      (cappedWitnessStateEncoding P aEncoding).size
        (stateAfter
          (cappedWitnessPivotStepProgram P aEncoding).run
          (cap, current) consumed) =
      2 * unaryNatBitEncoding.size cap + 1 +
        S.size (stateAfter
          (cappedWitnessPivotStepProgram P aEncoding).run
          (cap, current) consumed).2 := by
    simp [cappedWitnessStateEncoding, hcap, S]
  rw [hsize]
  simp only [monomialMajorant_eval, pow_one]
  simp only [S] at hpayload hinitial hcapBits ⊢
  change
    (prodBitEncoding (listBitEncoding P.bitEncoding)
      (listBitEncoding
        (prodBitEncoding aEncoding P.bitEncoding))).size
        (stateAfter
          (cappedWitnessPivotStepProgram P aEncoding).run
          (cap, current) consumed).2 ≤
    max ((prodBitEncoding (listBitEncoding P.bitEncoding)
      (listBitEncoding
        (prodBitEncoding aEncoding P.bitEncoding))).size current)
      (max cap ((prodBitEncoding
        (listBitEncoding P.bitEncoding)
        (listBitEncoding
          (prodBitEncoding aEncoding P.bitEncoding))).size
          ([], []))) at hpayload
  change 2 * unaryNatBitEncoding.size cap + 1 +
    (prodBitEncoding (listBitEncoding P.bitEncoding)
      (listBitEncoding
        (prodBitEncoding aEncoding P.bitEncoding))).size
        (stateAfter
          (cappedWitnessPivotStepProgram P aEncoding).run
          (cap, current) consumed).2 ≤
    16 * (publicBits + 1)
  have hreset :
      (prodBitEncoding (listBitEncoding P.bitEncoding)
        (listBitEncoding
          (prodBitEncoding aEncoding P.bitEncoding))).size
          ([], []) = 7 := by
    simp [prodBitEncoding_size, listBitEncoding_size,
      listEncodingTokenCount]
  omega

end SymPlGH.Bridge
