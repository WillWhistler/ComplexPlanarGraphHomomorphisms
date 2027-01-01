module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Tokens
public import SymPlGH.Paper.Section14RecordProgramSize
public import SymPlGH.Paper.Section14RecordProgramBitsLower
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLegs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-!
# Folds of a step over a record by machines (proof of Lemma 14.23)

A step on a whole record repeated over a list of entries (`recordFoldP`) is a capped fold: where every record written
along the way fits the cap, it is the fold (`recordFoldP_run`); an invariant indexed by the steps done that bounds the
bits of the records (`recordFoldP_run_of_inv`), or a bound of the growth of the bits by one step
(`recordFoldP_run_of_growth`), gives that. The bits of a record are bounded by its width and the bits of its largest
token (`recordData_size_le_width`).

The rotation of a content by a list of items (`Record.rotItems`) is such a fold (`rotItemsP`): each step writes at most
one node of the program and five expressions, with numbers below the length of the string of a node of the program
and the bounds of the kit, so the records along the way have polynomially many bits (`rotItemsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)

/-! ## The generic fold -/

section Fold

variable {X : Type} {eX : BitEncoding X}

/-- The encoding of a record with a list of entries. -/
abbrev recListBits (eX : BitEncoding X) : BitEncoding (Record × List X) := prodBitEncoding recordData (listBitEncoding eX)

/-- **The fold of a step over a record**, capped at `C (bits + 1)^e` (`reset` is written on overflow). -/
def recordFoldP (step : Program (Record × X) Record (prodBitEncoding recordData eX) recordData) (reset : Record)
    (C e : ℕ) : Program (Record × List X) Record (recListBits eX) recordData :=
  boundedFold recordData eX step reset C e

/-- **Where every record along the way fits the cap, the machine is the fold.** -/
theorem recordFoldP_run (step : Program (Record × X) Record (prodBitEncoding recordData eX) recordData)
    (reset : Record) (C e : ℕ) (r₀ : Record) (xs : List X)
    (h : ∀ n ≤ xs.length, recordData.size ((xs.take n).foldl (fun r x => step.run (r, x)) r₀) ≤
      C * ((recListBits eX).size (r₀, xs) + 1) ^ e) :
    (recordFoldP step reset C e).run (r₀, xs) = xs.foldl (fun r x => step.run (r, x)) r₀ := by
  refine boundedFold_run recordData eX step reset C e r₀ xs fun consumed remaining hxs => ?_
  have hc : consumed = xs.take consumed.length := by rw [hxs, List.take_left]
  have hl : consumed.length ≤ xs.length := by rw [hxs, List.length_append]; omega
  rw [stateAfter, hc]
  have := h consumed.length hl
  rw [← hc] at this ⊢
  exact this

theorem take_succ_foldl {α β : Type} (f : β → α → β) (b : β) (xs : List α) (n : ℕ) (hn : n < xs.length) :
    (xs.take (n + 1)).foldl f b = f ((xs.take n).foldl f b) xs[n] := by
  rw [List.take_succ, List.getElem?_eq_getElem hn, Option.toList_some, List.foldl_append]
  rfl

/-- **An invariant along the steps that bounds the bits gives the fold.** -/
theorem recordFoldP_run_of_inv (step : Program (Record × X) Record (prodBitEncoding recordData eX) recordData)
    (reset : Record) (C e : ℕ) (r₀ : Record) (xs : List X) (Q : ℕ → Record → Prop) (h₀ : Q 0 r₀)
    (hQ : ∀ n r x, n < xs.length → x ∈ xs → Q n r → Q (n + 1) (step.run (r, x)))
    (hs : ∀ n ≤ xs.length, ∀ r, Q n r → recordData.size r ≤ C * ((recListBits eX).size (r₀, xs) + 1) ^ e) :
    (recordFoldP step reset C e).run (r₀, xs) = xs.foldl (fun r x => step.run (r, x)) r₀ := by
  have hall : ∀ n ≤ xs.length, Q n ((xs.take n).foldl (fun r x => step.run (r, x)) r₀) := by
    intro n
    induction n with
    | zero => intro _; simpa using h₀
    | succ n ih =>
        intro hn
        rw [take_succ_foldl _ _ _ _ (by omega)]
        exact hQ n _ _ (by omega) (List.getElem_mem _) (ih (by omega))
  exact recordFoldP_run step reset C e r₀ xs fun n hn => hs n hn _ (hall n hn)

/-- **A bound of the growth of the bits by one step gives the fold.** -/
theorem recordFoldP_run_of_growth (step : Program (Record × X) Record (prodBitEncoding recordData eX) recordData)
    (reset : Record) (C e : ℕ) (r₀ : Record) (xs : List X) (P : ℕ → Record → Prop) (h₀ : P 0 r₀)
    (hP : ∀ n r x, n < xs.length → x ∈ xs → P n r → P (n + 1) (step.run (r, x))) (G : ℕ)
    (hg : ∀ n r x, n < xs.length → x ∈ xs → P n r → recordData.size (step.run (r, x)) ≤ recordData.size r + G)
    (hcap : recordData.size r₀ + xs.length * G ≤ C * ((recListBits eX).size (r₀, xs) + 1) ^ e) :
    (recordFoldP step reset C e).run (r₀, xs) = xs.foldl (fun r x => step.run (r, x)) r₀ := by
  refine recordFoldP_run_of_inv step reset C e r₀ xs
    (fun n r => P n r ∧ recordData.size r ≤ recordData.size r₀ + n * G) ⟨h₀, by omega⟩
    (fun n r x hn hx h => ⟨hP n r x hn hx h.1, ?_⟩) (fun n hn r h => ?_)
  · have := hg n r x hn hx h.1
    have := h.2
    rw [Nat.succ_mul]; omega
  · have : n * G ≤ xs.length * G := Nat.mul_le_mul_right _ hn
    have := h.2
    omega

end Fold

/-! ## The bits of a record -/

/-- The constant of the bits of a record. -/
def recordBitsK : ℕ := recordData_size_le.choose

/-- **The bits of a record** from its width and a bound `N ≥ 4` of its tokens. -/
theorem recordData_size_le_width (r : Record) (N : ℕ) (hN : 4 ≤ N) (h : AllLe N r.tokens) :
    recordData.size r ≤ recordBitsK * (8 * r.width + 16) * (Nat.size N + 1) := by
  have := recordData_size_le.choose_spec r N hN h
  have ht := Record.tokens_length_le r
  calc recordData.size r ≤ recordData_size_le.choose * r.tokens.length * (Nat.size N + 1) := this
    _ ≤ recordBitsK * (8 * r.width + 16) * (Nat.size N + 1) := by
      unfold recordBitsK
      gcongr

end SymPlGH.Paper.Section14Record
