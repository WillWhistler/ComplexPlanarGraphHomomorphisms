module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairWalkProgram
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairCycleWord
public import SymPlGH.Statement.SquareMatrixFoldProgram
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityArithmeticMachine

/-!
# The letter words of the cycles and the keys of the blocks as list programs

Theorem 15.22 (the regrouping signs are computed on the ordered block lists
on each side, and the product is taken in cycle order and traced).

* `cycleIdxProgram`: the reversed-spinor index of the block containing a position, read in the
  direction of its cycle (`cycleIdx`).
* `cycleWordProgram`: the letter word of a cycle (`cycleWord`); `cycleTraceProgram`: the trace of
  its product in the fixed table `pairLetterTable`; `cycleProductProgram`: the product over the
  cycles.
* `keyLettersProgram`: the (key, parity bit) entries of a block list relabelled in cycle order
  with its pair blocks read in the direction of the cycles (`relabelFlip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open Doubling (blockBits)
open Koszul SymPlGH.Algorithm.Pfaffian

abbrev PairWordProgram.NB := natBitEncoding
open PairWordProgram
abbrev PairWordProgram.NL := listBitEncoding natBitEncoding
abbrev PairWordProgram.BoB := boolBitEncoding

variable {m : ℕ}

abbrev BB_pairWordProgram (m : ℕ) := blockBits m
abbrev BL_pairWordProgram (m : ℕ) := listBitEncoding (blockBits m)
abbrev PairWordProgram.FM (m : ℕ) := finBitEncoding (m + m)

/-- The flip bit `decide (i % 2 = r)` from the parity bit of `i`. -/
def flipOf (r : ℕ) (b : Bool) : Bool := decide ((if b then 1 else 0) = r)

/-- Flipping the bit of `i % 2 = 1` by `r` gives the bit of `i % 2 = r`. -/
theorem flipOf_parity (r i : ℕ) : flipOf r (decide (i % 2 = 1)) = decide (i % 2 = r) := by
  unfold flipOf
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

/-- The index read from (found, flip, spinor index). -/
def cycleIdxOf (d : Fin (m + m)) (x : Bool × Bool × Fin m) : Fin (m + m) :=
  if x.1 then (if x.2.1 then Fin.natAdd m x.2.2 else Fin.castAdd m x.2.2) else d

/-- **The reversed-spinor index of the block containing a position.** -/
def cycleIdxProgram (β₀ : Block m) (d : Fin (m + m)) (r : ℕ) :
    Program ((List (Block m) × List ℕ) × ℕ) (Fin (m + m))
      (prodBitEncoding (prodBitEncoding (BL_pairWordProgram m) NL) NB) (FM m) :=
  let I := prodBitEncoding (prodBitEncoding (BL_pairWordProgram m) NL) NB
  let bl := (projectFirst (BL_pairWordProgram m) NL).comp (projectFirst (prodBitEncoding (BL_pairWordProgram m) NL) NB)
  let order := (projectSecond (BL_pairWordProgram m) NL).comp (projectFirst (prodBitEncoding (BL_pairWordProgram m) NL) NB)
  let p := projectSecond (prodBitEncoding (BL_pairWordProgram m) NL) NB
  let at_ := (blockAtProgram β₀).comp (bl.fanout p)
  let found := (projectFirst BoB (BB_pairWordProgram m)).comp at_
  let β := (projectSecond BoB (BB_pairWordProgram m)).comp at_
  let h0 := (selectFramedListGetD NB 0).comp ((constant I NB 0).fanout
    ((projectSecond (finBitEncoding m) NL).comp β))
  let i := (firstIndexFramedList NB).comp (h0.fanout order)
  let flip := (ofFiniteDomain BoB BoB (flipOf r)).comp (parity.comp i)
  (ofFiniteDomain (prodBitEncoding BoB (prodBitEncoding BoB (finBitEncoding m))) (FM m) (cycleIdxOf d)).comp
    (found.fanout (flip.fanout ((projectFirst (finBitEncoding m) NL).comp β)))

/-- The cycle index program computes the cycle index. -/
theorem cycleIdxProgram_run (β₀ : Block m) (d : Fin (m + m)) (r : ℕ) (bl : List (Block m))
    (order : List ℕ) (p : ℕ) :
    (cycleIdxProgram β₀ d r).run ((bl, order), p) = cycleIdx bl order r d p := by
  have h := blockOf_eq_blockAt β₀ bl p
  change cycleIdxOf d (((blockAtProgram β₀).run (bl, p)).1,
    flipOf r (decide ((order.idxOf (((blockAtProgram β₀).run (bl, p)).2.2[0]?.getD 0)) % 2 = 1)),
    ((blockAtProgram β₀).run (bl, p)).2.1) = _
  rw [flipOf_parity]
  unfold cycleIdx
  rw [h]
  unfold cycleIdxOf
  cases ((blockAtProgram β₀).run (bl, p)).1
  · rfl
  · simp only [↓reduceIte, flipBlock, flipBy, List.headD_eq_head?_getD, List.head?_eq_getElem?]
    split_ifs <;> rfl

variable {S : SiteAlphabet}

abbrev PairWordProgram.FT (S : SiteAlphabet) := finBitEncoding S.types
abbrev PairWordProgram.WB (S : SiteAlphabet) := listBitEncoding (finBitEncoding S.types)

/-- The context of a cycle: the word, the two block lists and the cycle order. -/
abbrev CycleCtx (S : SiteAlphabet) (m : ℕ) :=
  (List (Fin S.types) × (List (Block m) × List (Block m))) × List ℕ

abbrev PairWordProgram.CTX (S : SiteAlphabet) (m : ℕ) :=
  prodBitEncoding (prodBitEncoding (WB S) (prodBitEncoding (BL_pairWordProgram m) (BL_pairWordProgram m))) NL

abbrev PairWordProgram.CI (S : SiteAlphabet) (m : ℕ) := prodBitEncoding NL (CTX S m)

section Word

variable (β₀ : Block m) (d : Fin (m + m)) (par : Fin m → ZMod 2) (t₀ : Fin S.types)

/-- A fold by exclusive or is the sum of the bits in `ZMod 2`. -/
theorem foldl_xor_eq (l : List Bool) (b : Bool) :
    boolFlipBit (l.foldl Bool.xor b) = boolFlipBit b + (l.map boolFlipBit).sum := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    cases b <;> cases x <;> decide

/-- The bit of the sign of the first step of a cycle. -/
def signBitProgram : Program (List ℕ × CycleCtx S m) Bool (CI S m) BoB :=
  let c := projectFirst NL (CTX S m)
  let len := (lengthFramedList NB).comp c
  let R := (mapFramedList (projectFirst NB NB)).comp ((enumerateFramedList NB).comp c)
  let R2 := belowProgram.comp (R.fanout (divTwo.comp len))
  let pos : Program (ℕ × (List ℕ × CycleCtx S m)) ℕ (prodBitEncoding NB (CI S m)) NB :=
    (selectFramedListGetD NB 0).comp ((add.comp ((projectFirst NB (CI S m)).fanout
      (projectFirst NB (CI S m)))).fanout (c.comp (projectSecond NB (CI S m))))
  let bitsProgram : Program (ℕ × (List ℕ × CycleCtx S m)) Bool (prodBitEncoding NB (CI S m)) BoB :=
    (ofFiniteDomain (FM m) BoB fun k => zbit (parR par k)).comp
      ((cycleIdxProgram β₀ d 1).comp
        (((((projectFirst (BL_pairWordProgram m) (BL_pairWordProgram m)).comp ((projectSecond (WB S) (prodBitEncoding (BL_pairWordProgram m) (BL_pairWordProgram m))).comp
          ((projectFirst (prodBitEncoding (WB S) (prodBitEncoding (BL_pairWordProgram m) (BL_pairWordProgram m))) NL).comp
            ((projectSecond NL (CTX S m)).comp (projectSecond NB (CI S m))))))).fanout
          ((projectSecond (prodBitEncoding (WB S) (prodBitEncoding (BL_pairWordProgram m) (BL_pairWordProgram m))) NL).comp
            ((projectSecond NL (CTX S m)).comp (projectSecond NB (CI S m))))).fanout pos))
  (ofFiniteDomain BoB BoB fun b => !b).comp (xorFramedListProgram.comp
    ((mapFramedList bitsProgram).comp ((attachRetainedToFramedList NB (CI S m)).comp
      (R2.fanout (Program.identity (CI S m))))))

/-- If the bit `b` has value `z` in `ZMod 2`, its negation is the bit of `z + 1 = 1`. -/
theorem not_eq_decide_of_flip (b : Bool) (z : ZMod 2) (h : boolFlipBit b = z) :
    (!b) = decide (z + 1 = 1) := by
  subst h; cases b <;> decide

/-- Mapping `F` over the enumeration of `c` is mapping over the positions `i < c.length` the pair
    `(i, c.getD i d)`. -/
theorem enumPos_map {α β : Type} (c : List α) (d : α) (F : ℕ × α → β) :
    (enumPos c).map F = (List.range c.length).map fun i => F (i, c.getD i d) := by
  apply List.ext_getElem
  · simp [length_enumPos]
  · intro i h1 h2
    have hi : i < c.length := by simpa [length_enumPos] using h1
    simp [enumPos, List.getElem?_eq_getElem hi]

/-- The sign bit program computes the cycle sign bit. -/
theorem signBitProgram_run (c : List ℕ) (u : List (Fin S.types)) (A B : List (Block m))
    (order : List ℕ) :
    (signBitProgram β₀ d par).run (c, ((u, (A, B)), order)) = cycleSignBit A order d par c := by
  unfold signBitProgram cycleSignBit
  simp only [Program.comp_run, Program.fanout_run, ofFiniteDomain_run, xorFramedListProgram_run,
    mapFramedList_run, attachRetainedToFramedList_run, Program.identity_run, projectFirst_run,
    lengthFramedList_run, enumerateFramedList_run, divTwo_run]
  apply not_eq_decide_of_flip
  rw [foldl_xor_eq]
  have hR : (List.map (projectFirst NB NB).run (List.mapIdx (fun index entry => (index, entry)) c)) =
      List.range c.length := by
    have := map_fst_enumPos c
    unfold enumPos at this
    rw [← this]
    rfl
  rw [hR, belowProgram_run, range_filter_lt (by omega)]
  simp only [boolFlipBit_false, zero_add, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, Program.comp_run, Program.fanout_run, ofFiniteDomain_run,
    projectFirst_run, projectSecond_run, selectFramedListGetD_run, add_run, boolFlipBit_zbit]
  rw [cycleIdxProgram_run, two_mul, List.getD_eq_getElem?_getD]

abbrev LE_pairWordProgram (S : SiteAlphabet) (m : ℕ) :=
  prodBitEncoding BoB (prodBitEncoding BoB (prodBitEncoding (FM m) (prodBitEncoding (FT S) (FT S))))

abbrev RI (S : SiteAlphabet) (m : ℕ) := prodBitEncoding BoB (CI S m)

/-- The letter of one step of a cycle. -/
def letterProgram : Program ((ℕ × ℕ) × (Bool × (List ℕ × CycleCtx S m))) (PairLetter m S.types)
    (prodBitEncoding (prodBitEncoding NB NB) (RI S m)) (LE_pairWordProgram S m) :=
  let I := prodBitEncoding (prodBitEncoding NB NB) (RI S m)
  let i := (projectFirst NB NB).comp (projectFirst (prodBitEncoding NB NB) (RI S m))
  let p := (projectSecond NB NB).comp (projectFirst (prodBitEncoding NB NB) (RI S m))
  let sb := (projectFirst BoB (CI S m)).comp (projectSecond (prodBitEncoding NB NB) (RI S m))
  let ci := (projectSecond BoB (CI S m)).comp (projectSecond (prodBitEncoding NB NB) (RI S m))
  let c := (projectFirst NL (CTX S m)).comp ci
  let ctx := (projectSecond NL (CTX S m)).comp ci
  let word := (projectFirst (WB S) (prodBitEncoding (BL_pairWordProgram m) (BL_pairWordProgram m))).comp
    ((projectFirst (prodBitEncoding (WB S) (prodBitEncoding (BL_pairWordProgram m) (BL_pairWordProgram m))) NL).comp ctx)
  let lists := (projectSecond (WB S) (prodBitEncoding (BL_pairWordProgram m) (BL_pairWordProgram m))).comp
    ((projectFirst (prodBitEncoding (WB S) (prodBitEncoding (BL_pairWordProgram m) (BL_pairWordProgram m))) NL).comp ctx)
  let order := (projectSecond (prodBitEncoding (WB S) (prodBitEncoding (BL_pairWordProgram m) (BL_pairWordProgram m))) NL).comp ctx
  let isA := (ofFiniteDomain BoB BoB fun b => !b).comp (parity.comp i)
  let e := (ofFiniteDomain (prodBitEncoding BoB BoB) BoB fun x => x.1 && x.2).comp
    ((equal.comp (i.fanout (constant I NB 0))).fanout sb)
  let idxA := (cycleIdxProgram β₀ d 1).comp ((((projectFirst (BL_pairWordProgram m) (BL_pairWordProgram m)).comp lists).fanout order).fanout p)
  let idxB := (cycleIdxProgram β₀ d 0).comp ((((projectSecond (BL_pairWordProgram m) (BL_pairWordProgram m)).comp lists).fanout order).fanout p)
  let idx := (selectByBool (FM m)).comp (isA.fanout (idxA.fanout idxB))
  let t := (selectFramedListGetD (FT S) t₀).comp (p.fanout word)
  let succ := successor.comp i
  let nextI := (selectByBool NB).comp ((lessThan.comp (succ.fanout ((lengthFramedList NB).comp c))).fanout
    (succ.fanout (constant I NB 0)))
  let q := (selectFramedListGetD NB 0).comp (nextI.fanout c)
  let t' := (selectFramedListGetD (FT S) t₀).comp (q.fanout word)
  isA.fanout (e.fanout (idx.fanout (t.fanout t')))

/-- **The letter word of a cycle.** -/
def cycleWordProgram : Program (List ℕ × CycleCtx S m) (List (PairLetter m S.types)) (CI S m)
    (listBitEncoding (LE_pairWordProgram S m)) :=
  (mapFramedList (letterProgram β₀ d t₀)).comp ((attachRetainedToFramedList (prodBitEncoding NB NB) (RI S m)).comp
    (((enumerateFramedList NB).comp (projectFirst NL (CTX S m))).fanout
      ((signBitProgram β₀ d par).fanout (Program.identity (CI S m)))))

/-- The cycle word program computes the cycle word. -/
theorem cycleWordProgram_run (c : List ℕ) (u : List (Fin S.types)) (A B : List (Block m))
    (order : List ℕ) :
    (cycleWordProgram β₀ d par t₀).run (c, ((u, (A, B)), order)) = cycleWord A B order d par u t₀ c := by
  unfold cycleWordProgram
  simp only [Program.comp_run, Program.fanout_run, mapFramedList_run, attachRetainedToFramedList_run,
    enumerateFramedList_run, projectFirst_run, Program.identity_run, List.map_map]
  rw [signBitProgram_run]
  have := enumPos_map c 0 ((letterProgram β₀ d t₀).run ∘ fun entry =>
    (entry, (cycleSignBit A order d par c, (c, ((u, (A, B)), order)))))
  unfold enumPos at this
  rw [this]
  unfold cycleWord
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  simp only [Function.comp_apply, letterProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, ofFiniteDomain_run, parity_run, equal_run, constant_run, selectByBool_run,
    selectFramedListGetD_run, successor_run, lessThan_run, lengthFramedList_run, cycleIdxProgram_run]
  have h1 : (!decide (i % 2 = 1)) = decide (i % 2 = 0) := by
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
  have h2 : (if decide (i + 1 < c.length) = true then i + 1 else 0) = (i + 1) % c.length := by
    by_cases h : i + 1 < c.length
    · simp [h, Nat.mod_eq_of_lt h]
    · have : i + 1 = c.length := by omega
      simp [this]
  rw [h1, h2]
  simp only [List.getD_eq_getElem?_getD, Prod.mk.injEq, true_and]
  constructor
  · by_cases h : i % 2 = 0 <;> simp [h]
  · trivial

end Word

section Trace

variable {L : ExactFieldPresentation} (spinors : SpinorList L S) (conj : L.K →+* L.K) (n : ℕ)
  (β₀ : Block spinors.size) (d : Fin (spinors.size + spinors.size)) (par : Fin spinors.size → ZMod 2)
  (t₀ : Fin S.types)

/-- The index of a letter in the fixed table. -/
def letterIdx (m T : ℕ) : PairLetter m T ≃ Fin (Fintype.card (PairLetter m T)) := Fintype.equivFin _

/-- **The trace of the letter word of a cycle.** -/
def cycleTraceProgram : Program (List ℕ × CycleCtx S spinors.size) L.K (CI S spinors.size)
    L.toValueCodecPresentation.bitEncoding :=
  (SymPlGH.Statement.squareMatrixWordTraceProgram L.toValueCodecPresentation n
      (fun j => pairLetterTable spinors conj n ((letterIdx spinors.size S.types).symm j))).comp
    ((mapFramedList (ofFiniteDomain (LE_pairWordProgram S spinors.size) (finBitEncoding _)
      (letterIdx spinors.size S.types))).comp (cycleWordProgram β₀ d par t₀))

set_option backward.isDefEq.respectTransparency false in
/-- The cycle trace program computes the trace of the product of the letter table along the cycle
    word. -/
theorem cycleTraceProgram_run (c : List ℕ) (u : List (Fin S.types))
    (A B : List (Block spinors.size)) (order : List ℕ) :
    (cycleTraceProgram spinors conj n β₀ d par t₀).run (c, ((u, (A, B)), order)) =
      Matrix.trace (((cycleWord A B order d par u t₀ c).map (pairLetterTable spinors conj n)).prod) := by
  simp only [cycleTraceProgram, Program.comp_run, mapFramedList_run,
    SymPlGH.Statement.squareMatrixWordTraceProgram_run, List.map_map, cycleWordProgram_run]
  congr 3
  funext ℓ
  simp only [Function.comp, ofFiniteDomain_run, Equiv.symm_apply_apply]

/-- **The product of the traces over the cycles.** -/
def cycleProductProgram : Program (List (List ℕ) × CycleCtx S spinors.size) L.K
    (prodBitEncoding (listBitEncoding NL) (CTX S spinors.size)) L.toValueCodecPresentation.bitEncoding :=
  L.toValueCodecPresentation.fieldListProduct.comp
    ((mapFramedList (cycleTraceProgram spinors conj n β₀ d par t₀)).comp
      (attachRetainedToFramedList NL (CTX S spinors.size)))

set_option backward.isDefEq.respectTransparency false in
/-- The cycle product program outputs the product over the cycles of the traces of the cycle words. -/
theorem cycleProductProgram_run (cs : List (List ℕ)) (u : List (Fin S.types))
    (A B : List (Block spinors.size)) (order : List ℕ) :
    (cycleProductProgram spinors conj n β₀ d par t₀).run (cs, ((u, (A, B)), order)) =
      (cs.map fun c => Matrix.trace
        (((cycleWord A B order d par u t₀ c).map (pairLetterTable spinors conj n)).prod)).prod := by
  simp only [cycleProductProgram, Program.comp_run, mapFramedList_run, attachRetainedToFramedList_run,
    SymPlGH.Statement.Presentation.fieldListProduct_run, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact cycleTraceProgram_run spinors conj n β₀ d par t₀ c u A B order

end Trace

section Keys

/-- The key of a pair block relabelled in cycle order and read in the direction of its cycle. -/
def keyProgram (r : ℕ) : Program (Block m × List ℕ) ℕ (prodBitEncoding (BB_pairWordProgram m) NL) NB :=
  let I := prodBitEncoding (BB_pairWordProgram m) NL
  let pos := (projectSecond (finBitEncoding m) NL).comp (projectFirst (BB_pairWordProgram m) NL)
  let order := projectSecond (BB_pairWordProgram m) NL
  let h0 := (selectFramedListGetD NB 0).comp ((constant I NB 0).fanout pos)
  let h1 := (selectFramedListGetD NB 0).comp ((constant I NB 1).fanout pos)
  let i0 := (firstIndexFramedList NB).comp (h0.fanout order)
  let i1 := (firstIndexFramedList NB).comp (h1.fanout order)
  let flip := (ofFiniteDomain BoB BoB (flipOf r)).comp (parity.comp i0)
  (selectByBool NB).comp (flip.fanout (i1.fanout i0))

/-- The (key, parity bit) entries of a block list. -/
def keyLettersProgram (r : ℕ) (par : Fin m → ZMod 2) :
    Program (List (Block m) × List ℕ) (List (ℕ × Bool)) (prodBitEncoding (BL_pairWordProgram m) NL)
      (listBitEncoding (prodBitEncoding NB BoB)) :=
  (mapFramedList ((keyProgram r).fanout ((ofFiniteDomain (finBitEncoding m) BoB fun k => zbit (par k)).comp
    ((projectFirst (finBitEncoding m) NL).comp (projectFirst (BB_pairWordProgram m) NL))))).comp
    (attachRetainedToFramedList (BB_pairWordProgram m) NL)

/-- The key program computes the first relabelled position of a flipped pair block. -/
theorem keyProgram_run (r : ℕ) (β : Block m) (order : List ℕ) {a b : ℕ} (hab : β.2 = [a, b]) :
    (keyProgram r).run (β, order) =
      ((flipBlock (flipBy order r β) β).2.map order.idxOf).headD 0 := by
  change (if flipOf r (decide (order.idxOf (β.2[0]?.getD 0) % 2 = 1)) then
    order.idxOf (β.2[1]?.getD 0) else order.idxOf (β.2[0]?.getD 0)) = _
  rw [flipOf_parity]
  simp only [flipBlock, flipBy, hab]
  by_cases h : order.idxOf a % 2 = r <;> simp [h]

/-- **The key entries of a pair block list are the Koszul entries of its relabelled flip.** -/
theorem keyLettersProgram_run (r : ℕ) (par : Fin m → ZMod 2) (bl : List (Block m)) (order : List ℕ)
    (two : ∀ β ∈ bl, β.2.length = 2) (nd : (positions (relabelFlip bl order r)).Nodup) :
    (keyLettersProgram r par).run (bl, order) =
      kzLetters (keyParity (parR par) (relabelFlip bl order r))
        ((relabelFlip bl order r).map blockKey) := by
  have ne : ∀ γ ∈ relabelFlip bl order r, γ.2 ≠ [] := by
    intro γ hγ
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hγ
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
    have := two β hβ
    unfold flipBlock
    split_ifs <;> simp only [List.map_reverse] <;> intro h <;> simp_all
  unfold keyLettersProgram kzLetters
  simp only [Program.comp_run, mapFramedList_run, attachRetainedToFramedList_run, List.map_map]
  unfold relabelFlip relabelBlocks
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro β hβ
  obtain ⟨a, b, hab⟩ : ∃ a b, β.2 = [a, b] := by
    have := two β hβ
    match h : β.2, this with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have hk := keyProgram_run r β order hab
  simp only [Function.comp_apply, Program.fanout_run, Program.comp_run, ofFiniteDomain_run,
    projectFirst_run]
  rw [hk]
  congr 1
  have hmem : (fun β => (β.1, β.2.map order.idxOf)) (flipBlock (flipBy order r β) β) ∈
      relabelFlip bl order r := by
    unfold relabelFlip relabelBlocks
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨β, hβ, rfl⟩, rfl⟩
  have := keyParity_key (parR par) nd ne hmem
  simp only at this
  unfold relabelFlip relabelBlocks at this
  rw [this]
  unfold flipBlock parR
  split_ifs
  · rw [Fin.addCases_right]
  · rw [Fin.addCases_left]

end Keys


end SymPlGH.Evaluation.Odd.Overlap
