module

public import SymPlGH.Evaluation.Odd.Record.ChainGrow

/-!
# Codes of distributed coordinates

Lemma 15.24 (the trees are given by their node types and indices).

The coordinates of a position of a slot word are coded by natural numbers below the dimension of
the position: `ρ + rdim · y` at a letter position, `ρ` at a multiplier position. A distributed
index is coded by the list of the codes of its positions (`encS`).

* `slotDims`: the dimensions of the positions; `encS`, `length_encS`, `encS_lt`.
* `encS_append`, `sum_sAppend`: codes and sums over concatenations.
* `decodeS`, `decodeS_encS`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The dimension of a position: `rdim · dim a` at a letter position, `rdim` at a multiplier. -/
def posDim : Option (Fin R.letters) → ℕ
  | some a => R.rdim * R.letterDim a
  | none => R.rdim

/-- The types of the positions of a slot word. -/
def slotTypes : ∀ {w : List (Fin R.letters)}, SlotWord w → List (Option (Fin R.letters))
  | _, .nil => []
  | _, .mult s => none :: slotTypes s
  | _, .letter a s => some a :: slotTypes s

/-- The code of the coordinates `(ρ, y)` of a letter position. -/
def letterCode {a : Fin R.letters} (p : R.Reg × Fin (R.letterDim a)) : ℕ :=
  p.1.val + R.rdim * p.2.val

/-- The code of a letter coordinate is below the position dimension of the letter. -/
theorem letterCode_lt {a : Fin R.letters} (p : R.Reg × Fin (R.letterDim a)) :
    R.letterCode p < R.posDim (some a) := by
  obtain ⟨⟨ρ, hρ⟩, ⟨y, hy⟩⟩ := p
  simp only [letterCode, posDim]
  calc ρ + R.rdim * y < R.rdim + R.rdim * y := by omega
    _ = R.rdim * (y + 1) := by ring
    _ ≤ R.rdim * R.letterDim a := Nat.mul_le_mul_left _ hy

/-- **The codes of a distributed index**, one per position. -/
def encS : ∀ {w : List (Fin R.letters)} (s : SlotWord w), R.SIdx s → List ℕ
  | _, .nil, _ => []
  | _, .mult s, d => d.1.val :: encS s d.2
  | _, .letter _ s, d => R.letterCode d.1 :: encS s d.2

/-- The encoding of a slot index has one code per slot type. -/
theorem length_encS : ∀ {w : List (Fin R.letters)} (s : SlotWord w) (d : R.SIdx s),
    (R.encS s d).length = (R.slotTypes s).length
  | _, .nil, _ => rfl
  | _, .mult s, d => by simp [encS, slotTypes, length_encS s d.2]
  | _, .letter _ s, d => by simp [encS, slotTypes, length_encS s d.2]

/-- The encoding of an appended slot index is the concatenation of the encodings of its parts. -/
theorem encS_append : ∀ {u v : List (Fin R.letters)} (s : SlotWord u) (t : SlotWord v)
    (d : R.SIdx (s.append t)),
    R.encS (s.append t) d = R.encS s (R.sAppend s t d).1 ++ R.encS t (R.sAppend s t d).2
  | _, _, .nil, t, d => rfl
  | _, _, .mult s, t, d => by
    change d.1.val :: R.encS (s.append t) d.2 = _
    rw [encS_append s t d.2]
    rfl
  | _, _, .letter _ s, t, d => by
    change R.letterCode d.1 :: R.encS (s.append t) d.2 = _
    rw [encS_append s t d.2]
    rfl

/-- The slot types of an appended slot word are the concatenation of the slot types. -/
theorem slotTypes_append : ∀ {u v : List (Fin R.letters)} (s : SlotWord u) (t : SlotWord v),
    R.slotTypes (s.append t) = R.slotTypes s ++ R.slotTypes t
  | _, _, .nil, _ => rfl
  | _, _, .mult s, t => by simp [SlotWord.append, slotTypes, slotTypes_append s t]
  | _, _, .letter _ s, t => by simp [SlotWord.append, slotTypes, slotTypes_append s t]

/-- **Sums over the distributed indices of a concatenation** split into sums over the parts. -/
theorem sum_sAppend {M : Type} [AddCommMonoid M] {u v : List (Fin R.letters)} (s : SlotWord u)
    (t : SlotWord v) (f : R.SIdx (s.append t) → M) :
    ∑ d, f d = ∑ d₁, ∑ d₂, f ((R.sAppend s t).symm (d₁, d₂)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (R.sAppend s t) _ _ fun d => by simp

/-- Every code of the encoding is below the position dimension of its slot type. -/
theorem encS_lt : ∀ {w : List (Fin R.letters)} (s : SlotWord w) (d : R.SIdx s) (i : ℕ)
    (hi : i < (R.encS s d).length) (hi' : i < (R.slotTypes s).length),
    (R.encS s d)[i] < R.posDim (R.slotTypes s)[i]
  | _, .nil, _, i, hi, _ => by simp [encS] at hi
  | _, .mult s, d, 0, _, _ => by simp [encS, slotTypes, posDim]
  | _, .mult s, d, i + 1, hi, hi' => by
    simpa [encS, slotTypes] using encS_lt s d.2 i (by simpa [encS] using hi)
      (by simpa [slotTypes] using hi')
  | _, .letter a s, d, 0, _, _ => by simpa [encS, slotTypes] using R.letterCode_lt d.1
  | _, .letter a s, d, i + 1, hi, hi' => by
    simpa [encS, slotTypes] using encS_lt s d.2 i (by simpa [encS] using hi)
      (by simpa [slotTypes] using hi')

/-- The coordinates of a letter position from their code. -/
def letterDecode (a : Fin R.letters) (c : ℕ) (hc : c < R.posDim (some a)) :
    R.Reg × Fin (R.letterDim a) :=
  (⟨c % R.rdim, Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos R.rdim with h | h
      · simp [posDim, h] at hc
      · exact h)⟩,
    ⟨c / R.rdim, by
      rw [Nat.div_lt_iff_lt_mul (by
        rcases Nat.eq_zero_or_pos R.rdim with h | h
        · simp [posDim, h] at hc
        · exact h)]
      simpa [posDim, Nat.mul_comm] using hc⟩)

/-- Decoding the code of a letter coordinate recovers it. -/
theorem letterDecode_code {a : Fin R.letters} (p : R.Reg × Fin (R.letterDim a)) :
    R.letterDecode a (R.letterCode p) (R.letterCode_lt p) = p := by
  obtain ⟨⟨ρ, hρ⟩, ⟨y, hy⟩⟩ := p
  have hr : 0 < R.rdim := by omega
  simp only [letterDecode, letterCode, Prod.mk.injEq, Fin.mk.injEq]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
  · rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hρ, Nat.zero_add]

/-- Coding a decoded value recovers the value. -/
theorem letterCode_decode (a : Fin R.letters) (c : ℕ) (hc : c < R.posDim (some a)) :
    R.letterCode (R.letterDecode a c hc) = c := by
  simp only [letterCode, letterDecode]
  exact Nat.mod_add_div c R.rdim

/-- **Sums over the codes of a letter position** are sums over its coordinates. -/
theorem sum_range_letter {M : Type} [AddCommMonoid M] (a : Fin R.letters) (f : ℕ → M) :
    ∑ q ∈ Finset.range (R.posDim (some a)), f q = ∑ p : R.Reg × Fin (R.letterDim a), f (R.letterCode p) := by
  refine Finset.sum_bij' (fun q hq => R.letterDecode a q (Finset.mem_range.mp hq))
    (fun p _ => R.letterCode p) (fun _ _ => Finset.mem_univ _)
    (fun p _ => Finset.mem_range.mpr (R.letterCode_lt p)) (fun q hq => R.letterCode_decode a q _)
    (fun p _ => R.letterDecode_code p) (fun q hq => by rw [R.letterCode_decode])

/-- Sums over the codes of a multiplier position. -/
theorem sum_range_mult {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ q ∈ Finset.range (R.posDim none), f q = ∑ ρ : R.Reg, f ρ.val := by
  simp only [posDim]
  exact (Fin.sum_univ_eq_sum_range f R.rdim).symm

/-- **The distributed index with the given codes**, if they are in range. -/
def decodeS : ∀ {w : List (Fin R.letters)} (s : SlotWord w), List ℕ → Option (R.SIdx s)
  | _, .nil, [] => some ()
  | _, .nil, _ :: _ => none
  | _, .mult _, [] => none
  | _, .mult s, c :: ls =>
      if h : c < R.rdim then (decodeS s ls).map fun d => (⟨c, h⟩, d) else none
  | _, .letter _ _, [] => none
  | _, .letter a s, c :: ls =>
      if h : c < R.posDim (some a) then (decodeS s ls).map fun d => (R.letterDecode a c h, d)
      else none

/-- Decoding the encoding of a slot index recovers it. -/
theorem decodeS_encS : ∀ {w : List (Fin R.letters)} (s : SlotWord w) (d : R.SIdx s),
    R.decodeS s (R.encS s d) = some d
  | _, .nil, _ => rfl
  | _, .mult s, d => by
    simp [decodeS, encS, d.1.isLt, decodeS_encS s d.2]
  | _, .letter a s, d => by
    simp [decodeS, encS, R.letterCode_lt d.1, decodeS_encS s d.2, R.letterDecode_code d.1]

/-- The letter coordinates of a word with the given codes, if they are in range. -/
def wordOfCodes : ∀ (w : List (Fin R.letters)), List ℕ → Option (WordIdx R.letterDim w)
  | [], [] => some ()
  | [], _ :: _ => none
  | _ :: _, [] => none
  | a :: w, c :: ls =>
      if h : c < R.letterDim a then (wordOfCodes w ls).map fun x => (⟨c, h⟩, x) else none

/-- The codes of the letter coordinates of a word. -/
def wordCodes : ∀ (w : List (Fin R.letters)), WordIdx R.letterDim w → List ℕ
  | [], _ => []
  | _ :: w, x => x.1.val :: wordCodes w x.2

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
