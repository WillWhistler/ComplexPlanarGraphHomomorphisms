module

public import SymPlGH.Even.Direct.OrbitKeysNodes
public import SymPlGH.Algorithm.Bands.SeedRuns

/-!
# The keys of the values appended by the records

Lemma 14.34 (operation 2 of the interval calculation, with a complete turn repeated `k` times
reconstructed at once).

On the band system of the doubled ends a code is a mark, and the function of a code flips the orientation of a value
(a coordinate and an orientation, `flipV`) by its parity (`bitOf`, `fnEval_flipV`). A value is read as a key through
the key of its coordinate, in its orientation (`keyOfVal`). The keys of the values a record appends are then the
seeds of its own coordinates, a slice of the keys of the word read in the other orientation for an odd code, or the
blocks of a batch, alternating between the two orientations for an odd code of the winner (`map_keyOfVal_iso`,
`map_keyOfVal_move`, `map_keyOfVal_batch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns

/-! ## The parity of the codes -/

/-- **A value read with the orientation flipped** when flagged. -/
def flipV (b : Bool) (v : ℕ × Bool) : ℕ × Bool := (v.1, xor v.2 b)

/-- An orientation flipped when flagged. -/
def flipB (b q : Bool) : Bool := xor q b

/-- **The parity of a code** of a function program of marks. -/
def bitOf (fp : List (FnNode Bool)) (f : ℕ) : Bool := fnEval flipB fp f false

/-- Flipping values with the flag `false` is the identity. -/
theorem flipV_false : flipV false = id := by
  funext v
  simp [flipV]

/-- Flipping booleans with the flag `false` is the identity. -/
theorem flipB_false : flipB false = id := by
  funext q
  simp [flipB]

/-- Flipping values composes by the exclusive or. -/
theorem flipV_comp (a c : Bool) : flipV a ∘ flipV c = flipV (xor a c) := by
  funext v
  simp only [Function.comp_apply, flipV]
  cases a <;> cases c <;> cases v.2 <;> rfl

/-- Flipping booleans composes by the exclusive or. -/
theorem flipB_comp (a c : Bool) : flipB a ∘ flipB c = flipB (xor a c) := by
  funext q
  simp only [Function.comp_apply, flipB]
  cases a <;> cases c <;> cases q <;> rfl

/-- The flip of values read at an index is the flip by the flag there. -/
theorem getD_map_flipV (βs : List Bool) (a : ℕ) : (βs.map flipV).getD a id = flipV (βs.getD a false) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases βs[a]? <;> simp [flipV_false]

/-- The flip of booleans read at an index is the flip by the flag there. -/
theorem getD_map_flipB (βs : List Bool) (a : ℕ) : (βs.map flipB).getD a id = flipB (βs.getD a false) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases βs[a]? <;> simp [flipB_false]

/-- The functions of a function program of marks on values and on orientations are the flips by the same parities. -/
theorem fnValuesFrom_flip (ps : List (FnNode Bool)) : ∀ βs : List Bool,
    ∃ βs' : List Bool, fnValuesFrom flipV (βs.map flipV) ps = βs'.map flipV ∧
      fnValuesFrom flipB (βs.map flipB) ps = βs'.map flipB := by
  induction ps with
  | nil => exact fun βs => ⟨βs, rfl, rfl⟩
  | cons n rest ih =>
      intro βs
      obtain ⟨β, h1, h2⟩ : ∃ β, n.read flipV (βs.map flipV) = flipV β ∧ n.read flipB (βs.map flipB) = flipB β := by
        cases n with
        | base b => exact ⟨b, rfl, rfl⟩
        | comp a c =>
            refine ⟨xor (βs.getD a false) (βs.getD c false), ?_, ?_⟩
            · simp only [FnNode.read, getD_map_flipV, flipV_comp]
            · simp only [FnNode.read, getD_map_flipB, flipB_comp]
      obtain ⟨βs', e1, e2⟩ := ih (βs ++ [β])
      refine ⟨βs', ?_, ?_⟩
      · change fnValuesFrom flipV (βs.map flipV ++ [n.read flipV (βs.map flipV)]) rest = _
        rw [h1, ← e1, List.map_append, List.map_singleton]
      · change fnValuesFrom flipB (βs.map flipB ++ [n.read flipB (βs.map flipB)]) rest = _
        rw [h2, ← e2, List.map_append, List.map_singleton]

/-- **The function of a code flips the orientation by its parity.** -/
theorem fnEval_flipV (fp : List (FnNode Bool)) (f : ℕ) : fnEval flipV fp f = flipV (bitOf fp f) := by
  obtain ⟨βs', e1, e2⟩ := fnValuesFrom_flip fp []
  simp only [List.map_nil] at e1 e2
  unfold bitOf fnEval
  rw [e1, e2, getD_map_flipV, getD_map_flipB]
  simp [flipB]

/-- **The code of an address as a function on values.** -/
def codeV (fp : List (FnNode Bool)) (f : ℕ) : Function.End (ℕ × Bool) := endOf (fnEval flipV fp f)

/-- The action of a code on a value is the flip by the bit of the function. -/
theorem codeV_smul (fp : List (FnNode Bool)) (f : ℕ) (v : ℕ × Bool) : codeV fp f • v = flipV (bitOf fp f) v := by
  show fnEval flipV fp f v = _
  rw [fnEval_flipV]

/-- The action of a power of a code flips by the bit when the exponent is odd. -/
theorem codeV_pow_smul (fp : List (FnNode Bool)) (f : ℕ) :
    ∀ (j : ℕ) (v : ℕ × Bool), (codeV fp f) ^ j • v = flipV (bitOf fp f && j % 2 == 1) v
  | 0, v => by
      show v = _
      cases v.2 <;> simp [flipV]
  | j + 1, v => by
      rw [pow_succ, mul_smul, codeV_smul, codeV_pow_smul fp f j]
      simp only [flipV]
      by_cases hj : j % 2 = 1
      · have h2 : ¬ (j + 1) % 2 = 1 := by omega
        cases bitOf fp f <;> cases v.2 <;> simp [hj, h2]
      · have h2 : (j + 1) % 2 = 1 := by omega
        cases bitOf fp f <;> cases v.2 <;> simp [hj, h2]

/-! ## The keys of the values -/

/-- A key read in the other orientation when flagged. -/
def flipKey (b : Bool) (k : ℕ × Bool) : ℕ × Bool := (k.1, xor k.2 b)

/-- Flipping keys maps the flip over the keys. -/
theorem flipKeys_eq_map (b : Bool) (l : List (ℕ × Bool)) : flipKeys b l = l.map (flipKey b) := rfl

/-- **The key of a value**: the key of its coordinate, read in its orientation. -/
def keyOfVal (kA : ℕ → ℕ × Bool) (v : ℕ × Bool) : ℕ × Bool := flipKey v.2 (kA v.1)

/-- The key of a flipped value is the flipped key. -/
theorem keyOfVal_flipV (kA : ℕ → ℕ × Bool) (b : Bool) (v : ℕ × Bool) :
    keyOfVal kA (flipV b v) = flipKey b (keyOfVal kA v) := by
  simp only [keyOfVal, flipV, flipKey]
  cases b <;> cases v.2 <;> cases (kA v.1).2 <;> rfl

/-- The seed of a coordinate: the coordinate, read forward. -/
def seed0 (μ : ℕ) : ℕ × Bool := (μ, false)

/-- The key of a seed value is the given key. -/
theorem keyOfVal_seed0 (kA : ℕ → ℕ × Bool) (μ : ℕ) : keyOfVal kA (seed0 μ) = kA μ := by
  simp [keyOfVal, seed0, flipKey]

/-- Mapping a slice of values is the slice of the mapped values. -/
theorem map_sliceV {α β : Type} (g : α → β) (u : List α) (s l : ℕ) (ρ : Bool) :
    (sliceV u s l ρ).map g = sliceV (u.map g) s l ρ := by
  unfold sliceV
  cases ρ <;> simp [List.map_take, List.map_drop, List.map_reverse]

variable (kA : ℕ → ℕ × Bool) (fp : List (FnNode Bool))

/-- **The keys of an isolated interval**: the keys of the least coordinates, the others the keys of their partners in
the other orientation for an odd code. -/
theorem map_keyOfVal_iso (u : List (ℕ × Bool)) (w : ℕ) (ρ : Bool) (f : ℕ) :
    (valPartG (seedWriter seed0) u ((CRecord.iso w ρ f).map (codeV fp))).map (keyOfVal kA) =
      (List.range w).map fun o => if ρ = true ∧ w - 1 - o < o then flipKey (bitOf fp f) (kA (u.length + (w - 1 - o)))
        else kA (u.length + o) := by
  simp only [CRecord.map, valPartG, seedWriter, seedWord, List.map_map]
  refine List.map_congr_left fun o _ => ?_
  simp only [Function.comp_apply]
  split_ifs
  · rw [codeV_smul, keyOfVal_flipV, keyOfVal_seed0]
  · rw [keyOfVal_seed0]

/-- **The keys of a moved interval**: a slice of the keys of the word, read in the other orientation for an odd
code. -/
theorem map_keyOfVal_move (u : List (ℕ × Bool)) (l s : ℕ) (ρ : Bool) (f : ℕ) :
    (valPartG (seedWriter seed0) u ((CRecord.move l s ρ f).map (codeV fp))).map (keyOfVal kA) =
      flipKeys (bitOf fp f) (sliceV (u.map (keyOfVal kA)) s l ρ) := by
  simp only [CRecord.map, valPartG, List.map_map, flipKeys_eq_map]
  rw [← map_sliceV, List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply, codeV_smul, keyOfVal_flipV]

/-- **The keys of a batch of an image winner**: the last keys of the word, under the powers of the code of the winner
from the first. -/
theorem map_keyOfVal_batch_img (u : List (ℕ × Bool)) (k t : ℕ) (sl : List (ℕ × ℕ × Bool × ℕ)) :
    (valPartG (seedWriter seed0) u ((CRecord.batch k t sl true).map (codeV fp))).map (keyOfVal kA) =
      (List.range k).flatMap fun j => flipKeys (bitOf fp t && (j + 1) % 2 == 1)
        ((u.map (keyOfVal kA)).drop (u.length - (sl.map fun x => x.2.1).sum)) := by
  simp only [CRecord.map, valPartG, batchPart, ↓reduceIte, List.map_flatMap, List.map_map, Function.comp_def]
  refine List.flatMap_congr fun j _ => ?_
  rw [flipKeys_eq_map]
  simp only [List.map_drop, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply, codeV_pow_smul, keyOfVal_flipV]

/-- **The keys of a batch of a source winner**: the slices of the keys of the word under their codes, under the powers
of the code of the winner from the highest. -/
theorem map_keyOfVal_batch_src (u : List (ℕ × Bool)) (k t : ℕ) (sl : List (ℕ × ℕ × Bool × ℕ)) :
    (valPartG (seedWriter seed0) u ((CRecord.batch k t sl false).map (codeV fp))).map (keyOfVal kA) =
      (List.range k).reverse.flatMap fun j => flipKeys (bitOf fp t && j % 2 == 1)
        (sl.flatMap fun x => flipKeys (bitOf fp x.2.2.2) (sliceV (u.map (keyOfVal kA)) x.1 x.2.1 x.2.2.1)) := by
  simp only [CRecord.map, valPartG, batchPart, Bool.false_eq_true, ↓reduceIte, List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  rw [flipKeys_eq_map, List.map_flatMap]
  refine List.flatMap_congr fun x _ => ?_
  rw [flipKeys_eq_map, List.map_map, List.map_map, ← map_sliceV, List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply, mul_smul, codeV_smul, codeV_pow_smul, keyOfVal_flipV]

end SymPlGH.Record.Direct.OrbitKeys
