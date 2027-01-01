module

public import SymPlGH.Encoding.Natural
public import Mathlib

/-!
# Fixed-width little-endian blocks of a bit word

A bit word is read as consecutive blocks of a fixed width `c`, each block as a little-endian natural
(`blockValues`). A word of `L * c` bits gives the values of its `L` blocks followed by zeros (`blockValues_ofFn`).
The value of a block of width `c` is a bijection onto the naturals below `2 ^ c` (`blockValueEquiv`). Writing
naturals below `2 ^ c` as blocks of width `c` and reading them back is the identity (`blockValues_flatten_fixedBits`).
-/

@[expose] public section

namespace SymPlGH.GHStatement.CountingEvaluation

open SymPlGH

/-- The consecutive blocks of width `c` of a word, one for each bit, the trailing ones empty. -/
def blocks (c : ℕ) (xs : List Bool) : List (List Bool) :=
  (List.replicate xs.length c).splitLengths xs

/-- The little-endian values of the consecutive blocks of width `c`. -/
def blockValues (c : ℕ) (xs : List Bool) : List ℕ :=
  (blocks c xs).map littleEndianValue

/-- The canonical binary word of `v`, least significant first, padded with zeros to `c` bits. -/
def fixedBits (c v : ℕ) : List Bool :=
  natBitEncoding.encode v ++ List.replicate (c - (natBitEncoding.encode v).length) false

theorem littleEndianValue_append (xs ys : List Bool) :
    littleEndianValue (xs ++ ys) = littleEndianValue xs + 2 ^ xs.length * littleEndianValue ys := by
  induction xs with
  | nil => simp [littleEndianValue]
  | cons b xs ih =>
      simp only [List.cons_append, littleEndianValue, ih, List.length_cons, pow_succ]
      ring

theorem littleEndianValue_lt (xs : List Bool) : littleEndianValue xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [littleEndianValue]
  | cons b xs ih =>
      simp only [littleEndianValue, List.length_cons, pow_succ]
      cases b <;> simp <;> omega

theorem littleEndianValue_replicate_false (k : ℕ) : littleEndianValue (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, littleEndianValue, ih]

theorem littleEndianValue_eq_zero_iff (xs : List Bool) : littleEndianValue xs = 0 ↔ ∀ b ∈ xs, b = false := by
  induction xs with
  | nil => simp [littleEndianValue]
  | cons b xs ih =>
      simp only [littleEndianValue, List.mem_cons, forall_eq_or_imp]
      cases b <;> simp [ih]

theorem length_encode_le {c v : ℕ} (h : v < 2 ^ c) : (natBitEncoding.encode v).length ≤ c := by
  have e := natBitEncoding_size_eq_natSize v
  rw [BitEncoding.size] at e
  rw [e]
  exact Nat.size_le.mpr h

theorem littleEndianValue_fixedBits {c v : ℕ} (_h : v < 2 ^ c) : littleEndianValue (fixedBits c v) = v := by
  rw [fixedBits, littleEndianValue_append, littleEndianValue_replicate_false, littleEndianValue_encodeNat]
  simp

theorem fixedBits_length {c v : ℕ} (h : v < 2 ^ c) : (fixedBits c v).length = c := by
  have := length_encode_le h
  rw [fixedBits, List.length_append, List.length_replicate]
  omega

theorem littleEndianValue_injective {xs ys : List Bool} (hl : xs.length = ys.length)
    (h : littleEndianValue xs = littleEndianValue ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
      cases ys with
      | nil => simp at hl
      | cons b ys =>
          simp only [littleEndianValue] at h
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          have hab : a = b := by
            have h2 := h
            cases a <;> cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] at h2 <;> first | rfl | omega
          subst hab
          have : littleEndianValue xs = littleEndianValue ys := by
            have h2 := h
            cases a <;> simp only [Bool.toNat_false, Bool.toNat_true] at h2 <;> omega
          rw [ih hl this]

/-- **The value of a block of width `c`, as a bijection onto the naturals below `2 ^ c`.** -/
noncomputable def blockValueEquiv (c : ℕ) : (Fin c → Bool) ≃ Fin (2 ^ c) :=
  Equiv.ofBijective (fun f => ⟨littleEndianValue (List.ofFn f), by
      simpa using littleEndianValue_lt (List.ofFn f)⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun f g h => ?_, by simp⟩
    have h' := congrArg Fin.val h
    exact List.ofFn_injective (littleEndianValue_injective (by simp) h'))

@[simp] theorem blockValueEquiv_apply_val (c : ℕ) (f : Fin c → Bool) :
    ((blockValueEquiv c f : Fin (2 ^ c)) : ℕ) = littleEndianValue (List.ofFn f) :=
  rfl

/-- Splitting a flattened list of blocks of length `c` by enough lengths `c` gives the blocks, then empty ones. -/
theorem splitLengths_flatten (c : ℕ) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = c) (N : ℕ)
    (hN : B.length ≤ N) :
    (List.replicate N c).splitLengths B.flatten = B ++ List.replicate (N - B.length) [] := by
  induction B generalizing N with
  | nil =>
      simp only [List.flatten_nil, List.nil_append, List.length_nil, Nat.sub_zero]
      induction N with
      | zero => simp
      | succ N ih => simp [List.replicate_succ, List.splitLengths_cons, ih (Nat.zero_le _)]
  | cons b B ih =>
      obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
      have hb := hB b (by simp)
      rw [List.replicate_succ, List.splitLengths_cons, List.flatten_cons, ← hb, List.take_left,
        List.drop_left, hb, ih (fun x hx => hB x (by simp [hx])) N (by simp at hN; omega)]
      simp

/-- **The block values of a word of `L * c` bits** are the values of its `L` blocks, followed by zeros. -/
theorem blockValues_ofFn (c L : ℕ) (hc : 0 < c) (w : Fin (L * c) → Bool) :
    blockValues c (List.ofFn w) =
      List.ofFn (fun k : Fin L => littleEndianValue (List.ofFn fun i : Fin c => w ⟨k * c + i, by
          have := k.isLt; have := i.isLt; nlinarith⟩)) ++ List.replicate (L * c - L) 0 := by
  rw [blockValues, blocks, List.length_ofFn, List.ofFn_mul, splitLengths_flatten c _ (by simp)]
  · simp [List.map_ofFn, Function.comp_def, littleEndianValue]
  · simp only [List.length_ofFn]
    exact Nat.le_mul_of_pos_right L hc

/-- **Writing naturals below `2 ^ c` as blocks and reading them back.** -/
theorem blockValues_flatten_fixedBits (c : ℕ) (hc : 0 < c) (vs : List ℕ) (hv : ∀ v ∈ vs, v < 2 ^ c) :
    blockValues c (vs.map (fixedBits c)).flatten = vs ++ List.replicate ((vs.map (fixedBits c)).flatten.length -
      vs.length) 0 := by
  have hB : ∀ b ∈ vs.map (fixedBits c), b.length = c := by
    intro b hb
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hb
    exact fixedBits_length (hv v hv')
  have hlen : (vs.map (fixedBits c)).flatten.length = vs.length * c := by
    rw [List.length_flatten, List.map_map]
    rw [List.map_congr_left (g := fun _ => c) (fun v hv' => by
      simp only [Function.comp_apply]; exact fixedBits_length (hv v hv'))]
    simp
  rw [blockValues, blocks, splitLengths_flatten c _ hB _ (by simp [hlen]; exact Nat.le_mul_of_pos_right _ hc)]
  simp only [List.map_append, List.map_map, List.map_replicate, List.length_map]
  congr 1
  · conv_rhs => rw [← List.map_id vs]
    exact List.map_congr_left fun v hv' => littleEndianValue_fixedBits (hv v hv')

end SymPlGH.GHStatement.CountingEvaluation
