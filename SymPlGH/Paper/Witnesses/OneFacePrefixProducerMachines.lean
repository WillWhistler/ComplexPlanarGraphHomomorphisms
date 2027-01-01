module

public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerSums

/-!
# Small machines for the prefix sums

* `fp_eq_bits`: comparing a bit list with a fixed list.
* `fp_findCode`: the first value of a fixed list whose code is a given bit list.
* `tableValue`: the value of a block read from the table of the codes of the
  values below `2^b`; it is the value of every block of length `b`
  (`tableValue_eq_blockValue`).
* `fp_int_sum`: finite sums of integer functions computed in polynomial time.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarHom.Complexity

/-- Bit encodings of the machine interface. -/
local notation "Bits" => PlanarHom.Complexity.BitEncoding

theorem fp_boolToNat : FP BitEncoding.bool BitEncoding.nat Bool.toNat := by
  have hp : FP BitEncoding.bool BitEncoding.bool (fun b : Bool => decide (b = true)) :=
    (fp_id BitEncoding.bool).congr fun b => by cases b <;> rfl
  refine (FP.ite hp (fp_const _ BitEncoding.nat 1) (fp_const _ BitEncoding.nat 0)).congr fun b => ?_
  cases b <;> rfl

theorem map_toNat_injective : Function.Injective (List.map Bool.toNat) :=
  List.map_injective_iff.2 fun a b h => by cases a <;> cases b <;> simp_all

theorem fp_eq_bits (L : List Bool) :
    FP BitEncoding.bool.list BitEncoding.bool (fun l => decide (l = L)) := by
  have hm := PlanarHom.ListMapMachines.fp_map BitEncoding.bool BitEncoding.nat Bool.toNat
      fp_boolToNat
  have hp := (hm.pair (fp_const _ BitEncoding.nat.list (L.map Bool.toNat))).comp
    PlanarHom.NatWordComparisonMachines.fp_equal
  refine hp.congr fun l => ?_
  simp only [Function.comp_apply]
  exact decide_eq_decide.2 ⟨fun h => map_toNat_injective h, fun h => by rw [h]⟩

/-- The first value of `L` whose code is `l`, or zero. -/
def findCode (code : ℕ → List Bool) (L : List ℕ) (l : List Bool) : ℕ :=
  (L.find? fun c => decide (code c = l)).getD 0

theorem fp_findCode (code : ℕ → List Bool) (L : List ℕ) :
    FP BitEncoding.bool.list BitEncoding.nat (findCode code L) := by
  induction L with
  | nil => exact (fp_const _ _ 0).congr fun l => rfl
  | cons c L ih =>
    have ht : FP BitEncoding.bool.list BitEncoding.bool (fun l => decide (code c = l)) :=
      (fp_eq_bits (code c)).congr fun l => decide_eq_decide.2 eq_comm
    refine (FP.ite ht (fp_const _ BitEncoding.nat c) ih).congr fun l => ?_
    unfold findCode
    by_cases h : code c = l
    · simp [h]
    · simp [h]

/-- The value of a block of `b` bits, read from the table of the codes of the
values below `2^b`. -/
def tableValue (b : ℕ) (l : List Bool) : ℕ := findCode (colourCode b) (List.range (2 ^ b)) l

theorem tableValue_eq_blockValue {b : ℕ} {l : List Bool} (hl : l.length = b) :
    tableValue b l = blockValue l := by
  unfold tableValue findCode
  cases h : (List.range (2 ^ b)).find? (fun c => decide (colourCode b c = l)) with
  | none =>
    exfalso
    have hlt : blockValue l < 2 ^ b := hl ▸ blockValue_lt l
    have := List.find?_eq_none.1 h (blockValue l) (List.mem_range.2 hlt)
    apply this
    rw [decide_eq_true_eq, ← hl, colourCode_blockValue]
  | some c =>
    have hc := List.find?_some h
    have hmem := List.mem_of_find?_eq_some h
    rw [decide_eq_true_eq] at hc
    exact (colourCode_eq_iff (List.mem_range.1 hmem) hl).1 hc

theorem fp_tableValue (b : ℕ) : FP BitEncoding.bool.list BitEncoding.nat (tableValue b) :=
  fp_findCode (colourCode b) (List.range (2 ^ b))

theorem fp_int_finset_sum {α ι : Type} [DecidableEq ι] (ea : Bits α) (s : Finset ι)
    (f : ι → α → ℤ) (hf : ∀ i ∈ s, FP ea BitEncoding.int (f i)) :
    FP ea BitEncoding.int (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => exact (fp_const ea BitEncoding.int 0).congr fun a => by simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact ((h1.pair h2).comp PlanarHom.BinaryArithmetic.fp_integer_addition).congr fun a => by
      simp [Finset.sum_insert hi]

end SymPlGH.Paper.Witnesses
