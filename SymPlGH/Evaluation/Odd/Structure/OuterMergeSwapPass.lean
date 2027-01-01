module

public import SymPlGH.Evaluation.Odd.Structure.OuterMergeSwap
public import SymPlGH.Evaluation.Odd.Structure.OuterStepSpectators
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairFrame

/-!
# The exchange of two pairs is the passage of a pair through a pair (Section 13, Lemma 15.17)

The crossings of the codes extend to words by cabling, permutations of the full frame are
actual, and the passage through a word is the successive passage through its letters (Lemmas 13.19 and 15.17).

The exchange `pairBlockSwap` of the wires of the two pairs, compressed by the coordinates of the frame with two pairs,
is the identity of the old coordinates beside the passage of one pair through the other:

* `blockSwapFour`: the exchange of the first two of four wires with the last two, by four adjacent exchanges;
  `pairBlockSwap_eq_viaEmbedding`: the exchange of the pairs is it on the wires of the pairs;
* `placedExchange_four_*`: the adjacent exchanges of four wires entrywise;
* `blockSwapFour_apply_points`: **on the points of two pairs the exchange of the pairs is the passage
  `slotPairPass (pairCarrier F)` of the second pair through the first**;
* `fusedAdjoinedIota_pairBlockSwap_apply`: the compression by the coordinates of the frame with two pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure Equiv
open scoped Kronecker

/-! ### Four wires -/

section FourWires

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The cables of four wires as quadruples of labels. -/
def fourWires : C × C × C × C ≃ (Fin 4 → C) where
  toFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  invFun z := (z 0, z 1, z 2, z 3)
  left_inv _ := rfl
  right_inv z := by
    funext i
    fin_cases i <;> rfl

/-- A sum over colourings of four wires is the fourfold iterated sum over the colour of each wire. -/
theorem sum_fourWires (G : (Fin 4 → C) → ℂ) : ∑ z, G z = ∑ a, ∑ b, ∑ c, ∑ d, G ![a, b, c, d] := by
  rw [← fourWires.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)

/-- Entries of the exchange placed on wires 0 and 1 of four: the two-wire exchange on those wires,
    with wires 2 and 3 kept. -/
theorem placedExchange_four_zero (y z : Fin 4 → C) :
    placedExchange (n := 3) R 0 y z = if y 2 = z 2 ∧ y 3 = z 3 then R ![y 0, y 1] ![z 0, z 1] else 0 := by
  rw [placedExchange, localizeMatrix_apply]
  have e1 : ∀ w : Fin 4 → C, w ∘ adjacentWirePorts (0 : Fin 3) = ![w 0, w 1] := by
    intro w
    funext q
    fin_cases q <;> rfl
  have e3 : EqualOffPorts (adjacentWirePorts (0 : Fin 3)) y z ↔ y 2 = z 2 ∧ y 3 = z 3 := by
    constructor
    · intro h
      refine ⟨h 2 ?_, h 3 ?_⟩ <;> rintro ⟨q, hq⟩ <;> fin_cases q <;> simp [adjacentWirePorts, Fin.ext_iff] at hq
    · rintro ⟨h2, h3⟩ j hj
      fin_cases j
      · exact absurd ⟨0, rfl⟩ hj
      · exact absurd ⟨1, rfl⟩ hj
      · exact h2
      · exact h3
  rw [e1, e1]
  by_cases h : y 2 = z 2 ∧ y 3 = z 3
  · rw [ite_eq_left (e3.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (e3.mp h')), ite_eq_right h]

/-- Entries of the exchange placed on wires 1 and 2 of four: the two-wire exchange on those wires,
    with wires 0 and 3 kept. -/
theorem placedExchange_four_one (y z : Fin 4 → C) :
    placedExchange (n := 3) R 1 y z = if y 0 = z 0 ∧ y 3 = z 3 then R ![y 1, y 2] ![z 1, z 2] else 0 := by
  rw [placedExchange, localizeMatrix_apply]
  have e1 : ∀ w : Fin 4 → C, w ∘ adjacentWirePorts (1 : Fin 3) = ![w 1, w 2] := by
    intro w
    funext q
    fin_cases q <;> rfl
  have e3 : EqualOffPorts (adjacentWirePorts (1 : Fin 3)) y z ↔ y 0 = z 0 ∧ y 3 = z 3 := by
    constructor
    · intro h
      refine ⟨h 0 ?_, h 3 ?_⟩ <;> rintro ⟨q, hq⟩ <;> fin_cases q <;> simp [adjacentWirePorts, Fin.ext_iff] at hq
    · rintro ⟨h0, h3⟩ j hj
      fin_cases j
      · exact h0
      · exact absurd ⟨0, rfl⟩ hj
      · exact absurd ⟨1, rfl⟩ hj
      · exact h3
  rw [e1, e1]
  by_cases h : y 0 = z 0 ∧ y 3 = z 3
  · rw [ite_eq_left (e3.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (e3.mp h')), ite_eq_right h]

/-- Entries of the exchange placed on wires 2 and 3 of four: the two-wire exchange on those wires,
    with wires 0 and 1 kept. -/
theorem placedExchange_four_two (y z : Fin 4 → C) :
    placedExchange (n := 3) R 2 y z = if y 0 = z 0 ∧ y 1 = z 1 then R ![y 2, y 3] ![z 2, z 3] else 0 := by
  rw [placedExchange, localizeMatrix_apply]
  have e1 : ∀ w : Fin 4 → C, w ∘ adjacentWirePorts (2 : Fin 3) = ![w 2, w 3] := by
    intro w
    funext q
    fin_cases q <;> rfl
  have e3 : EqualOffPorts (adjacentWirePorts (2 : Fin 3)) y z ↔ y 0 = z 0 ∧ y 1 = z 1 := by
    constructor
    · intro h
      refine ⟨h 0 ?_, h 1 ?_⟩ <;> rintro ⟨q, hq⟩ <;> fin_cases q <;> simp [adjacentWirePorts, Fin.ext_iff] at hq
    · rintro ⟨h0, h1⟩ j hj
      fin_cases j
      · exact h0
      · exact h1
      · exact absurd ⟨0, rfl⟩ hj
      · exact absurd ⟨1, rfl⟩ hj
  rw [e1, e1]
  by_cases h : y 0 = z 0 ∧ y 1 = z 1
  · rw [ite_eq_left (e3.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (e3.mp h')), ite_eq_right h]

/-- Entries of the exchange placed on wires 0 and 1 of four, applied to a matrix, as a double sum
    over the new colours of those wires. -/
theorem placedExchange_four_zero_mul {β : Type} (M : Matrix (Fin 4 → C) β ℂ) (y : Fin 4 → C) (x : β) :
    (placedExchange (n := 3) R 0 * M) y x = ∑ a, ∑ b, R ![y 0, y 1] ![a, b] * M ![a, b, y 2, y 3] x := by
  rw [Matrix.mul_apply, sum_fourWires]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (y 2) (fun c _ hc => Finset.sum_eq_zero fun d _ => by
      rw [placedExchange_four_zero, ite_eq_right (fun h => hc h.1.symm), zero_mul]) (by simp),
    Finset.sum_eq_single (y 3) (fun d _ hd => by
      rw [placedExchange_four_zero, ite_eq_right (fun h => hd h.2.symm), zero_mul]) (by simp),
    placedExchange_four_zero, ite_eq_left ⟨rfl, rfl⟩]
  rfl

/-- Entries of the exchange placed on wires 1 and 2 of four, applied to a matrix, as a double sum
    over the new colours of those wires. -/
theorem placedExchange_four_one_mul {β : Type} (M : Matrix (Fin 4 → C) β ℂ) (y : Fin 4 → C) (x : β) :
    (placedExchange (n := 3) R 1 * M) y x = ∑ b, ∑ c, R ![y 1, y 2] ![b, c] * M ![y 0, b, c, y 3] x := by
  rw [Matrix.mul_apply, sum_fourWires, Finset.sum_eq_single (y 0) (fun a _ ha => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by
        rw [placedExchange_four_one, ite_eq_right (fun h => ha h.1.symm), zero_mul]) (by simp)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (y 3) (fun d _ hd => by
      rw [placedExchange_four_one, ite_eq_right (fun h => hd h.2.symm), zero_mul]) (by simp),
    placedExchange_four_one, ite_eq_left ⟨rfl, rfl⟩]
  rfl

/-- Entries of the exchange placed on wires 2 and 3 of four, applied to a matrix, as a double sum
    over the new colours of those wires. -/
theorem placedExchange_four_two_mul {β : Type} (M : Matrix (Fin 4 → C) β ℂ) (y : Fin 4 → C) (x : β) :
    (placedExchange (n := 3) R 2 * M) y x = ∑ c, ∑ d, R ![y 2, y 3] ![c, d] * M ![y 0, y 1, c, d] x := by
  rw [Matrix.mul_apply, sum_fourWires, Finset.sum_eq_single (y 0) (fun a _ ha => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by
        rw [placedExchange_four_two, ite_eq_right (fun h => ha h.1.symm), zero_mul]) (by simp),
    Finset.sum_eq_single (y 1) (fun b _ hb => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by
        rw [placedExchange_four_two, ite_eq_right (fun h => hb h.2.symm), zero_mul]) (by simp)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [placedExchange_four_two, ite_eq_left ⟨rfl, rfl⟩]
  rfl

/-- The four adjacent exchanges carrying the last two of four wires before the first two, entrywise, the first and
last labels of the input read off. -/
theorem placedExchange_four_word_apply (y x : Fin 4 → C) :
    (placedExchange (n := 3) R 1 * (placedExchange (n := 3) R 0 * (placedExchange (n := 3) R 2 *
        placedExchange (n := 3) R 1))) y x =
      ∑ b, ∑ c, R ![y 1, y 2] ![b, c] * ∑ b', R ![y 0, b] ![x 0, b'] * ∑ c', R ![c, y 3] ![c', x 3] *
        R ![b', c'] ![x 1, x 2] := by
  rw [placedExchange_four_one_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [placedExchange_four_zero_mul, Finset.sum_eq_single (x 0)]
  · refine Finset.sum_congr rfl fun b' _ => ?_
    congr 1
    rw [placedExchange_four_two_mul]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_eq_single (x 3)]
    · rw [placedExchange_four_one, ite_eq_left ⟨rfl, rfl⟩]
      rfl
    · intro d _ hd
      rw [placedExchange_four_one, ite_eq_right (fun h => hd h.2), mul_zero]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [placedExchange_four_two_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun d _ => ?_)
    rw [placedExchange_four_one, ite_eq_right (fun h => ha h.1), mul_zero]
  · simp

end FourWires

/-! ### The exchange of the two pairs on the wires of the pairs -/

/-- **The exchange of the first two of four wires with the last two**, by four adjacent exchanges. -/
def blockSwapFour : Perm (Fin (3 + 1)) := adjacentSwap 1 * adjacentSwap 0 * adjacentSwap 2 * adjacentSwap 1

/-- The block swap of four strands exchanges the pairs `{0, 1}` and `{2, 3}`. -/
theorem blockSwapFour_val (j : Fin (3 + 1)) :
    (blockSwapFour j).val = if j.val = 0 then 2 else if j.val = 1 then 3 else if j.val = 2 then 0 else 1 := by
  fin_cases j <;> decide

/-- The swap of two adjacent pairs of strands is an involution. -/
theorem pairBlockSwap_inv (n : ℕ) : (pairBlockSwap n)⁻¹ = pairBlockSwap n := by
  have h : (pairBlockSwap n)⁻¹ * (pairBlockSwap n)⁻¹ = 1 := by
    refine Equiv.ext fun k => Fin.ext ?_
    rw [Perm.mul_apply, pairBlockSwap_inv_val, pairBlockSwap_inv_val, Perm.one_apply]
    split_ifs <;> omega
  rw [mul_eq_one_iff_eq_inv.mp h, inv_inv]

/-- The four wires of the two pairs among the wires of the frame with two pairs. -/
abbrev pairWiresEmb (n : ℕ) : Fin (3 + 1) ↪ Fin (n + 2 * 2 + 1 + 1) :=
  spectatorEmb (n + 2) (3 + 1) (n + 2 * 2 + 1 + 1) (by omega)

/-- The embedding of the four pair wires sends `j` to `n + 2 + j`. -/
theorem pairWiresEmb_val (n : ℕ) (j : Fin (3 + 1)) : (pairWiresEmb n j).val = n + 2 + j.val := rfl

/-- **The exchange of the pairs is the exchange of the first two of their four wires with the last two.** -/
theorem pairBlockSwap_eq_viaEmbedding (n : ℕ) :
    pairBlockSwap n = Perm.viaEmbeddingHom (pairWiresEmb n) blockSwapFour := by
  rw [← pairBlockSwap_inv]
  refine Equiv.ext fun k => Fin.ext ?_
  rw [Perm.viaEmbeddingHom_apply, pairBlockSwap_inv_val]
  by_cases h : k.val < n + 2
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ (by
      rintro ⟨j, hj⟩
      have e1 := congrArg Fin.val hj
      rw [pairWiresEmb_val] at e1
      omega)]
    split_ifs <;> omega
  · have hk := k.isLt
    have e : k = pairWiresEmb n ⟨k.val - (n + 2), by omega⟩ := Fin.ext (by
      rw [pairWiresEmb_val]
      show k.val = n + 2 + (k.val - (n + 2))
      omega)
    rw [e, Perm.viaEmbedding_apply, pairWiresEmb_val, pairWiresEmb_val, blockSwapFour_val]
    split_ifs <;> omega

variable (F : CodeFamily Bool)

/-- **On the wires of the pairs, the exchange of the pairs is localized** to the exchange of four wires. -/
theorem fρ_pairBlockSwap (n : ℕ) :
    F.fρ (n + 2 * 2) (pairBlockSwap n) = localizeMatrix (pairWiresEmb n) (F.fρ 2 blockSwapFour) := by
  rw [pairBlockSwap_eq_viaEmbedding]
  exact physicalExchangeRepresentation_viaEmbedding F.fR F.fR_square F.fR_braid _ (spectatorEmb_consecutive _) _

/-- The representation of the block swap of four strands is the product of four placed two-wire
    exchanges. -/
theorem fρ_blockSwapFour :
    F.fρ 2 blockSwapFour = placedExchange (n := 3) F.fR 1 * (placedExchange (n := 3) F.fR 0 *
      (placedExchange (n := 3) F.fR 2 * placedExchange (n := 3) F.fR 1)) := by
  simp only [blockSwapFour, map_mul, CodeFamily.fρ, physicalExchangeRepresentation_swap, Matrix.mul_assoc]

/-! ### The exchange on the points of two pairs -/

/-- The points of one code among the points of the fused code: a sum vanishing off one sort is the sum over that
sort. -/
theorem sum_pt_of_sort (s : Bool) (G : F.Pt → ℂ) (h : ∀ p : F.Pt, p.1 ≠ s → G p = 0) :
    ∑ p, G p = ∑ x : F.X s, G ⟨s, x⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_bool]
  cases s
  · rw [Finset.sum_eq_zero fun x _ => h ⟨true, x⟩ (by simp), zero_add]
  · rw [Finset.sum_eq_zero fun x _ => h ⟨false, x⟩ (by simp), add_zero]

/-- The entry `fR u v` of the two-wire exchange vanishes unless the sort of the column point `v 0`
    matches the sort of the row point `u 1`. -/
theorem fR_eq_zero_left {u v : Fin 2 → F.Pt} (h : (v 0).1 ≠ (u 1).1) : F.fR u v = 0 :=
  by_contra fun hne => h (F.fR_ne_zero hne).1

/-- The entry `fR u v` of the two-wire exchange vanishes unless the sort of the column point `v 1`
    matches the sort of the row point `u 0`. -/
theorem fR_eq_zero_right {u v : Fin 2 → F.Pt} (h : (v 1).1 ≠ (u 0).1) : F.fR u v = 0 :=
  by_contra fun hne => h (F.fR_ne_zero hne).2

/-- On points of given sorts, the two-wire exchange is the crossing of the two codes. -/
theorem fR_mk (s t : Bool) (a b : F.X s) (y z : F.X t) :
    F.fR ![⟨t, y⟩, ⟨s, a⟩] ![⟨s, b⟩, ⟨t, z⟩] = F.cross s t (y, a) (b, z) :=
  F.fusedCross_mk s t a b y z

/-- **The exchange of four wires on points of the sorts of two pairs**, by the crossings of the codes. -/
theorem placedExchange_four_word_points (p0 q0 r0 s0 : F.X false) (p1 q1 r1 s1 : F.X true) :
    ∑ b : F.Pt, ∑ c : F.Pt, F.fR ![⟨true, p1⟩, ⟨false, q0⟩] ![b, c] * ∑ b' : F.Pt,
        F.fR ![⟨false, p0⟩, b] ![⟨false, r0⟩, b'] * ∑ c' : F.Pt, F.fR ![c, ⟨true, q1⟩] ![c', ⟨true, s1⟩] *
          F.fR ![b', c'] ![⟨true, r1⟩, ⟨false, s0⟩] =
      ∑ b : F.X false, ∑ c : F.X true, F.cross false true (p1, q0) (b, c) * ∑ b' : F.X false,
        F.cross false false (p0, b) (r0, b') * ∑ c' : F.X true, F.cross true true (c, q1) (c', s1) *
          F.cross true false (b', c') (r1, s0) := by
  rw [sum_pt_of_sort F false _ (fun b hb => Finset.sum_eq_zero fun c _ => by
    rw [fR_eq_zero_left F hb, zero_mul])]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_pt_of_sort F true _ (fun c hc => by rw [fR_eq_zero_right F hc, zero_mul])]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [fR_mk]
  congr 1
  rw [sum_pt_of_sort F false _ (fun b' hb' => by rw [fR_eq_zero_right F hb', zero_mul])]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [fR_mk]
  congr 1
  rw [sum_pt_of_sort F true _ (fun c' hc' => by rw [fR_eq_zero_left F hc', zero_mul])]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [fR_mk, fR_mk]

/-- Four finite sums of products of four factors, regrouped. -/
theorem four_cross_regroup {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (P : A → B → ℂ) (Q : A → C → ℂ) (S : B → D → ℂ) (T : C → D → ℂ) :
    ∑ a : A, ∑ b : B, P a b * ∑ c : C, Q a c * ∑ d : D, S b d * T c d =
      ∑ c : C, ∑ b : B, (∑ a : A, Q a c * P a b) * ∑ d : D, T c d * S b d := by
  have e1 : ∀ (a : A) (b : B), P a b * ∑ c : C, Q a c * ∑ d : D, S b d * T c d =
      ∑ c : C, ∑ d : D, P a b * Q a c * S b d * T c d := by
    intro a b
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  have e2 : ∀ (c : C) (b : B), (∑ a : A, Q a c * P a b) * ∑ d : D, T c d * S b d =
      ∑ a : A, ∑ d : D, P a b * Q a c * S b d * T c d := by
    intro c b
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  simp only [e1, e2]
  calc ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, P a b * Q a c * S b d * T c d
      = ∑ b : B, ∑ a : A, ∑ c : C, ∑ d : D, P a b * Q a c * S b d * T c d := Finset.sum_comm
    _ = ∑ b : B, ∑ c : C, ∑ a : A, ∑ d : D, P a b * Q a c * S b d * T c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The pair points on the four wires of two pairs. -/
theorem pairCable_two (f : Fin 2 → F.X false × F.X true) :
    pairCable F 2 f = ![⟨false, (f 0).1⟩, ⟨true, (f 0).2⟩, ⟨false, (f 1).1⟩, ⟨true, (f 1).2⟩] := by
  funext k
  fin_cases k <;> rfl

/-- **On the points of two pairs the exchange of the pairs is the passage of the second pair through the first**:
the passage `slotPairPass (pairCarrier F)` of the pair `g 0` through the pair carrier, `g 1` passing back as `f 0`. -/
theorem blockSwapFour_apply_points (f g : Fin 2 → F.X false × F.X true) :
    F.fρ 2 blockSwapFour (pairCable F 2 f) (pairCable F 2 g) =
      Codes.slotPairPass (Codes.FrameChain.pairCarrier F) (f 0, f 1) (g 0, g 1) := by
  rw [fρ_blockSwapFour, placedExchange_four_word_apply, pairCable_two, pairCable_two]
  simp only [Matrix.cons_val]
  rw [placedExchange_four_word_points, four_cross_regroup]
  simp only [Codes.slotPairPass, successiveCablePassage, passageBlock, Matrix.mul_apply, Fintype.sum_prod_type,
    Codes.FrameChain.pairCarrier, CodeFamily.Carrier.tensor_pass, successiveCarrierPassage, Matrix.conjTranspose_apply,
    Codes.codeCarrier, star_sum, star_mul', star_star]

/-! ### The compression by the coordinates of the frame with two pairs -/

variable (O : OuterOpening F)

/-- **The exchange of the two pairs compressed by the coordinates of the frame with two pairs** is the identity of
the old coordinates beside the exchange of four wires on the points of the pairs. -/
theorem fusedAdjoinedIota_pairBlockSwap :
    (fusedAdjoinedIota F O 2)ᴴ * F.fρ (O.n + 2 * 2) (pairBlockSwap O.n) * fusedAdjoinedIota F O 2 =
      (1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ((adjPairsMat F 2)ᴴ * F.fρ 2 blockSwapFour * adjPairsMat F 2) := by
  rw [fusedAdjoinedIota_eq_split, fρ_pairBlockSwap, localizeMatrix_spectator_eq, conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, fusedOldIota_iso]
  rfl

/-- **The compressed exchange of the two pairs entrywise**: the identity of the old coordinates beside the passage
of the pair `g 0` through the pair `f 0`. -/
theorem fusedAdjoinedIota_pairBlockSwap_apply (a a' : Fin O.k) (f g : Fin 2 → F.X false × F.X true) :
    ((fusedAdjoinedIota F O 2)ᴴ * F.fρ (O.n + 2 * 2) (pairBlockSwap O.n) * fusedAdjoinedIota F O 2) (a, f) (a', g) =
      (if a = a' then 1 else 0) * Codes.slotPairPass (Codes.FrameChain.pairCarrier F) (f 0, f 1) (g 0, g 1) := by
  rw [fusedAdjoinedIota_pairBlockSwap, kroneckerMap_apply, Matrix.one_apply, ← blockSwapFour_apply_points]
  congr 1
  simp only [Matrix.mul_apply, conjTranspose_apply, adjPairsMat, Matrix.of_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end SymPlGH.Evaluation.Odd
