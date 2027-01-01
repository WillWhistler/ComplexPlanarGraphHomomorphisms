module

public import SymPlGH.Paper.Witnesses.OrdinaryPinField
public import SymPlGH.Paper.Witnesses.PinnedInputs
public import SymPlGH.Paper.Witnesses.OrdinaryPinLoops

/-!
# The augmented code of a pinned input

Pinned one-face evaluation of ordinary sheets with a nonzero odd moment, for the one-face theorem of
Section 48. For a pinned plane input whose
pins are consistent (`PinnedFaceInput.Consistent`), the pinned value is the weighted value of its
graph with the pin weights of `PinnedFaceInput.pinOf` (`pinnedValue_eq_weightedValue`); otherwise
it is zero (`pinnedValue_eq_zero`). The augmented code (`pinCode`) has one private leaf at every
pinned vertex of odd degree, attached in the order of the vertices (`oddPins`), and loops given by
the Chinese remainder theorem (`pinLoops`): `0` modulo `T` and `β_i` modulo `B` at a vertex
pinned in the class `i`, the old degree modulo `T` and `0` modulo `B` at a free vertex, `r`
modulo `T` and `β_{a₀}` modulo `B` at a leaf. These loops satisfy the hypotheses of
`weightedValue_pendant_twin` (`pinLoops_pin`, `pinLoops_free`, `pinLoops_leaf`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

variable {q : ℕ}

/-! ### Pins as weights -/

/-- The pins are consistent: two pins at one vertex prescribe the same colour. -/
def PinnedFaceInput.Consistent (input : PinnedFaceInput q) : Prop :=
  ∀ p ∈ input.pins, ∀ p' ∈ input.pins, p.1 = p'.1 → p.2 = p'.2

instance (input : PinnedFaceInput q) : Decidable input.Consistent := by
  unfold PinnedFaceInput.Consistent; infer_instance

/-- The colour prescribed at a vertex, if any: the first pin at it. -/
def PinnedFaceInput.pinOf (input : PinnedFaceInput q) (v : Fin input.graph.vertices) :
    Option (Fin q) :=
  (input.pins.find? fun p => p.1 = v).map Prod.snd

theorem PinnedFaceInput.pinOf_eq_none (input : PinnedFaceInput q) (v : Fin input.graph.vertices) :
    input.pinOf v = none ↔ ∀ p ∈ input.pins, p.1 ≠ v := by
  unfold PinnedFaceInput.pinOf
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  simp

theorem PinnedFaceInput.mem_of_pinOf (input : PinnedFaceInput q) {v : Fin input.graph.vertices}
    {y : Fin q} (h : input.pinOf v = some y) : (v, y) ∈ input.pins := by
  unfold PinnedFaceInput.pinOf at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some hp
  have hv := List.find?_some hp
  simp only [decide_eq_true_eq] at hv
  rw [← hv]
  exact hmem

open scoped Classical in
/-- With consistent pins the pin indicator is the product of the pin weights. -/
theorem pinIndicator_eq_pinWeight {K : Type} [CommRing K] (input : PinnedFaceInput q)
    (h : input.Consistent) (σ : Fin input.graph.vertices → Fin q) :
    (if ∀ p ∈ input.pins, σ p.1 = p.2 then (1 : K) else 0) =
      ∏ v, pinWeight input.pinOf v (σ v) := by
  have hv : ∀ v, pinWeight (K := K) input.pinOf v (σ v) =
      if ∀ p ∈ input.pins, p.1 = v → σ v = p.2 then 1 else 0 := by
    intro v
    cases hp : input.pinOf v with
    | none =>
      simp only [pinWeight, hp, Option.elim_none]
      rw [ite_eq_left]
      intro p hpm hpv
      exact absurd hpv ((input.pinOf_eq_none v).mp hp p hpm)
    | some y =>
      simp only [pinWeight, hp, Option.elim_some]
      have hy := input.mem_of_pinOf hp
      by_cases hσ : σ v = y
      · rw [ite_eq_left hσ, ite_eq_left]
        intro p hpm hpv
        rw [hσ]
        exact h _ hy _ hpm hpv.symm
      · rw [ite_eq_right hσ, ite_eq_right]
        intro hall
        exact hσ (hall _ hy rfl)
  simp_rw [hv]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro hall v _ p hp hpv
    rw [← hpv]
    exact hall p hp
  · intro hall p hp
    exact hall p.1 (Finset.mem_univ _) p hp rfl

/-- **The pinned value with consistent pins** is the weighted value with the pin weights. -/
theorem pinnedValue_eq_weightedValue (P : Presentation q) (input : PinnedFaceInput q)
    (h : input.Consistent) :
    pinnedValue P input =
      weightedValue (input.graph.toGraph input.valid) (Matrix.of P.interaction.table)
        (pinWeight input.pinOf) := by
  classical
  unfold pinnedValue weightedValue
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← pinIndicator_eq_pinWeight input h σ]
  split_ifs <;> simp [codeGraph]

/-- **Inconsistent pins give the value zero.** -/
theorem pinnedValue_eq_zero (P : Presentation q) (input : PinnedFaceInput q)
    (h : ¬ input.Consistent) : pinnedValue P input = 0 := by
  classical
  unfold pinnedValue
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [ite_eq_right]
  intro hall
  apply h
  intro p hp p' hp' he
  rw [← hall p hp, ← hall p' hp', he]

/-! ### Leaves at the odd pins -/

variable (input : PinnedFaceInput q)

/-- The degree of a vertex of the input. -/
noncomputable abbrev PinnedFaceInput.deg (v : Fin input.graph.vertices) : ℕ :=
  (input.graph.toGraph input.valid).degree v

/-- The pinned vertices of odd degree, in the order of the vertices. -/
noncomputable def oddPins : List (Fin input.graph.vertices) :=
  (List.finRange input.graph.vertices).filter fun v =>
    (input.pinOf v).isSome && decide (Odd (input.deg v))

theorem oddPins_nodup : (oddPins input).Nodup :=
  (List.nodup_finRange _).filter _

theorem mem_oddPins (v : Fin input.graph.vertices) :
    v ∈ oddPins input ↔ (input.pinOf v).isSome ∧ Odd (input.deg v) := by
  simp [oddPins]

/-- The vertex of the leaf `j`. -/
noncomputable def oddAtt (j : Fin (oddPins input).length) : Fin input.graph.vertices :=
  (oddPins input).get j

/-- The number of leaves at a vertex is one at an odd pin and zero elsewhere. -/
theorem attCount_oddAtt (v : Fin input.graph.vertices) :
    attCount (oddAtt input) v = if v ∈ oddPins input then 1 else 0 := by
  have key : ∀ (l : List (Fin input.graph.vertices)), l.Nodup →
      (Finset.univ.filter fun j : Fin l.length => l.get j = v).card =
        if v ∈ l then 1 else 0 := by
    intro l hl
    rw [Finset.card_filter]
    simp only [List.get_eq_getElem]
    rw [Fin.sum_univ_fun_getElem l (fun x => if x = v then 1 else 0)]
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.sum_cons, ih hl.2]
      by_cases hx : x = v
      · subst hx; simp [hl.1]
      · simp [hx, Ne.symm hx]
  exact key _ (oddPins_nodup input)

/-- At a pinned vertex the number of leaves is the parity of the degree. -/
theorem attCount_oddAtt_pin (v : Fin input.graph.vertices) (y : Fin q)
    (hy : input.pinOf v = some y) : attCount (oddAtt input) v = input.deg v % 2 := by
  rw [attCount_oddAtt]
  by_cases hodd : Odd (input.deg v)
  · rw [ite_eq_left ((mem_oddPins input v).mpr ⟨by simp [hy], hodd⟩), Nat.odd_iff.mp hodd]
  · rw [ite_eq_right (fun h => hodd ((mem_oddPins input v).mp h).2)]
    rw [Nat.not_odd_iff_even, Nat.even_iff] at hodd
    exact hodd.symm

/-! ### The loops -/

section Loops

variable {K : Type} [Field K] {o : ℕ} {A : Matrix (Fin q) (Fin q) K} (S : PinSheet K q o A)

/-- The modulus `B` of the patterns. -/
noncomputable abbrev PinSheet.B : ℕ := pinModulus S.T o

/-- The modulus `M = T B` of the loops. -/
noncomputable abbrev PinSheet.M : ℕ := S.T * S.B

theorem PinSheet.coprime : S.T.Coprime S.B := (pinModulus_coprime S.hT0 o).symm

/-- The residue modulo `M` with residues `u` modulo `T` and `w` modulo `B`. -/
noncomputable def PinSheet.crt (u w : ℕ) : ℕ := (Nat.chineseRemainder S.coprime u w).val

theorem PinSheet.crt_modT (u w : ℕ) : S.crt u w ≡ u [MOD S.T] :=
  (Nat.chineseRemainder S.coprime u w).prop.1

theorem PinSheet.crt_modB (u w : ℕ) : S.crt u w ≡ w [MOD S.B] :=
  (Nat.chineseRemainder S.coprime u w).prop.2

/-- The loops at the old vertex `v`: towards `0` modulo `T` and `β_{a y}` modulo `B` at a pin `y`,
towards the old degree modulo `T` and `0` modulo `B` at a free vertex. -/
noncomputable def PinSheet.vertexLoops (y : Option (Fin q)) (d : ℕ) : ℕ :=
  y.elim (loopsTo S.M (S.crt (d % S.T) 0) d) fun y =>
    loopsTo S.M (S.crt 0 (patternBeta (pinPrime S.T) (S.a y))) (d + d % 2)

/-- The loops at a leaf: towards `r` modulo `T` and `β_{a₀}` modulo `B`. -/
noncomputable def PinSheet.leafLoops : ℕ :=
  loopsTo S.M (S.crt (S.r % S.T) (patternBeta (pinPrime S.T) S.a₀)) 1

/-- The loop counts of the augmented code of an input. -/
noncomputable def pinLoops (w : ℕ) : ℕ :=
  if h : w < input.graph.vertices then S.vertexLoops (input.pinOf ⟨w, h⟩) (input.deg ⟨w, h⟩)
  else S.leafLoops

theorem PinSheet.M_pos : 0 < S.M := Nat.mul_pos S.hT0 (pinModulus_pos _ _)

theorem PinSheet.two_dvd_M : 2 ∣ S.M := (even_iff_two_dvd.mp S.hTeven).mul_right _

theorem PinSheet.crt_mod_two (u w : ℕ) : S.crt u w % 2 = u % 2 := by
  have := Nat.ModEq.of_dvd (even_iff_two_dvd.mp S.hTeven) (S.crt_modT u w)
  exact this

theorem PinSheet.modEq_of_loops {τ d : ℕ} (hpar : τ % 2 = d % 2) :
    d + 2 * loopsTo S.M τ d ≡ τ [MOD S.M] :=
  loopsTo_spec S.M_pos S.two_dvd_M hpar

theorem PinSheet.pattern_of_beta {n : ℕ} (i : Fin o)
    (h : n ≡ patternBeta (pinPrime S.T) i [MOD S.B]) (x : Fin q) :
    patternField (K := K) S.a (pinPrime S.T) n x = if S.a x = i then 1 else 0 :=
  patternField_of_modEq_beta S.a _ (fun c => pinPrime_prime _ c) (pinPrime_injective _ _) i h x

/-- **The loops at a pin** give a degree divisible by `T` with the pattern of its class. -/
theorem pinLoops_pin (v : Fin input.graph.vertices) (y : Fin q) (hy : input.pinOf v = some y) :
    S.T ∣ input.deg v + attCount (oddAtt input) v + 2 * pinLoops input S v ∧
      ∀ x, patternField (K := K) S.a (pinPrime S.T)
        (input.deg v + attCount (oddAtt input) v + 2 * pinLoops input S v) x =
          if S.a x = S.a y then 1 else 0 := by
  have hac := attCount_oddAtt_pin input v y hy
  have hl : pinLoops input S v = S.vertexLoops (some y) (input.deg v) := by
    simp [pinLoops, v.2, hy]
  rw [hac, hl]
  simp only [PinSheet.vertexLoops, Option.elim_some]
  have hpar : S.crt 0 (patternBeta (pinPrime S.T) (S.a y)) % 2 =
      (input.deg v + input.deg v % 2) % 2 := by
    rw [S.crt_mod_two]; omega
  have h := S.modEq_of_loops hpar
  refine ⟨?_, fun x => S.pattern_of_beta (S.a y) ?_ x⟩
  · have h1 := (Nat.ModEq.of_mul_right S.B h).trans (S.crt_modT _ _)
    exact Nat.modEq_zero_iff_dvd.mp h1
  · exact (Nat.ModEq.of_mul_left S.T h).trans (S.crt_modB _ _)

/-- **The loops at a free vertex** keep the degree modulo `T` and give the pattern of the field
one. -/
theorem pinLoops_free (v : Fin input.graph.vertices) (hy : input.pinOf v = none) :
    attCount (oddAtt input) v = 0 ∧ S.T ∣ 2 * pinLoops input S v ∧
      ∀ x, patternField (K := K) S.a (pinPrime S.T) (input.deg v + 2 * pinLoops input S v) x =
        1 := by
  have hl : pinLoops input S v = S.vertexLoops none (input.deg v) := by
    simp [pinLoops, v.2, hy]
  have hpar : S.crt (input.deg v % S.T) 0 % 2 = input.deg v % 2 := by
    rw [S.crt_mod_two]
    exact Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp S.hTeven)
  have h := S.modEq_of_loops hpar
  simp only [PinSheet.vertexLoops, Option.elim_none] at hl
  rw [hl]
  refine ⟨?_, ?_, fun x => patternField_of_dvd S.a _ ?_ x⟩
  · rw [attCount_oddAtt, ite_eq_right]
    intro h
    have h1 := ((mem_oddPins input v).mp h).1
    rw [hy] at h1
    exact absurd h1 (by simp)
  · have h1 := (Nat.ModEq.of_mul_right S.B h).trans (S.crt_modT _ _)
    have h2 : input.deg v + 2 * loopsTo S.M (S.crt (input.deg v % S.T) 0) (input.deg v) ≡
        input.deg v + 0 [MOD S.T] := h1.trans (Nat.mod_modEq _ _)
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ h2)
  · exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.of_mul_left S.T h).trans (S.crt_modB _ _))

/-- **The loops at a leaf** give a degree `≡ r (mod T)` with the pattern of the class `a₀`. -/
theorem pinLoops_leaf (j : Fin (oddPins input).length) :
    (1 + 2 * pinLoops input S (input.graph.vertices + j)) % S.T = S.r % S.T ∧
      ∀ z, patternField (K := K) S.a (pinPrime S.T)
        (1 + 2 * pinLoops input S (input.graph.vertices + j)) z =
          if S.a z = S.a₀ then 1 else 0 := by
  have hl : pinLoops input S (input.graph.vertices + j) = S.leafLoops := by
    simp [pinLoops]
  rw [hl]
  have hpar : S.crt (S.r % S.T) (patternBeta (pinPrime S.T) S.a₀) % 2 = 1 % 2 := by
    rw [S.crt_mod_two, Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp S.hTeven)]
    exact Nat.odd_iff.mp S.hr
  have h := S.modEq_of_loops hpar
  refine ⟨?_, fun z => S.pattern_of_beta S.a₀ ?_ z⟩
  · have h1 := (Nat.ModEq.of_mul_right S.B h).trans (S.crt_modT _ _)
    exact h1.trans (Nat.mod_modEq _ _)
  · exact (Nat.ModEq.of_mul_left S.T h).trans (S.crt_modB _ _)

end Loops

end SymPlGH.Paper.Witnesses
