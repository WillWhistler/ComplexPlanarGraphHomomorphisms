module

public import SymPlGH.Problem.Nonplanar.NonplanarMultiSum
public import SymPlGH.Problem.Binary.BinaryAffineXorShift

/-!
# Actual Boolean shifts from a scaled disequality

An ordered path of two disequalities supplies the corresponding
scaled equality. One connector per port then assigns a unique
hidden word for any specified shift of the external Boolean word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.GHStatement (binaryXor)
open scoped BigOperators

/-- A series pair of scaled Boolean disequalities gives scaled equality. -/
theorem caiFuNonplanarScaledEquality_of_disequality
    {K : Type} [Field K] (L : WeightedLanguage K 2) (scalar : K)
    (actual : NonplanarRealizable L 2
      (fun word : Fin 2 → Fin 2 => if word 0 = word 1 then 0 else scalar)) :
    NonplanarRealizable L 2 (fun word : Fin 2 → Fin 2 =>
      if word 0 = word 1 then scalar ^ 2 else 0) := by
  let neq (word : Fin 2 → Fin 2) := if word 0 = word 1 then (0 : K) else scalar
  let product (word : Fin 3 → Fin 2) := neq (word ∘ ![0,2]) * neq (word ∘ ![2,1])
  have realized : NonplanarRealizable L 3 product :=
    (actual.reindex ![0,2]).mul (actual.reindex ![2,1])
  have exactTable (word : Fin 2 → Fin 2) :
      (∑ middle : Fin 2, product (Fin.snoc word middle)) =
        if word 0 = word 1 then scalar ^ 2 else 0 := by
    have read (middle : Fin 2) : product (Fin.snoc word middle) =
        (if word 0 = middle then 0 else scalar) * (if middle = word 1 then 0 else scalar) := by
      let step : Fin 3 → Fin 2 := Fin.snoc word middle
      change (if step (0 : Fin 2).castSucc = step (Fin.last 2) then 0 else scalar) *
        (if step (Fin.last 2) = step (1 : Fin 2).castSucc then 0 else scalar) = _
      simp only [step, Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [read, Fin.sum_univ_two]
    generalize word 0 = first
    generalize word 1 = second
    fin_cases first <;> fin_cases second <;> simp [pow_two]
  exact (funext exactTable) ▸ realized.sumLast

private theorem realize_finite_product {K : Type} [Field K] {n : ℕ} {Index : Type}
    (L : WeightedLanguage K 2) (factor : Index → (Fin n → Fin 2) → K)
    (actual : ∀ index, NonplanarRealizable L n (factor index)) (indices : Finset Index) :
    NonplanarRealizable L n (fun word => ∏ index ∈ indices, factor index word) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simpa using NonplanarRealizable.one (L := L) n
  | insert i rest new prior =>
    simpa only [Finset.prod_insert new] using (actual i).mul prior

/-- A scaled disequality realizes every coordinatewise word shift of
an actual fixed right table, up to a fixed nonzero scalar. -/
theorem caiFuNonplanarXorShift_of_scaledDisequality
    {K : Type} [Field K] (L : WeightedLanguage K 2) {arity : ℕ}
    (table : (Fin arity → Fin 2) → K) (actual : NonplanarRealizable L arity table)
    (scalar : K) (nonzero : scalar ≠ 0)
    (disequality : NonplanarRealizable L 2
      (fun word : Fin 2 → Fin 2 => if word 0 = word 1 then 0 else scalar))
    (shift : Fin arity → Fin 2) :
    ∃ factor : K, factor ≠ 0 ∧ NonplanarRealizable L arity
      (fun word => factor * table (binaryXor word shift)) := by
  classical
  let weights (i : Fin arity) := if shift i = 0 then scalar ^ 2 else scalar
  let pair (i : Fin arity) : Fin 2 → Fin (arity + arity) := ![Fin.castAdd arity i, Fin.natAdd arity i]
  let eqWeight (word : Fin 2 → Fin 2) := if word 0 = word 1 then scalar ^ 2 else 0
  let neqWeight (word : Fin 2 → Fin 2) := if word 0 = word 1 then 0 else scalar
  let connector (i : Fin arity) (word : Fin (arity + arity) → Fin 2) :=
    if shift i = 0 then eqWeight (word ∘ pair i) else neqWeight (word ∘ pair i)
  have connectorActual (i : Fin arity) : NonplanarRealizable L (arity + arity) (connector i) := by
    by_cases unshifted : shift i = 0
    · simpa only [connector, ite_eq_left unshifted] using
        (caiFuNonplanarScaledEquality_of_disequality L scalar disequality).reindex (pair i)
    · simpa only [connector, ite_eq_right unshifted] using disequality.reindex (pair i)
  let target (word : Fin (arity + arity) → Fin 2) :=
    (∏ i : Fin arity, connector i word) * table (word ∘ Fin.natAdd arity)
  have targetActual : NonplanarRealizable L (arity + arity) target :=
    (realize_finite_product L connector connectorActual Finset.univ).mul (actual.reindex (Fin.natAdd arity))
  let factor := ∏ i : Fin arity, weights i
  have factorNonzero : factor ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    dsimp only [weights]
    split_ifs
    · exact pow_ne_zero 2 nonzero
    · exact nonzero
  refine ⟨factor, factorNonzero, ?_⟩
  have read (front tail : Fin arity → Fin 2) (i : Fin arity) :
      connector i (Fin.append front tail) =
        if tail i = front i + shift i then weights i else 0 := by
    change (if shift i = 0 then
      (if Fin.append front tail (Fin.castAdd arity i) = Fin.append front tail (Fin.natAdd arity i)
        then scalar ^ 2 else 0)
      else if Fin.append front tail (Fin.castAdd arity i) = Fin.append front tail (Fin.natAdd arity i)
        then 0 else scalar) = _
    simp only [Fin.append_left, Fin.append_right, weights]
    generalize front i = input
    generalize tail i = output
    generalize shift i = bit
    fin_cases input <;> fin_cases output <;> fin_cases bit <;> rfl
  have targetRead : nonplanarSumSuffix target = fun front => factor * table (binaryXor front shift) := by
    funext front
    let correct := binaryXor front shift
    change (∑ tail : Fin arity → Fin 2, target (Fin.append front tail)) = factor * table correct
    rw [Finset.sum_eq_single_of_mem correct (Finset.mem_univ _)]
    · change (∏ i, connector i (Fin.append front correct)) *
        table (Fin.append front correct ∘ Fin.natAdd arity) = factor * table correct
      have tailEq : Fin.append front correct ∘ Fin.natAdd arity = correct := by
        funext i
        exact Fin.append_right front correct i
      rw [tailEq]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [read]
      exact ite_eq_left (show correct i = front i + shift i from rfl)
    · intro other _ incorrect
      obtain ⟨i, hi⟩ : ∃ i, other i ≠ correct i := by
        by_contra none
        apply incorrect
        funext i
        by_contra bad
        exact none ⟨i, bad⟩
      have zero : connector i (Fin.append front other) = 0 := by
        rw [read]
        exact ite_eq_right (show other i ≠ front i + shift i from hi)
      change (∏ i, connector i (Fin.append front other)) * _ = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) zero, zero_mul]
  exact targetRead ▸ targetActual.sum_suffix L

end SymPlGH.Bridge
