module

public import SymPlGH.Problem.ZeroPinCoefficientExpansion
public import PlanarHom.FixedAlphabetOutputBounds

/-!
# Canonical coefficient bit lengths over a fixed alphabet

Every summand of a pinned coefficient has a common word length.
The bound uses common denominators for the whole sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open SymPlGH.Problem.CSP
open PlanarHom PlanarHom.Complexity PlanarHom.FixedAlphabetOutputBounds
open scoped Classical BigOperators

variable {K A : Type} [Field K] [Algebra ℚ K] [Fintype A] {d : ℕ}
    (basis : Module.Basis (Fin d) ℚ K) (alphabet : A → K)

private abbrev Factor (A : Type) := A ⊕ (Bool ⊕ Bool)

private def factorValue : Factor A → K :=
  Sum.elim alphabet (Sum.elim (fun b => if b then 1 else 0) (fun b => if b then -(2 : K)⁻¹ else (2 : K)⁻¹))

/-- Each word includes a coefficient selector and one unit for
each original variable, so its length also pays for the colour sum. -/
def zeroPinCoefficientWordLength (I : WeightedInstance K 2) : ℕ :=
  1 + Fintype.card I.Variable + Fintype.card I.Constraint + Fintype.card (ZeroPinPort I)

variable (I : WeightedInstance K 2)

private def weightWord (labels : ∀ c, (Fin (I.arity c) → Fin 2) → A) (n : ℕ)
    (term : ZeroPinCoefficientTerm I) : List (Factor A) :=
  [.inr (.inl (decide (∑ port, (term.2.2 port).toNat = n)))] ++
    List.replicate (Fintype.card I.Variable) (.inr (.inl true)) ++
    (Finset.univ : Finset I.Constraint).toList.map (fun c => .inl (labels c (term.2.1 c))) ++
    (Finset.univ : Finset (ZeroPinPort I)).toList.map (fun port =>
      .inr (.inr (decide (term.2.2 port = true ∧ term.1 (I.variableAt port.1 port.2) ≠ term.2.1 port.1 port.2))))

omit [Field K] [Algebra ℚ K] [Fintype A] in
private theorem weightWord_length (labels : ∀ c, (Fin (I.arity c) → Fin 2) → A) (n : ℕ)
    (term : ZeroPinCoefficientTerm I) : (weightWord I labels n term).length = zeroPinCoefficientWordLength I := by
  simp [weightWord, zeroPinCoefficientWordLength, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

omit [Algebra ℚ K] in
private theorem prod_univ_toList {J : Type} [Fintype J] (f : J → K) :
    ((Finset.univ : Finset J).toList.map f).prod = ∏ j, f j := by
  rw [← List.prod_toFinset f (Finset.nodup_toList (Finset.univ : Finset J)), Finset.toList_toFinset]

omit [Algebra ℚ K] [Fintype A] in
private theorem weightWord_value (labels : ∀ c, (Fin (I.arity c) → Fin 2) → A)
    (interprets : ∀ c pins, alphabet (labels c pins) = I.signature c pins) (n : ℕ)
    (term : ZeroPinCoefficientTerm I) :
    ((weightWord I labels n term).map (factorValue alphabet)).prod = zeroPinCoefficientWeight I n term := by
  simp only [weightWord, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, List.map_replicate, List.prod_replicate, List.map_map, Function.comp_def,
    factorValue, Sum.elim_inr, Sum.elim_inl, ite_true, one_pow, prod_univ_toList, interprets, zeroPinCoefficientWeight,
    zeroPinLegCoefficient, decide_eq_true_eq]

omit [Field K] [Algebra ℚ K] [Fintype A] in
private theorem termCount_le : Fintype.card (ZeroPinCoefficientTerm I) ≤ 4^(zeroPinCoefficientWordLength I + 1) := by
  rw [zeroPinCoefficientTerm_card]
  calc
    _ ≤ 2^(2*(zeroPinCoefficientWordLength I + 1)) := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      unfold zeroPinCoefficientWordLength
      omega
    _ = _ := by rw [pow_mul]; norm_num

/-- A fixed field and gate alphabet give one polynomial bound for
all canonical coefficient encodings on the original instance sizes. -/
theorem exists_zeroPinCoefficientBitBound :
    ∃ p : Polynomial ℕ,
      ∀ (I : WeightedInstance K 2) (labels : ∀ c, (Fin (I.arity c) → Fin 2) → A),
        (∀ c pins, alphabet (labels c pins) = I.signature c pins) → ∀ n,
        ((numberFieldEncoding basis).encode ((zeroPinnedPolynomial I).coeff n)).length ≤
          p.eval (zeroPinCoefficientWordLength I) := by
  obtain ⟨p,wordsBound⟩ := exists_output_polynomial basis (factorValue alphabet) 4
  refine ⟨p, fun I labels interprets n => ?_⟩
  rw [zeroPinnedPolynomial_coeff_sum I n]
  have read := wordsBound (weightWord I labels n) (zeroPinCoefficientWordLength I)
    (weightWord_length I labels n) (termCount_le I)
  simpa only [weightWord_value alphabet I labels interprets n] using read

end SymPlGH.SheetSelector
