module

public import SymPlGH.Problem.Ising.IsingUnrestrictedHardness
public import SymPlGH.Problem.Nonplanar.NonplanarCSPTableScale
public import SymPlGH.Reduction.StructuredFiniteQueryOneRound

/-!
# A hard Ising minor of a complement-covariant Boolean row

Identify ports according to one witness word. A second copy with all
ports identified at the first external variable cancels the complement
sign. Unequal nonzero fourth powers then give a hard unrestricted
zero-field Ising sum in the exact original field.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Reduction.Exact

private theorem isingBinary_encodedHard (P : Presentation 2)
    (ratio : P.K) (nonzero : ratio ≠ 0) (nonroot : ratio ^ 4 ≠ 1) :
    CheckedRawCSPStructuredTuringHard P (fixedTableLanguage (fun word : Fin 2 → Fin 2 =>
      if word 0 = word 1 then 1 else ratio)) := by
  let field : PlanarCounting.Statement.ExactFieldPresentation := {
    K := P.K
    field := P.field
    algebra := P.algebra
    dimension := P.dimension
    coordinates := P.coordinates
    intoQbar := P.intoQbar }
  let M (x y : Fin 2) : P.K := if x = y then 1 else ratio
  have hard : GraphMatrix.GraphMatrixStructuredSharpPComplete (P.graphDomain 2) M :=
    SymPlGH.GHStatement.zero_field_ising_unrestricted_sharp_p_complete field ratio nonzero nonroot
  intro problem
  obtain ⟨reduce⟩ := hard problem
  exact ⟨reduce.toOneRoundAdaptive (checkedRawCSP_coordinatePolynomialOutputSize P
    (GraphMatrix.matrixLanguage M))⟩

/-- A realized complement-covariant row with a nonzero vacuum and
another nonzero value of different fourth power realizes a scaled
hard Ising binary. The sign may be positive or negative. -/
theorem caiFuComplementCovariant_structuredHard_of_unequalFourthPowers
    (P : Presentation 2) (L : WeightedLanguage P.K 2) (sig : SymPlGH.Statement.Signature P.K 2)
    (actual : NonplanarRealizable L sig.arity sig.table)
    (sign : P.K) (signSq : sign ^ 2 = 1)
    (covariant : ∀ word, sig.table (fun i => word i + 1) = sign * sig.table word)
    (vacuum : sig.table (fun _ => 0) ≠ 0)
    (witness : Fin sig.arity → Fin 2) (nonzero : sig.table witness ≠ 0)
    (different : sig.table witness ^ 4 ≠ sig.table (fun _ => 0) ^ 4) :
    CheckedRawCSPStructuredTuringHard P L := by
  let a := sig.table (fun _ => 0)
  let b := sig.table witness
  let binary (word : Fin 2 → Fin 2) := sig.table (word ∘ witness) * sig.table (fun _ => word 0)
  have actualBinary : NonplanarRealizable L 2 binary :=
    (actual.reindex witness).mul (actual.reindex (fun _ => 0))
  have flippedVacuum : sig.table (fun _ => 1) = sign * a := covariant (fun _ => 0)
  have binaryRead (word : Fin 2 → Fin 2) :
      binary word = if word 0 = word 1 then a * a else a * b := by
    have word_eq : ∀ word : Fin 2 → Fin 2, word = ![word 0, word 1] := by decide
    rw [word_eq word]
    generalize word 0 = left
    generalize word 1 = right
    have const0 : ∀ i : Fin 2, (![0,0] : Fin 2 → Fin 2) i = 0 := by decide
    have const1 : ∀ i : Fin 2, (![1,1] : Fin 2 → Fin 2) i = 1 := by decide
    have forwards : ∀ i : Fin 2, (![0,1] : Fin 2 → Fin 2) i = i := by decide
    have backwards : ∀ i : Fin 2, (![1,0] : Fin 2 → Fin 2) i = i + 1 := by decide
    fin_cases left <;> fin_cases right
    · change sig.table ((![0,0] : Fin 2 → Fin 2) ∘ witness) * a = a * a
      rw [show (![0,0] : Fin 2 → Fin 2) ∘ witness = (fun _ => 0) from funext fun i => const0 (witness i)]
    · change sig.table ((![0,1] : Fin 2 → Fin 2) ∘ witness) * a = a * b
      rw [show (![0,1] : Fin 2 → Fin 2) ∘ witness = witness from funext fun i => forwards (witness i)]
      exact mul_comm b a
    · change sig.table ((![1,0] : Fin 2 → Fin 2) ∘ witness) * sig.table (fun _ => 1) = a * b
      rw [show (![1,0] : Fin 2 → Fin 2) ∘ witness = (fun i => witness i + 1) from
        funext fun i => backwards (witness i), covariant, flippedVacuum]
      calc
        _ = sign ^ 2 * (a * b) := by change (sign * b) * (sign * a) = _; ring
        _ = _ := by rw [signSq, one_mul]
    · change sig.table ((![1,1] : Fin 2 → Fin 2) ∘ witness) * sig.table (fun _ => 1) = a * a
      rw [show (![1,1] : Fin 2 → Fin 2) ∘ witness = (fun _ => 1) from
        funext fun i => const1 (witness i), flippedVacuum]
      calc
        _ = sign ^ 2 * (a * a) := by ring
        _ = _ := by rw [signSq, one_mul]
  let ratio := b / a
  have ratioNonzero : ratio ≠ 0 := div_ne_zero nonzero vacuum
  have ratioNonroot : ratio ^ 4 ≠ 1 := by
    intro root
    apply different
    exact (div_eq_one_iff_eq (pow_ne_zero 4 vacuum)).mp ((div_pow b a 4).symm ▸ root)
  have normTable : (fun word => (a * a)⁻¹ * binary word) = (fun word : Fin 2 → Fin 2 =>
      if word 0 = word 1 then 1 else ratio) := by
    funext word
    rw [binaryRead]
    split_ifs
    · exact inv_mul_cancel₀ (mul_ne_zero vacuum vacuum)
    · have nonzeroA : a ≠ 0 := vacuum
      change (a * a)⁻¹ * (a * b) = b / a
      field_simp [nonzeroA]
  have hardBinary : CheckedRawCSPStructuredTuringHard P (fixedTableLanguage binary) := by
    apply checkedRawCSPStructuredTuringHard_of_scaled P _ (a * a)⁻¹
    change CheckedRawCSPStructuredTuringHard P (fixedTableLanguage (fun word => (a * a)⁻¹ * binary word))
    rw [normTable]
    exact isingBinary_encodedHard P ratio ratioNonzero ratioNonroot
  exact checkedRawCSPStructuredTuringHard_of_realizableFixedTable P L binary actualBinary hardBinary

end SymPlGH.Bridge
