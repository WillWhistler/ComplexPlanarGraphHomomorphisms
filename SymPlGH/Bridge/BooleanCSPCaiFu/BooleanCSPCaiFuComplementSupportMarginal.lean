module

public import SymPlGH.Problem.Binary.BinaryAffineLinearSupport
public import SymPlGH.Problem.Nonplanar.NonplanarMultiSum
public import SymPlGH.Problem.Nonplanar.NonplanarSupport
public import SymPlGH.Problem.Nonplanar.NonplanarCSPTableScale
public import SymPlGH.Problem.GraphMatrix.GraphMatrixNonnegativeRationalTwoStateHardRegion
public import SymPlGH.Reduction.StructuredFiniteQueryOneRound

/-!
# Positive binary marginals of a four-port support obstruction

Two words whose XOR leaves a support with nonzero vacuum induce at
most four classes of ports. For complement-invariant Boolean support
on those classes, one of the six two-port marginals has two distinct
positive weights. The finite calculation uses the four unspecified
complement pairs of the compressed support.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (IsBinaryAffineSupport binaryXor)
open scoped BigOperators

private def zeroLeadingWord (index : Fin 8) : Fin 4 → Fin 2 :=
  ![0, ⟨index.val / 4, by omega⟩, ⟨(index.val / 2) % 2, Nat.mod_lt _ (by decide)⟩,
    ⟨index.val % 2, Nat.mod_lt _ (by decide)⟩]

private def complementOrbit (word : Fin 4 → Fin 2) : Fin 8 :=
  ⟨4 * (word 1 + word 0).val + 2 * (word 2 + word 0).val + (word 3 + word 0).val, by omega⟩

private theorem zeroLeadingWord_complementOrbit : ∀ word : Fin 4 → Fin 2,
    zeroLeadingWord (complementOrbit word) = fun i => word i + word 0 := by
  decide

private def fourPortSupportChoices (first second third fourth : Bool) : Fin 8 → Bool :=
  ![true, first, second, true, third, true, false, fourth]

private def fourPortSupportModel (first second third fourth : Bool) (word : Fin 4 → Fin 2) : Bool :=
  fourPortSupportChoices first second third fourth (complementOrbit word)

private def marginalScopes : Fin 6 → Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![0,2,1,3], ![0,2,3,1], ![2,0,1,3], ![2,0,3,1], ![2,3,0,1]]

/-- Count the allowed completions of the two retained Boolean ports. -/
def caiFuComplementSupportBinaryCount
    (support : (Fin 4 → Fin 2) → Bool) (scope : Fin 4 → Fin 4) (word : Fin 2 → Fin 2) : ℕ :=
  ∑ first : Fin 2, ∑ second : Fin 2,
    if support (Fin.append word ![first,second] ∘ scope) then 1 else 0

private theorem fourPortModel_has_positiveBinary (first second third fourth : Bool) :
    ∃ index : Fin 6,
      let count := caiFuComplementSupportBinaryCount (fourPortSupportModel first second third fourth)
        (marginalScopes index)
      let diagonal := count ![0,0]
      let offDiagonal := count ![0,1]
      0 < diagonal ∧ 0 < offDiagonal ∧ diagonal ≠ offDiagonal ∧
        ∀ word : Fin 2 → Fin 2, count word = if word 0 = word 1 then diagonal else offDiagonal := by
  cases first <;> cases second <;> cases third <;> cases fourth <;> decide

open scoped Classical

/-- Compress the support of two incompatible words to the four
patterns of their port bits. A binary projection of this support
has equal diagonal entries and a different positive off-diagonal. -/
theorem caiFuComplementSupport_exists_positiveBinary
    {K : Type} [Field K] (sig : SymPlGH.Statement.Signature K 2)
    (vacuum : sig.table (fun _ => 0) ≠ 0)
    (complement : ∀ word, sig.table (fun i => word i + 1) ≠ 0 ↔ sig.table word ≠ 0)
    (outside : ¬ IsBinaryAffineSupport sig) :
    ∃ (classOfPort : Fin sig.arity → Fin 4) (scope : Fin 4 → Fin 4) (diagonal offDiagonal : ℕ),
      0 < diagonal ∧ 0 < offDiagonal ∧ diagonal ≠ offDiagonal ∧
      ∀ word : Fin 2 → Fin 2,
        caiFuComplementSupportBinaryCount (fun bits => decide (sig.table (bits ∘ classOfPort) ≠ 0))
          scope word = if word 0 = word 1 then diagonal else offDiagonal := by
  classical
  have witness : ∃ x y : Fin sig.arity → Fin 2,
      sig.table x ≠ 0 ∧ sig.table y ≠ 0 ∧ sig.table (binaryXor x y) = 0 := by
    by_contra missing
    apply outside
    apply IsBinaryAffineSupport.of_vacuum_xor sig vacuum
    intro x y hx hy bad
    exact missing ⟨x, y, hx, hy, bad⟩
  obtain ⟨x, y, hx, hy, hxor⟩ := witness
  let classes : Fin sig.arity → Fin 4 := fun i => ⟨2 * (x i).val + (y i).val, by omega⟩
  let support (word : Fin 4 → Fin 2) : Bool := decide (sig.table (word ∘ classes) ≠ 0)
  have flip (word : Fin 4 → Fin 2) : support (fun i => word i + 1) = support word := by
    apply Bool.eq_iff_iff.mpr
    simpa only [support, decide_eq_true_eq, Function.comp_def] using complement (word ∘ classes)
  have zeroWord : zeroLeadingWord 0 ∘ classes = fun _ => 0 := by
    funext i
    have check : ∀ u : Fin 4, zeroLeadingWord 0 u = 0 := by decide
    exact check (classes i)
  have xWord : zeroLeadingWord 3 ∘ classes = x := by
    funext i
    have check : ∀ (a b : Fin 2) (j : Fin 4), j.val = 2 * a.val + b.val → zeroLeadingWord 3 j = a := by
      decide
    exact check (x i) (y i) (classes i) rfl
  have yWord : zeroLeadingWord 5 ∘ classes = y := by
    funext i
    have check : ∀ (a b : Fin 2) (j : Fin 4), j.val = 2 * a.val + b.val → zeroLeadingWord 5 j = b := by
      decide
    exact check (x i) (y i) (classes i) rfl
  have xorWord : zeroLeadingWord 6 ∘ classes = binaryXor x y := by
    funext i
    have check : ∀ (a b : Fin 2) (j : Fin 4), j.val = 2 * a.val + b.val → zeroLeadingWord 6 j = a + b := by
      decide
    exact check (x i) (y i) (classes i) rfl
  let first := support (zeroLeadingWord 1)
  let second := support (zeroLeadingWord 2)
  let third := support (zeroLeadingWord 4)
  let fourth := support (zeroLeadingWord 7)
  have read (index : Fin 8) : support (zeroLeadingWord index) = fourPortSupportChoices first second third fourth index := by
    have zero := show support (zeroLeadingWord 0) = true by simp [support, zeroWord, vacuum]
    have goodX := show support (zeroLeadingWord 3) = true by simp [support, xWord, hx]
    have goodY := show support (zeroLeadingWord 5) = true by simp [support, yWord, hy]
    have badXor := show support (zeroLeadingWord 6) = false by simp [support, xorWord, hxor]
    fin_cases index
    · exact zero
    · rfl
    · rfl
    · exact goodX
    · rfl
    · exact goodY
    · exact badXor
    · rfl
  have model : support = fourPortSupportModel first second third fourth := by
    funext word
    calc
      _ = support (zeroLeadingWord (complementOrbit word)) := by
        rw [zeroLeadingWord_complementOrbit]
        have hbit : word 0 = 0 ∨ word 0 = 1 := by omega
        rcases hbit with hbit | hbit
        · simp [hbit]
        · rw [hbit, flip]
      _ = _ := read _
  obtain ⟨index, ha, hb, different, exactCount⟩ := fourPortModel_has_positiveBinary first second third fourth
  let count := caiFuComplementSupportBinaryCount (fourPortSupportModel first second third fourth) (marginalScopes index)
  refine ⟨classes, marginalScopes index, count ![0,0], count ![0,1], ha, hb, different, ?_⟩
  intro word
  change caiFuComplementSupportBinaryCount support (marginalScopes index) word = _
  rw [model]
  exact exactCount word

/-- A two-state binary with distinct positive integral diagonal and
off-diagonal values is a checked nonplanar hard source. -/
theorem caiFuDistinctPositiveBinary_encodedHard (P : Presentation 2) (diagonal offDiagonal : ℕ)
    (ha : 0 < diagonal) (hb : 0 < offDiagonal) (different : diagonal ≠ offDiagonal) :
    CheckedRawCSPStructuredTuringHard P (fixedTableLanguage (fun word : Fin 2 → Fin 2 =>
      if word 0 = word 1 then (diagonal : P.K) else (offDiagonal : P.K))) := by
  let M (x y : Fin 2) : P.K := if x = y then (diagonal : P.K) else (offDiagonal : P.K)
  have diagPos : (0 : ℚ) < diagonal := by exact_mod_cast ha
  have offPos : (0 : ℚ) < offDiagonal := by exact_mod_cast hb
  have offDiagDistinct : (diagonal : ℚ) ≠ (offDiagonal : ℚ) := by exact_mod_cast different
  have minor : (diagonal : ℚ) * diagonal ≠ (offDiagonal : ℚ) * offDiagonal := by
    intro equal
    have factor : ((diagonal : ℚ) - offDiagonal) * ((diagonal : ℚ) + offDiagonal) = 0 := by
      linear_combination equal
    rcases mul_eq_zero.mp factor with hd | ho
    · exact offDiagDistinct (sub_eq_zero.mp hd)
    · linarith
  have table : (fun x y : Fin 2 =>
      (GraphMatrix.positiveRationalTwoStateMatrix diagonal offDiagonal diagonal x y : P.K)) = M := by
    funext x y
    fin_cases x <;> fin_cases y <;> simp [M, GraphMatrix.positiveRationalTwoStateMatrix]
  have hard := GraphMatrix.nonnegativeRationalTwoStateStructuredSharpPComplete_exactField
      P diagonal offDiagonal diagonal diagPos.le offPos diagPos.le (Or.inl diagPos) minor
  rw [table] at hard
  intro problem
  obtain ⟨reduce⟩ := hard problem
  exact ⟨reduce.toOneRoundAdaptive (checkedRawCSP_coordinatePolynomialOutputSize P
    (GraphMatrix.matrixLanguage M))⟩

/-- A realized row with nonaffine complement-invariant support, a
nonzero vacuum and a common nonzero-entry power suffices for checked
nonplanar hardness. Reindexing, raising to the fixed power and
summing two ports realizes a positive binary up to its paid scalar. -/
theorem caiFuComplementSupport_structuredHard_of_uniformPower
    (P : Presentation 2) (L : WeightedLanguage P.K 2) (sig : SymPlGH.Statement.Signature P.K 2)
    (actual : NonplanarRealizable L sig.arity sig.table)
    (vacuum : sig.table (fun _ => 0) ≠ 0)
    (complement : ∀ word, sig.table (fun i => word i + 1) ≠ 0 ↔ sig.table word ≠ 0)
    (outside : ¬ IsBinaryAffineSupport sig)
    (exponent : ℕ) (positive : 0 < exponent)
    (uniform : ∀ word, sig.table word ≠ 0 → sig.table word ^ exponent = sig.table (fun _ => 0) ^ exponent) :
    CheckedRawCSPStructuredTuringHard P L := by
  obtain ⟨classes, scope, diagonal, offDiagonal, ha, hb, different, read⟩ :=
    caiFuComplementSupport_exists_positiveBinary sig vacuum complement outside
  let scalar := sig.table (fun _ => 0) ^ exponent
  let power (word : Fin 4 → Fin 2) : P.K := sig.table ((word ∘ scope) ∘ classes) ^ exponent
  let support (word : Fin 4 → Fin 2) : Bool := decide (sig.table (word ∘ classes) ≠ 0)
  let binary := nonplanarSumSuffix (a := 2) (b := 2) power
  have realizedPower : NonplanarRealizable L 4 power :=
    ((actual.reindex classes).reindex scope).pointwisePow L exponent
  have realizedBinary : NonplanarRealizable L 2 binary := realizedPower.sum_suffix L
  have powerRead (word : Fin 4 → Fin 2) :
      power word = scalar * (if support (word ∘ scope) then 1 else 0) := by
    by_cases nonzero : sig.table ((word ∘ scope) ∘ classes) ≠ 0
    · simp [support, power, nonzero, uniform _ nonzero, scalar]
    · have zero := not_ne_iff.mp nonzero
      simp [support, power, zero, Nat.ne_of_gt positive]
  have marginal (word : Fin 2 → Fin 2) :
      binary word = scalar * (if word 0 = word 1 then (diagonal : P.K) else (offDiagonal : P.K)) := by
    calc
      _ = ∑ first : Fin 2, ∑ second : Fin 2, power (Fin.append word ![first,second]) := by
        let e := finTwoArrowEquiv (Fin 2)
        change (∑ tail : Fin 2 → Fin 2, power (Fin.append word tail)) = _
        calc
          _ = ∑ pair : Fin 2 × Fin 2, power (Fin.append word (e.symm pair)) := by
            apply Fintype.sum_equiv e
            intro tail
            simp
          _ = _ := by simp [e, Fintype.sum_prod_type]
      _ = scalar * (caiFuComplementSupportBinaryCount support scope word : P.K) := by
        simp only [caiFuComplementSupportBinaryCount, Nat.cast_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro second _
        rw [powerRead]
        split_ifs <;> simp
      _ = _ := by
        rw [read word]
        split_ifs <;> rfl
  have nonzero : scalar ≠ 0 := pow_ne_zero exponent vacuum
  have normalized : (fun word => scalar⁻¹ * binary word) = (fun word : Fin 2 → Fin 2 =>
      if word 0 = word 1 then (diagonal : P.K) else (offDiagonal : P.K)) := by
    funext word
    rw [marginal, ← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]
  have hardBinary : CheckedRawCSPStructuredTuringHard P (fixedTableLanguage binary) := by
    apply checkedRawCSPStructuredTuringHard_of_scaled P _ scalar⁻¹
    change CheckedRawCSPStructuredTuringHard P (fixedTableLanguage (fun word => scalar⁻¹ * binary word))
    rw [normalized]
    exact caiFuDistinctPositiveBinary_encodedHard P diagonal offDiagonal ha hb different
  exact checkedRawCSPStructuredTuringHard_of_realizableFixedTable P L _ realizedBinary hardBinary

end SymPlGH.Bridge
