module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenSignedHardness
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma217PhysicalSections
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenSignResources

/-!
# Reduce the even fourth-root branch to two or three free coordinates

The non-root and real branches already give hardness. For an
imaginary fourth-root entry, the actual diagonal provides both sign
and paired-one gadgets. Support or coordinate-section descent then
decreases the arity. The remaining small affine chart has no
constant ports and all its one-coordinate sections are affine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsBinaryAffineSupport IsCFGWBinaryAffine
  binaryOneCount_eq_zero_iff_allZero)
open scoped Classical

/-- The remaining normalized source input to the dimension-two
and dimension-three compression in Cai–Fu Lemma 4.6. -/
structure CaiFuSmallFourthRootSource (P : Presentation 2) where
  n : ℕ
  positive : 0 < n
  table : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false)
  vacuum : table.sourceValue (fun _ => 0) ≠ 0
  roots : ∀ word, table.sourceValue word ≠ 0 →
    (table.sourceValue word / table.sourceValue (fun _ => 0)) ^ 4 = 1
  even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → table.sourceValue word = 0
  nonaffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P table)
  affineSupport : IsBinaryAffineSupport (caiFuComplexBoundarySignature P table)
  chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P table)
  dimension : chart.dimension = 2 ∨ chart.dimension = 3
  nonconstant : ∀ slot : Fin (n + 2), ∃ word, table.sourceValue word ≠ 0 ∧ word slot = 1
  sectionAffine : ∀ slot bit, IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P n table slot bit)

/-- An even source of arity at most two with fourth-root ratios is affine. -/
theorem caiFuActualEvenSmall_fourthRoots_affine (P : Presentation 2) (m : ℕ) (small : m ≤ 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (vacuum : source.sourceValue (fun _ => 0) ≠ 0)
    (roots : ∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 = 1)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source) := by
  let f := caiFuComplexBoundarySignature P source
  have support := caiFuActualEvenSmall_has_affineSupport P m small source vacuum even
  have nonzero : f.table (fun _ => 0) ≠ 0 := (map_ne_zero (presentationComplexEmbedding P)).mpr vacuum
  obtain ⟨chart⟩ := support.exists_coordinateChart f nonzero
  obtain ⟨exponent, zero, exactPhase⟩ := caiFuActualChart_exists_fourthExponent P source chart vacuum roots
  obtain ⟨B, Q, values⟩ := exists_booleanModFourQuadratic_of_atMostOneCoordinate
    (caiFuActualEvenSmall_chart_dimension_le_one P m small source even chart) exponent zero
  refine chart.isCFGWBinaryAffine_of_fourthQuadratic Complex.I
    (presentationComplexEmbedding P (source.sourceValue (fun _ => 0))) support Q (fun x => ?_)
  rw [values]
  exact exactPhase x

/-- The complex image of an original-field fourth root has unit norm. -/
theorem caiFuFourthRoot_norm_one (P : Presentation 2) (x : P.K) (root : x ^ 4 = 1) :
    ‖presentationComplexEmbedding P x‖ = 1 := by
  have power := congrArg (fun z : P.K => ‖presentationComplexEmbedding P z‖) root
  simp only [map_pow, norm_pow, map_one, norm_one] at power
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 4 ≠ 0)).mp (by simpa only [one_pow] using power)

private theorem fourthRoot_sq_eq (P : Presentation 2) (x : P.K) (root : x ^ 4 = 1) :
    x ^ 2 = 1 ∨ x ^ 2 = -1 := by
  apply sq_eq_one_iff.mp
  rw [← pow_mul]
  exact root

/-- Reducing the two small nonconstant charts to a hard diagonal or a
smaller actual even table suffices for the complete even induction. -/
theorem caiFuEven_structuredHard_of_smallFourthRootReduction (P : Presentation 2)
    (leftPin : CaiFuZeroPinResource P.palette)
    (left_trace : CaiFuEvenParityGateResource P.palette 1)
    (leftParity : CaiFuEvenParityGateResource P.palette 2)
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (pinValue : ∀ u : Fin 2, pin.sourceValue ![u] = if u = 0 then 1 else 0)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (smallReduction : ∀ input : CaiFuSmallFourthRootSource P, CaiFuStructuredPlanarHard P ∨
      ∃ child : PaletteFormalBoundary P.palette (fun _ : Fin (input.n + 1) => false),
        (∀ word, booleanHammingWeight word % 2 ≠ 0 → child.sourceValue word = 0) ∧
        ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child))
    (m : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (nonaffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    CaiFuStructuredPlanarHard P := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  induction m using Nat.strong_induction_on with
  | ind m smaller =>
    have support : ∃ word, source.sourceValue word ≠ 0 := by
      by_contra! allZero
      apply nonaffine
      exact ⟨0, [], [], fun word => by
        simp [caiFuComplexBoundarySignature, allZero word, SymPlGH.GHStatement.BinaryAffineSupport]⟩
    obtain ⟨shift, factor, ready, _, shiftEven, factorNZ, value, vacuum⟩ :=
      caiFuActualEvenVacuumShift_of_namedResources P leftPin left_trace leftParity
        eqFour wire copyValue wireValue m source support even
    have readyEven := caiFuActualXorShift_even P source ready shift factor value shiftEven even
    have outside := caiFuActualXorShift_nonaffine P source ready shift factor factorNZ value nonaffine
    let scale := ready.sourceValue (fun _ => 0)
    let emb := presentationComplexEmbedding P
    have sourceEven (word : Fin m → Fin 2) (present : ready.sourceValue word ≠ 0) :
        booleanHammingWeight word % 2 = 0 := by
      by_contra odd
      exact present (readyEven word odd)
    by_cases nonroot : ∃ word, ready.sourceValue word ≠ 0 ∧ (ready.sourceValue word / scale) ^ 4 ≠ 1
    · obtain ⟨word, present, root⟩ := nonroot
      exact caiFuEvenSource_nonRootEntry_structuredHard P m ready word (sourceEven word present)
        eqFour wire pin parity copyValue parityValue wireValue pinValue vacuum present root
    have roots (word : Fin m → Fin 2) (present : ready.sourceValue word ≠ 0) :
        (ready.sourceValue word / scale) ^ 4 = 1 := by
      by_contra different
      exact nonroot ⟨word, present, different⟩
    by_cases small : m ≤ 2
    · exact (outside (caiFuActualEvenSmall_fourthRoots_affine P m small ready vacuum roots readyEven)).elim
    by_cases imaginary : ∃ word, (ready.sourceValue word / scale) ^ 2 = -1
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      have positive : 0 < n := by omega
      obtain ⟨point, square⟩ := imaginary
      have present : ready.sourceValue point ≠ 0 := by
        intro zero
        rw [zero, zero_div] at square
        norm_num at square
      have pointWeight : 0 < booleanHammingWeight point := by
        by_contra! closed
        have total : SymPlGH.GHStatement.binaryOneCount point = 0 := by
          rw [← caiFuHammingWeight_eq_binaryOneCount]
          omega
        have zero := funext ((binaryOneCount_eq_zero_iff_allZero point).mp total)
        rw [zero, div_self vacuum] at square
        norm_num at square
      obtain ⟨diag, entries⟩ := exists_caiFuActualEvenSource_endpointDiagonal P (n + 2) ready point
        (sourceEven point present) pointWeight eqFour wire pin copyValue wireValue pinValue
      let ratio := ready.sourceValue point / scale
      have first : diag.sourceValue ![0,0] = scale := by simpa [scale] using entries 0 0
      have last : diag.sourceValue ![1,1] = scale * ratio := by
        have read : scale * ratio = ready.sourceValue point := by
          change scale * (ready.sourceValue point / scale) = _
          rw [mul_comm, div_mul_cancel₀ _ vacuum]
        rw [read]
        simpa using entries 1 1
      obtain ⟨sign, pairedOne, signNZ, pairedNZ, signTable, pairedTable⟩ :=
        caiFuActual_signAndDoubleOne_of_squareRoot eqFour diag wire parity copyValue wireValue parityValue
          scale ratio vacuum first last square
      let pairedScale := scale ^ 2 * (2 * ratio)
      have signValue (u v : Fin 2) : sign.sourceValue ![u,v] =
          if u = v then (if u = 0 then scale ^ 2 else -(scale ^ 2)) else 0 := by
        rw [signTable]
        split_ifs <;> simp
      have pairedValue : pairedOne.sourceValue (fun _ => 1) = pairedScale := by
        have word : (fun _ : Fin 2 => (1 : Fin 2)) = ![1,1] := by
          funext i
          fin_cases i <;> rfl
        rw [word, pairedTable]
        simp [pairedScale]
      have onlyOne (word : Fin 2 → Fin 2) (nonzero : pairedOne.sourceValue word ≠ 0) :
          word = fun _ => 1 := by
        have vector : word = ![word 0,word 1] := by
          funext i
          fin_cases i <;> rfl
        by_cases all : word 0 = 1 ∧ word 1 = 1
        · funext i
          fin_cases i
          · exact all.1
          · exact all.2
        · exact (nonzero (by rw [vector, pairedTable, ite_eq_right all])).elim
      by_cases affineSupport : IsBinaryAffineSupport (caiFuComplexBoundarySignature P ready)
      · have cvac : (caiFuComplexBoundarySignature P ready).table (fun _ => 0) ≠ 0 :=
          (map_ne_zero emb).mpr vacuum
        obtain ⟨chart⟩ := affineSupport.exists_coordinateChart _ cvac
        let zero := caiFuEvenSourceLeftZeroPin eqFour wire pin
        let caps := caiFuTernaryParityTransferCaps eqFour wire copyValue wireValue
        have zeroValue := caiFuEvenSourceLeftZeroPin_value eqFour wire pin copyValue wireValue pinValue
        by_cases many : 4 ≤ chart.dimension
        · obtain ⟨child, childNonaffine, childEven⟩ :=
            caiFuActualFourthRoot_descent_of_fourFree P n positive ready zero pairedOne leftParity caps
              zeroValue pairedScale pairedNZ pairedValue onlyOne vacuum roots readyEven affineSupport chart many outside
          exact smaller (n + 1) (by omega) child childEven childNonaffine
        by_cases badZero : ∃ slot : Fin (n + 2), ¬ IsCFGWBinaryAffine Complex.I
            (caiFuComplexBoundarySignature P (caiFuActualSelectedZeroCap n slot ready zero))
        · obtain ⟨slot, childNonaffine⟩ := badZero
          exact smaller (n + 1) (by omega) _ (caiFuActualSelectedZeroCap_even n slot ready zero zeroValue readyEven)
            childNonaffine
        push Not at badZero
        by_cases badOne : ∃ slot : Fin (n + 2), ¬ IsCFGWBinaryAffine Complex.I
            (caiFuComplexBoundarySignature P (caiFuActualSelectedOneCap n positive slot ready zero pairedOne leftParity caps))
        · obtain ⟨slot, childNonaffine⟩ := badOne
          exact smaller (n + 1) (by omega) _
            (caiFuActualSelectedOneCap_even n positive slot ready zero pairedOne leftParity caps
              zeroValue pairedScale pairedValue onlyOne readyEven) childNonaffine
        push Not at badOne
        have dimension : chart.dimension = 2 ∨ chart.dimension = 3 := by
          by_contra! other
          obtain ⟨exp, vacuumPhase, read⟩ := caiFuActualChart_exists_fourthExponent P ready chart vacuum roots
          obtain ⟨B, Q, exactPhase⟩ :=
            exists_booleanModFourQuadratic_of_atMostOneCoordinate (by omega) exp vacuumPhase
          apply outside
          refine chart.isCFGWBinaryAffine_of_fourthQuadratic Complex.I (emb scale) affineSupport Q (fun x => ?_)
          rw [exactPhase]
          exact read x
        have nonconstant (slot : Fin (n + 2)) : ∃ word, ready.sourceValue word ≠ 0 ∧ word slot = 1 := by
          by_contra! absent
          have constant (word : Fin (n + 2) → Fin 2) (nonzero : ready.sourceValue word ≠ 0) : word slot = 0 :=
            ((by decide : ∀ bit : Fin 2, bit = 0 ∨ bit = 1) (word slot)).resolve_right (absent word nonzero)
          exact caiFuActualFourthRoot_zeroConstantPort_nonaffine P n slot ready zero zeroValue
            vacuum roots affineSupport chart constant outside (badZero slot)
        have sections (slot : Fin (n + 2)) (bit : Fin 2) :
            IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P n ready slot bit) := by
          rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) bit with rfl | rfl
          · rw [← caiFuActualSelectedZeroCap_complexSignature_eq P n slot ready zero zeroValue]
            exact badZero slot
          · exact (caiFuActualSelectedOneCap_affine_iff P n positive slot ready zero pairedOne leftParity caps
              zeroValue pairedScale pairedNZ pairedValue onlyOne).mp (badOne slot)
        let input : CaiFuSmallFourthRootSource P :=
          ⟨n, positive, ready, vacuum, roots, readyEven, outside, affineSupport, chart, dimension, nonconstant, sections⟩
        rcases smallReduction input with hard | ⟨child, childEven, childNonaffine⟩
        · exact hard
        · exact smaller (n + 1) (by omega) child childEven childNonaffine
      · have notSupport : ¬ IsBinaryAffineSupport ⟨n + 2, ready.sourceValue⟩ := by
          rintro ⟨rows, exactRows⟩
          exact affineSupport ⟨rows, fun word => (map_ne_zero emb).trans (exactRows word)⟩
        obtain ⟨child, childNonaffine, childEven⟩ :=
          cai_fu_actual_signed_support_descent P n positive ready eqFour wire pin parity sign
            copyValue wireValue pinValue parityValue (scale ^ 2) signNZ signValue vacuum
            (fun word nonzero => caiFuFourthRoot_norm_one P _ (roots word nonzero)) readyEven notSupport
        exact smaller (n + 1) (by omega) child childEven childNonaffine
    · have signed (word : Fin m → Fin 2) :
          ready.sourceValue word = 0 ∨ ready.sourceValue word = scale ∨ ready.sourceValue word = -scale := by
        by_cases zero : ready.sourceValue word = 0
        · exact Or.inl zero
        · right
          have square := (fourthRoot_sq_eq P _ (roots word zero)).resolve_right (fun h => imaginary ⟨word, h⟩)
          rcases sq_eq_one_iff.mp square with plus | minus
          · exact Or.inl ((div_eq_one_iff_eq vacuum).mp plus)
          · exact Or.inr (by simpa using (div_eq_iff vacuum).mp minus)
      exact caiFuEvenReal_of_namedNormalization_structuredHard P leftPin left_trace leftParity eqFour wire pin parity
        copyValue wireValue pinValue parityValue m ready (CaiFuBoundaryRealUpToScale.of_signed P ready scale vacuum signed)
        readyEven outside

end SymPlGH.Bridge
