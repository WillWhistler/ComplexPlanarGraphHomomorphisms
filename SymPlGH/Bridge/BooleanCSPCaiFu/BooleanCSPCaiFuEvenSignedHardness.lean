module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenRealBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualSignedSupportDescent

/-!
# Theorem 4.9 on even real signatures up to scale

The normalized ratios are either an immediate non-root terminal or
real signs. The signed caps and XOR merges reduce arity and retain
realness up to scale. Every temporary low parity label is removed
through its actual original-palette realization.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine IsBinaryAffineSupport BinaryAffineCoordinateChart
  binaryXor binaryXor_zero_left binaryXor_zero_right binaryXor_self_zero binaryOneCount_eq_zero_iff_allZero)
open scoped Classical

private theorem evenSmall_comparison (m : ℕ) (small : m ≤ 2) :
    ∀ x y : Fin m → Fin 2, booleanHammingWeight x % 2 = 0 →
      booleanHammingWeight y % 2 = 0 → x = (fun _ => 0) ∨ y = (fun _ => 0) ∨ x = y := by
  interval_cases m <;> decide

/-- At most two even ports with a nonzero vacuum have affine
support. Every pair of supported words is equal or includes zero. -/
theorem caiFuActualEvenSmall_has_affineSupport (P : Presentation 2) (m : ℕ) (small : m ≤ 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (vacuum : source.sourceValue (fun _ => 0) ≠ 0)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    IsBinaryAffineSupport (caiFuComplexBoundarySignature P source) := by
  let f := caiFuComplexBoundarySignature P source
  let emb := presentationComplexEmbedding P
  have fNZ : f.table (fun _ => 0) ≠ 0 := (map_ne_zero emb).mpr vacuum
  have supportEven (x : Fin m → Fin 2) (present : f.table x ≠ 0) : booleanHammingWeight x % 2 = 0 := by
    by_contra odd
    exact present (by change emb (source.sourceValue x) = 0; rw [even x odd, map_zero])
  apply IsBinaryAffineSupport.of_vacuum_xor f fNZ
  intro x y xIn yIn
  change Fin m → Fin 2 at x y
  change emb (source.sourceValue (binaryXor x y)) ≠ 0
  rcases evenSmall_comparison m small x y (supportEven x xIn) (supportEven y yIn) with zero | zero | same
  · rw [zero, binaryXor_zero_left]
    exact yIn
  · rw [zero, binaryXor_zero_right]
    exact xIn
  · rw [same, binaryXor_self_zero]
    exact fNZ

/-- A support chart of an even table of arity at most two
has at most one free coordinate. -/
theorem caiFuActualEvenSmall_chart_dimension_le_one (P : Presentation 2) (m : ℕ) (small : m ≤ 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source)) :
    chart.dimension ≤ 1 := by
  classical
  let f := caiFuComplexBoundarySignature P source
  let emb := presentationComplexEmbedding P
  let support := {word : Fin m → Fin 2 // f.table word ≠ 0}
  let _ : Fintype support := inferInstanceAs
    (Fintype {word : Fin m → Fin 2 // f.table word ≠ 0})
  let marker (word : support) : Fin 2 := if word.val = (fun _ => 0) then 0 else 1
  have atEven (word : support) : booleanHammingWeight word.val % 2 = 0 := by
    by_contra odd
    exact word.property (by change emb (source.sourceValue word.val) = 0; rw [even _ odd, map_zero])
  have injective : Function.Injective marker := by
    intro x y equal
    apply Subtype.ext
    rcases evenSmall_comparison m small x.val y.val (atEven x) (atEven y) with zero | zero | same
    · have yZero : y.val = (fun _ => 0) := by
        by_contra different
        simp [marker, zero, different] at equal
      exact zero.trans yZero.symm
    · have xZero : x.val = (fun _ => 0) := by
        by_contra different
        simp [marker, zero, different] at equal
      exact xZero.trans zero.symm
    · exact same
  have cardinal : 2 ^ chart.dimension ≤ 2 := by
    calc
      _ = Fintype.card (Fin chart.dimension → ZMod 2) := by simp
      _ = Fintype.card support := Fintype.card_congr chart.supportEquiv
      _ ≤ _ := by simpa using Fintype.card_le_of_injective marker injective
  by_contra! many
  have four : 2 ^ 2 ≤ 2 ^ chart.dimension :=
    Nat.pow_le_pow_right (by decide : 0 < 2) many
  omega

private theorem evenSignedSmall_affine (P : Presentation 2) (m : ℕ) (small : m ≤ 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (scale : P.K) (nonzero : scale ≠ 0) (vacuum : source.sourceValue (fun _ => 0) = scale)
    (signed : ∀ word, source.sourceValue word = 0 ∨
      source.sourceValue word = scale ∨ source.sourceValue word = -scale)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source) := by
  let f := caiFuComplexBoundarySignature P source
  let emb := presentationComplexEmbedding P
  let c := emb scale
  have fVacuum : f.table (fun _ => 0) = c := congrArg emb vacuum
  have fNZ : f.table (fun _ => 0) ≠ 0 := fVacuum ▸ (map_ne_zero emb).mpr nonzero
  have affine := caiFuActualEvenSmall_has_affineSupport P m small source (vacuum ▸ nonzero) even
  have signedComplex (word : Fin m → Fin 2) : f.table word = 0 ∨ f.table word = c ∨ f.table word = -c := by
    change emb (source.sourceValue word) = 0 ∨
      emb (source.sourceValue word) = c ∨ emb (source.sourceValue word) = -c
    rcases signed word with h | h | h <;> simp [h, c]
  obtain ⟨chart⟩ := affine.exists_coordinateChart f fNZ
  obtain ⟨phaseBit, zero, read⟩ :=
    BinaryAffineCoordinateChart.exists_realSignExponent f chart c fVacuum signedComplex
  have dimension : chart.dimension ≤ m := by
    have bound := Fintype.card_le_of_injective chart.ports chart.ports.injective
    simpa [f, caiFuComplexBoundarySignature] using bound
  obtain ⟨B, phase, phaseEq⟩ := exists_booleanQuadratic_of_card_le_two phaseBit zero
    (by simpa using dimension.trans small)
  apply chart.isCFGWBinaryAffine_of_realQuadratic Complex.I c Complex.I_sq affine phase
  intro word
  rw [phaseEq]
  exact read word

private theorem selected_even_support
    (P : Presentation 2) {m : ℕ}
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (word : Fin m → Fin 2) (selected : source.sourceValue word ≠ 0) :
    booleanHammingWeight word % 2 = 0 := by
  by_contra odd
  exact selected (even word odd)

/-- Normalize an even table about a supported point using the named
parity resources. The ordered shifted table and its exact scale
are retained for subsequent reductions. -/
theorem caiFuActualEvenVacuumShift_of_namedResources
    (P : Presentation 2) [CharZero P.K]
    (leftPin : CaiFuZeroPinResource P.palette)
    (left_trace : CaiFuEvenParityGateResource P.palette 1)
    (leftParity : CaiFuEvenParityGateResource P.palette 2)
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (m : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (support : ∃ word, source.sourceValue word ≠ 0)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    ∃ (point : Fin m → Fin 2) (factor : P.K)
      (ready : PaletteFormalBoundary P.palette (fun _ : Fin m => false)),
      source.sourceValue point ≠ 0 ∧ booleanHammingWeight point % 2 = 0 ∧ factor ≠ 0 ∧
      (∀ word, ready.sourceValue word = factor * source.sourceValue (binaryXor word point)) ∧
      ready.sourceValue (fun _ => 0) ≠ 0 := by
  have evenSelected := selected_even_support P source even
  by_cases atZero : source.sourceValue (fun _ => 0) = 0
  · have atLeast : 2 ≤ m := by
      obtain ⟨point, nonzero⟩ := support
      have parity := evenSelected point nonzero
      have size := booleanHammingWeight_le_arity point
      have positive : 0 < booleanHammingWeight point := by
        by_contra! closed
        have total : SymPlGH.GHStatement.binaryOneCount point = 0 := by
          rw [← caiFuHammingWeight_eq_binaryOneCount]
          omega
        have eqZero := funext (binaryOneCount_eq_zero_iff_allZero point |>.mp total)
        exact nonzero (eqZero.symm ▸ atZero)
      omega
    by_cases binary : m = 2
    · subst m
      obtain ⟨factor, ready, selected, hfactor, value, vacuum⟩ :=
        caiFuActual_zeroVacuum_binaryNormalize_of_eqFour P.palette leftParity eqFour wire
          copyValue wireValue source support atZero evenSelected
      have pointNZ : source.sourceValue (fun _ => 1) ≠ 0 := selected ▸ hfactor
      exact ⟨_, factor, ready, pointNZ, evenSelected _ pointNZ, hfactor, value, vacuum⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      obtain ⟨point, factor, ready, selected, _, hfactor, value, vacuum⟩ :=
        caiFuActual_zeroVacuum_evenPointNormalize_of_eqFour P.palette leftPin left_trace leftParity
          eqFour wire copyValue wireValue n (by omega) source support atZero evenSelected
      exact ⟨point, factor, ready, selected, evenSelected point selected, hfactor, value, vacuum⟩
  · refine ⟨fun _ => 0, 1, source, atZero, evenSelected _ atZero, one_ne_zero, fun word => ?_, atZero⟩
    rw [binaryXor_zero_right, one_mul]

private theorem exists_evenRealNonzeroVacuum
    (P : Presentation 2) [CharZero P.K]
    (leftPin : CaiFuZeroPinResource P.palette)
    (left_trace : CaiFuEvenParityGateResource P.palette 1)
    (leftParity : CaiFuEvenParityGateResource P.palette 2)
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (m : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (real : CaiFuBoundaryRealUpToScale P source)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (nonaffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ∃ ready : PaletteFormalBoundary P.palette (fun _ : Fin m => false),
      ready.sourceValue (fun _ => 0) ≠ 0 ∧ CaiFuBoundaryRealUpToScale P ready ∧
      (∀ word, booleanHammingWeight word % 2 ≠ 0 → ready.sourceValue word = 0) ∧
      ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P ready) := by
  have support : ∃ word, source.sourceValue word ≠ 0 := by
    by_contra! allZero
    apply nonaffine
    exact ⟨0, [], [], fun word => by
      simp [caiFuComplexBoundarySignature, allZero word, SymPlGH.GHStatement.BinaryAffineSupport]⟩
  obtain ⟨point, factor, ready, _, pointEven, factorNZ, value, vacuum⟩ :=
    caiFuActualEvenVacuumShift_of_namedResources P leftPin left_trace leftParity eqFour wire
      copyValue wireValue m source support even
  exact ⟨ready, vacuum, CaiFuBoundaryRealUpToScale.shift P source ready point factor factorNZ value real,
    caiFuActualXorShift_even P source ready point factor value pointEven even,
    caiFuActualXorShift_nonaffine P source ready point factor factorNZ value nonaffine⟩

/-- Theorem 4.9(C), together with all real-line cases of (A) and (D),
in the fixed presentation with named left normalization resources. -/
theorem caiFuEvenReal_of_namedNormalization_structuredHard (P : Presentation 2)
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
    (m : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (real : CaiFuBoundaryRealUpToScale P source)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (nonaffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    CaiFuStructuredPlanarHard P := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  induction m using Nat.strong_induction_on with
  | ind m smaller =>
    obtain ⟨ready, vacuum, real, even, nonaffine⟩ := exists_evenRealNonzeroVacuum P
      leftPin left_trace leftParity eqFour wire copyValue wireValue m source real even nonaffine
    let scale := ready.sourceValue (fun _ => 0)
    let emb := presentationComplexEmbedding P
    have sourceEven := selected_even_support P ready even
    by_cases nonroot : ∃ word, ready.sourceValue word ≠ 0 ∧ (ready.sourceValue word / scale) ^ 4 ≠ 1
    · obtain ⟨word, present, outside⟩ := nonroot
      exact caiFuEvenSource_nonRootEntry_structuredHard P m ready word (sourceEven word present)
        eqFour wire pin parity copyValue parityValue wireValue pinValue vacuum present outside
    have roots (word : Fin m → Fin 2) (present : ready.sourceValue word ≠ 0) :
        (ready.sourceValue word / scale) ^ 4 = 1 := by
      by_contra outside
      exact nonroot ⟨word, present, outside⟩
    have signed := CaiFuBoundaryRealUpToScale.signed_of_fourthRoots P ready real vacuum roots
    by_cases small : m ≤ 2
    · exact (nonaffine (evenSignedSmall_affine P m small ready scale vacuum rfl signed even)).elim
    by_cases negative : ∃ word, ready.sourceValue word = -scale
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      have positive : 0 < n := by omega
      obtain ⟨point, atNegative⟩ := negative
      have pointNZ : ready.sourceValue point ≠ 0 := by
        rw [atNegative]
        exact neg_ne_zero.mpr vacuum
      have pointWeight : 0 < booleanHammingWeight point := by
        by_contra! noSupport
        have total : SymPlGH.GHStatement.binaryOneCount point = 0 := by
          rw [← caiFuHammingWeight_eq_binaryOneCount]
          omega
        have atZero := funext (binaryOneCount_eq_zero_iff_allZero point |>.mp total)
        rw [atZero] at atNegative
        exact vacuum (CharZero.eq_neg_self_iff.mp atNegative)
      obtain ⟨sign, signValue⟩ := exists_caiFuActualEvenSource_endpointDiagonal P (n + 2) ready point
        (sourceEven point pointNZ) pointWeight eqFour wire pin copyValue wireValue pinValue
      have signTable (u v : Fin 2) : sign.sourceValue ![u,v] =
          if u = v then (if u = 0 then scale else -scale) else 0 := by
        rw [signValue, atNegative]
      by_cases affineSupport : IsBinaryAffineSupport (caiFuComplexBoundarySignature P ready)
      · let leftZero := caiFuEvenSourceLeftZeroPin eqFour wire pin
        let resources := caiFuActualLowParityResources eqFour wire pin parity copyValue wireValue pinValue parityValue
        let caps := caiFuTernaryParityTransferCaps eqFour wire copyValue wireValue
        rcases caiFuActualSignedAffineSupport_descentOrDiagonal P n ready leftZero
            (caiFuEvenSourceLeftZeroPin_value eqFour wire pin copyValue wireValue pinValue)
            resources sign caps wire wireValue scale vacuum signTable even scale vacuum rfl
            signed affineSupport nonaffine with child | terminal
        · obtain ⟨child, outside, childEven, _, childSigned⟩ := child
          exact smaller (n + 1) (by omega) child
            (CaiFuBoundaryRealUpToScale.of_signed P child scale vacuum childSigned) childEven outside
        · obtain ⟨boundary, firstNZ, lastNZ, root⟩ := terminal
          let a := boundary.sourceValue ![0,0]
          let b := boundary.sourceValue ![1,1]
          have last : boundary.sourceValue ![1,1] = a * (b / a) := by
            change b = a * (b / a)
            rw [mul_comm, div_mul_cancel₀ _ firstNZ]
          exact caiFuEvenDiagonal_of_actualCopyFour_structuredHard P eqFour boundary wire parity
            copyValue parityValue wireValue a (b / a) firstNZ rfl last (div_ne_zero lastNZ firstNZ) root
      · have sourceNotAffine : ¬ IsBinaryAffineSupport ⟨n + 2, ready.sourceValue⟩ := by
          rintro ⟨rows, exactRows⟩
          exact affineSupport ⟨rows, fun word => (map_ne_zero emb).trans (exactRows word)⟩
        have unitMagnitude (word : Fin (n + 2) → Fin 2) (present : ready.sourceValue word ≠ 0) :
            ‖emb (ready.sourceValue word / ready.sourceValue (fun _ => 0))‖ = 1 := by
          rcases (signed word).resolve_left present with same | opposite
          · rw [same, div_self vacuum, map_one, norm_one]
          · rw [opposite, neg_div, div_self vacuum, map_neg, map_one, norm_neg, norm_one]
        obtain ⟨child, outside, childEven, factor, factorNZ, exactTable⟩ :=
          caiFuActualSignedSupportDescent_linearCombination P n positive ready eqFour wire pin parity sign
            copyValue wireValue pinValue parityValue scale vacuum signTable vacuum unitMagnitude even sourceNotAffine
        exact smaller (n + 1) (by omega) child
          (CaiFuBoundaryRealUpToScale.linearCombination P ready child factor factorNZ exactTable real)
          childEven outside
    · have indicator (word : Fin m → Fin 2) : ready.sourceValue word = 0 ∨ ready.sourceValue word = scale := by
        rcases signed word with zero | same | opposite
        · exact Or.inl zero
        · exact Or.inr same
        · exact (negative ⟨word, opposite⟩).elim
      exact caiFuEvenScaledIndicator_structuredHard P eqFour wire pin parity copyValue wireValue pinValue
        parityValue m ready scale vacuum indicator rfl even nonaffine

end SymPlGH.Bridge
