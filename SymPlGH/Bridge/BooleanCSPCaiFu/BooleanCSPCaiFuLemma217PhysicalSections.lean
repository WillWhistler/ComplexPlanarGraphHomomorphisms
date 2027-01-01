module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma42OneSection
public import SymPlGH.Problem.Binary.BinaryAffineRealSignConverse
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticSectionGlue
public import SymPlGH.Core.Boolean.BooleanModFourPhaseInjective

/-!
# The phase criterion on actual ordered source sections

Restricting an affine source section to its free coordinates retains
its normalized mod-four phase. If none of the selected physical caps
decreases a nonaffine table, the zero- and one-section phases glue and
give an affine witness for the original table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsBinaryAffineSupport IsCFGWBinaryAffine
  binaryWordBitsEquiv binaryWordBits)
open LinearMap (BilinForm)

noncomputable section

/-- The literal section of one ordered table in cyclic survivor order. -/
def caiFuLiteralFibreSignature {K : Type} (n : ℕ)
    (table : (Fin (n + 2) → Fin 2) → K)
    (slot : Fin (n + 2)) (bit : Fin 2) : SymPlGH.Statement.Signature K 2 :=
  ⟨n + 1, fun tail => table (caiFuSelectedRightFibreWord (n + 1) slot bit tail)⟩

/-- The literal section at one source port in cyclic survivor order. -/
def caiFuSelectedFibreSignature (P : Presentation 2) (n : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (slot : Fin (n + 2)) (bit : Fin 2) : SymPlGH.Statement.Signature ℂ 2 :=
  ⟨n + 1, fun tail => presentationComplexEmbedding P
    (source.sourceValue (caiFuSelectedRightFibreWord (n + 1) slot bit tail))⟩

/-- A unit physical zero cap realizes the literal cyclic section. -/
theorem caiFuActualSelectedZeroCap_complexSignature_eq
    (P : Presentation 2) (n : ℕ) (slot : Fin (n + 2))
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (zero : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (zeroValue : ∀ bit : Fin 2, zero.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0) :
    caiFuComplexBoundarySignature P (caiFuActualSelectedZeroCap n slot source zero) =
      caiFuSelectedFibreSignature P n source slot 0 := by
  unfold caiFuSelectedFibreSignature caiFuComplexBoundarySignature
  congr 1
  funext word
  exact congrArg (presentationComplexEmbedding P)
    (caiFuActualSelectedZeroCap_value n slot source zero zeroValue word)

private theorem fourthPhase_on_selectedFibre
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (n : ℕ) (values : (Fin (n + 2) → Fin 2) → ℂ)
    (chart : BinaryAffineCoordinateChart (⟨n + 2, values⟩ : SymPlGH.Statement.Signature ℂ 2))
    (scale : ℂ) (nonzero : scale ≠ 0)
    (exponent : (Fin chart.dimension → ZMod 2) → ZMod 4)
    (read : ∀ x, values (chart.word x) = scale * fourthPhase Complex.I (exponent x))
    (slot : Fin (n + 2)) (bit : Fin 2)
    (origin : Fin chart.dimension → ZMod 2)
    (lift : V →ₗ[ZMod 2] (Fin chart.dimension → ZMod 2))
    (fixed : ∀ x, chart.word (origin + lift x) slot = bit)
    (affine : IsCFGWBinaryAffine Complex.I (caiFuLiteralFibreSignature n values slot bit)) :
    ∃ (B : BilinForm (ZMod 2) V) (Q : BooleanModFourQuadratic B),
      ∀ x, Q x = exponent (origin + lift x) - exponent origin := by
  let g := caiFuLiteralFibreSignature n values slot bit
  let erase := caiFuSelectedTailLinear n slot
  let offset := erase (chart.lift origin)
  let linear := erase.comp (chart.lift.comp lift)
  let e := caiFuSelectedRightFibreEquiv (n + 1) slot bit
  let original (x : V) : {word : Fin (n + 2) → Fin 2 // word slot = bit} :=
    ⟨chart.word (origin + lift x), fixed x⟩
  let word := (binaryWordBitsEquiv (n + 1)).symm
  have wordEq (x : V) : word (offset + linear x) = e.symm (original x) := by
    apply (binaryWordBitsEquiv (n + 1)).injective
    change (binaryWordBitsEquiv (n + 1)) ((binaryWordBitsEquiv (n + 1)).symm (offset + linear x)) =
      binaryWordBits ((caiFuSelectedRightFibreEquiv (n + 1) slot bit).symm (original x))
    rw [Equiv.apply_symm_apply, caiFuSelectedRightFibreEquiv_inverse_bits n slot bit (original x)]
    change offset + linear x = erase (binaryWordBits (chart.word (origin + lift x)))
    calc
      _ = erase (chart.lift (origin + lift x)) := by
        change erase (chart.lift origin) + erase (chart.lift (lift x)) = erase (chart.lift (origin + lift x))
        rw [map_add chart.lift]
        exact (map_add erase (chart.lift origin) (chart.lift (lift x))).symm
      _ = _ := congrArg erase (chart.bits_word (origin + lift x)).symm
  have table (x : V) :
      g.table (word (offset + linear x)) = scale * fourthPhase Complex.I (exponent (origin + lift x)) := by
    rw [wordEq]
    have recovered : caiFuSelectedRightFibreWord (n + 1) slot bit (e.symm (original x)) =
        chart.word (origin + lift x) :=
      congrArg Subtype.val (e.apply_symm_apply (original x))
    change values (caiFuSelectedRightFibreWord (n + 1) slot bit (e.symm (original x))) = _
    rw [recovered, read]
  have vacuum : g.table (word offset) = scale * fourthPhase Complex.I (exponent origin) := by
    simpa only [map_zero, add_zero] using table (0 : V)
  have present (x : V) : g.table (word (offset + linear x)) ≠ 0 := by
    rw [table]
    exact mul_ne_zero nonzero (pow_ne_zero _ Complex.I_ne_zero)
  obtain ⟨B, Q, localPhase⟩ := affine.exists_fourthPhase_on_affineChart g offset linear present
  refine ⟨B, Q, fun x => ?_⟩
  have compared := localPhase x
  change g.table (word (offset + linear x)) = g.table (word offset) * fourthPhase Complex.I (Q x) at compared
  rw [table, vacuum, mul_assoc, ← fourthPhase_add _ Complex.I_sq] at compared
  have same := fourthPhase_injective Complex.I Complex.I_sq (mul_left_cancel₀ nonzero compared)
  rw [same, add_sub_cancel_left]

/-- Cai–Fu Lemma 2.17 for an ordered table with an affine support.
The zero sections at all free ports and the first one section
determine affinity in dimension at least four. -/
theorem caiFuFourthRootAffineSupport_of_tableSections
    (n k : ℕ) (large : 3 ≤ k) (values : (Fin (n + 2) → Fin 2) → ℂ)
    (affineSupport : IsBinaryAffineSupport (⟨n + 2, values⟩ : SymPlGH.Statement.Signature ℂ 2))
    (chart : BinaryAffineCoordinateChart (⟨n + 2, values⟩ : SymPlGH.Statement.Signature ℂ 2))
    (width : chart.dimension = k + 1)
    (scale : ℂ) (nonzero : scale ≠ 0)
    (exponent : (Fin chart.dimension → ZMod 2) → ZMod 4) (exponentZero : exponent 0 = 0)
    (read : ∀ x, values (chart.word x) = scale * fourthPhase Complex.I (exponent x))
    (zeroSections : ∀ i, IsCFGWBinaryAffine Complex.I (caiFuLiteralFibreSignature n values (chart.ports i) 0))
    (oneSection : IsCFGWBinaryAffine Complex.I
      (caiFuLiteralFibreSignature n values (chart.ports (Fin.cast width.symm 0)) 1)) :
    IsCFGWBinaryAffine Complex.I (⟨n + 2, values⟩ : SymPlGH.Statement.Signature ℂ 2) := by
  rcases chart with ⟨d, ports, lift, selected, support⟩
  dsimp at width
  subst d
  let f : SymPlGH.Statement.Signature ℂ 2 := ⟨n + 2, values⟩
  let chart : BinaryAffineCoordinateChart f := ⟨k + 1, ports, lift, selected, support⟩
  have slices (i : Fin (k + 1)) : ∃ (B : BilinForm (ZMod 2) (booleanZeroCoordinate i))
      (Q : BooleanModFourQuadratic B), ∀ x, Q x = exponent x.val := by
    have fixed (x : booleanZeroCoordinate i) :
        chart.word (0 + (booleanZeroCoordinate i).subtype x) (chart.ports i) = 0 := by
      rw [zero_add, chart.word_apply_port]
      have zero : x.val i = 0 := x.property
      exact ite_eq_left zero
    obtain ⟨B, Q, values⟩ := fourthPhase_on_selectedFibre n values chart scale nonzero
      exponent read (ports i) 0 0 (booleanZeroCoordinate i).subtype fixed (zeroSections i)
    refine ⟨B, Q, fun x => ?_⟩
    change Q x = exponent ((booleanZeroCoordinate i).subtype x)
    simpa only [zero_add, exponentZero, sub_zero] using values x
  let origin : Fin (k + 1) → ZMod 2 := Fin.cons 1 0
  let enter := (booleanZeroCoordinate (0 : Fin (k + 1))).subtype.comp (booleanFirstZeroLinear k)
  have literal (x : Fin k → ZMod 2) : origin + enter x = Fin.cons 1 x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change 1 + (0 : ZMod 2) = 1
      simp
    · change 0 + x j = x j
      simp
  have fixed (x : Fin k → ZMod 2) : chart.word (origin + enter x) (chart.ports 0) = 1 := by
    rw [literal, chart.word_apply_port, Fin.cons_zero]
    decide
  obtain ⟨D, Q₁, values₁⟩ :=
    fourthPhase_on_selectedFibre n values chart scale nonzero exponent read
      (ports 0) 1 origin enter fixed oneSection
  have tailPhase : ∀ x, Q₁ x = exponent (Fin.cons 1 x) - exponent (Fin.cons 1 0) := by
    intro x
    rw [values₁, literal]
  obtain ⟨B, Q, values⟩ :=
    exists_booleanModFourQuadratic_of_zero_one_sections large exponent slices ⟨D, Q₁, tailPhase⟩
  refine chart.isCFGWBinaryAffine_of_fourthQuadratic Complex.I scale affineSupport Q (fun x => ?_)
  rw [values]
  exact read x

/-- Apply the ordered table criterion to the original complex table
of an actual boundary. -/
theorem caiFuFourthRootAffineSupport_of_literalSections
    (P : Presentation 2) (n k : ℕ) (large : 3 ≤ k)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (affineSupport : IsBinaryAffineSupport (caiFuComplexBoundarySignature P source))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (width : chart.dimension = k + 1)
    (scale : ℂ) (nonzero : scale ≠ 0)
    (exponent : (Fin chart.dimension → ZMod 2) → ZMod 4) (exponentZero : exponent 0 = 0)
    (read : ∀ x, (caiFuComplexBoundarySignature P source).table (chart.word x) =
      scale * fourthPhase Complex.I (exponent x))
    (zeroSections : ∀ i, IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P n source (chart.ports i) 0))
    (oneSection : IsCFGWBinaryAffine Complex.I
      (caiFuSelectedFibreSignature P n source (chart.ports (Fin.cast width.symm 0)) 1)) :
    IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source) :=
  caiFuFourthRootAffineSupport_of_tableSections n k large (caiFuComplexBoundarySignature P source).table
    affineSupport chart width scale nonzero exponent exponentZero read zeroSections oneSection

/-- Read all fourth-root coefficients on the nonzero support chart,
with exponent zero at the source vacuum. -/
theorem caiFuActualChart_exists_fourthExponent (P : Presentation 2) {arity : ℕ}
    (source : PaletteFormalBoundary P.palette (fun _ : Fin arity => false))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (vacuum : source.sourceValue (fun _ => 0) ≠ 0)
    (roots : ∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 = 1) :
    ∃ exponent : (Fin chart.dimension → ZMod 2) → ZMod 4, exponent 0 = 0 ∧
      ∀ x, (caiFuComplexBoundarySignature P source).table (chart.word x) =
        presentationComplexEmbedding P (source.sourceValue (fun _ => 0)) *
          fourthPhase Complex.I (exponent x) := by
  let f := caiFuComplexBoundarySignature P source
  let emb := presentationComplexEmbedding P
  let scale := emb (source.sourceValue (fun _ => 0))
  have scaleNZ : scale ≠ 0 := (map_ne_zero emb).mpr vacuum
  have powers (x : Fin chart.dimension → ZMod 2) :
      ∃ phase : ZMod 4, f.table (chart.word x) = scale * fourthPhase Complex.I phase := by
    have present : source.sourceValue (chart.word x) ≠ 0 :=
      (map_ne_zero emb).mp (chart.supportEquiv x).property
    have root := congrArg emb (roots (chart.word x) present)
    simp only [map_pow, map_one] at root
    obtain ⟨phase, value⟩ := exists_fourthPhase_of_pow_four_eq_one Complex.I Complex.I_sq _ root
    refine ⟨phase, ?_⟩
    change emb (source.sourceValue (chart.word x)) = scale * fourthPhase Complex.I phase
    rw [← value, map_div₀, mul_comm, div_mul_cancel₀ _ scaleNZ]
  choose exponent read using powers
  have exponentZero : exponent 0 = 0 := by
    apply fourthPhase_injective Complex.I Complex.I_sq
    have atZero := read 0
    rw [chart.word_zero] at atZero
    change scale = scale * fourthPhase Complex.I (exponent 0) at atZero
    rw [fourthPhase_zero]
    apply mul_left_cancel₀ scaleNZ
    rw [← atZero, mul_one]
  exact ⟨exponent, exponentZero, read⟩

/-- A nonaffine even fourth-root table with a free chart of dimension
at least four has a strictly smaller actual nonaffine even section. -/
theorem caiFuActualFourthRoot_descent_of_fourFree
    (P : Presentation 2) (n : ℕ) (positive : 0 < n)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (zero : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (pairedOne : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (leftParity : CaiFuEvenParityGateResource P.palette 2)
    (caps : ActualEqualityCaps P.palette)
    (zeroValue : ∀ bit : Fin 2, zero.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0)
    (factor : P.K) (factorNZ : factor ≠ 0)
    (oneValue : pairedOne.sourceValue (fun _ => 1) = factor)
    (onlyOne : ∀ bits, pairedOne.sourceValue bits ≠ 0 → bits = fun _ => 1)
    (vacuum : source.sourceValue (fun _ => 0) ≠ 0)
    (roots : ∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 = 1)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (affineSupport : IsBinaryAffineSupport (caiFuComplexBoundarySignature P source))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (dimension : 4 ≤ chart.dimension)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ∃ child : PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false),
      (¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child)) ∧
      ∀ word, booleanHammingWeight word % 2 ≠ 0 → child.sourceValue word = 0 := by
  classical
  let emb := presentationComplexEmbedding P
  let scale := emb (source.sourceValue (fun _ => 0))
  have scaleNZ : scale ≠ 0 := (map_ne_zero emb).mpr vacuum
  let k := chart.dimension - 1
  have large : 3 ≤ k := by dsimp [k]; omega
  have width : chart.dimension = k + 1 := by dsimp [k]; omega
  let first := chart.ports (Fin.cast width.symm 0)
  by_cases badZero : ∃ i : Fin chart.dimension, ¬ IsCFGWBinaryAffine Complex.I
      (caiFuComplexBoundarySignature P (caiFuActualSelectedZeroCap n (chart.ports i) source zero))
  · obtain ⟨i, bad⟩ := badZero
    exact ⟨_, bad, caiFuActualSelectedZeroCap_even n (chart.ports i) source zero zeroValue even⟩
  push Not at badZero
  let cappedOne := caiFuActualSelectedOneCap n positive first source zero pairedOne leftParity caps
  by_cases oneAffine : IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P cappedOne)
  · exfalso
    apply outside
    obtain ⟨exponent, exponentZero, read⟩ :=
      caiFuActualChart_exists_fourthExponent P source chart vacuum roots
    refine caiFuFourthRootAffineSupport_of_literalSections P n k large source affineSupport chart width
      scale scaleNZ exponent exponentZero read (fun i => ?_) ?_
    · rw [← caiFuActualSelectedZeroCap_complexSignature_eq P n (chart.ports i) source zero zeroValue]
      exact badZero i
    · exact (caiFuActualSelectedOneCap_affine_iff P n positive first source zero pairedOne leftParity
        caps zeroValue factor factorNZ oneValue onlyOne).mp oneAffine
  · exact ⟨cappedOne, oneAffine, caiFuActualSelectedOneCap_even n positive first source zero pairedOne
      leftParity caps zeroValue factor oneValue onlyOne even⟩

/-- If a port is identically zero on the affine support of a
fourth-root table, capping that port preserves affine nonmembership. -/
theorem caiFuActualFourthRoot_zeroConstantPort_nonaffine
    (P : Presentation 2) (n : ℕ) (slot : Fin (n + 2))
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (zero : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (zeroValue : ∀ bit : Fin 2, zero.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0)
    (vacuum : source.sourceValue (fun _ => 0) ≠ 0)
    (roots : ∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 = 1)
    (affineSupport : IsBinaryAffineSupport (caiFuComplexBoundarySignature P source))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (constant : ∀ word, source.sourceValue word ≠ 0 → word slot = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P (caiFuActualSelectedZeroCap n slot source zero)) := by
  intro affine
  apply outside
  rw [caiFuActualSelectedZeroCap_complexSignature_eq P n slot source zero zeroValue] at affine
  obtain ⟨exponent, exponentZero, read⟩ := caiFuActualChart_exists_fourthExponent P source chart vacuum roots
  let emb := presentationComplexEmbedding P
  let scale := emb (source.sourceValue (fun _ => 0))
  have scaleNZ : scale ≠ 0 := (map_ne_zero emb).mpr vacuum
  let identity : (Fin chart.dimension → ZMod 2) →ₗ[ZMod 2] (Fin chart.dimension → ZMod 2) := LinearMap.id
  have fixed (x : Fin chart.dimension → ZMod 2) : chart.word (0 + identity x) slot = 0 := by
    apply constant
    exact (map_ne_zero emb).mp (chart.supportEquiv (0 + identity x)).property
  obtain ⟨B, Q, values⟩ := fourthPhase_on_selectedFibre n (caiFuComplexBoundarySignature P source).table chart scale scaleNZ
    exponent read slot 0 0 identity fixed affine
  refine chart.isCFGWBinaryAffine_of_fourthQuadratic Complex.I scale affineSupport Q (fun x => ?_)
  have exactPhase : Q x = exponent x := by
    simpa only [zero_add, identity, LinearMap.id_apply, exponentZero, sub_zero] using values x
  rw [exactPhase]
  exact read x

end

end SymPlGH.Bridge
