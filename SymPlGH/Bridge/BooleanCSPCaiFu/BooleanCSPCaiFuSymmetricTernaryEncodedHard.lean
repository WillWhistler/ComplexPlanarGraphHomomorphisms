module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicFixedDegreeClassification
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWSymmetricBoundedTerminal
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedTernaryTerminal
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyReverseIncidence
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricUnaryEncodedHardInterface
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceResponseBound
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# Symmetric ternary plus unary: encoded planar hard source

The physical ternary selector and the proved degree-three/four binary
hard seed yield a bounded-copy query. Reverse incidence converts that
query into the literal two-symbol encoded planar CSP source. The
original ternary and unary are the only right rows; no right equality
or marker row is assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

/-- The fixed two-symbol source as a palette over the original exact
coefficient field. -/
noncomputable def caiFuSymmetricTernaryUnaryPresentation
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) (b : P.K) :
    Presentation 2 :=
  P.withPalette ⟨[],
    [{ arity := 3, table := table },
      booleanUnarySignature P (unaryRatioVector P b)]⟩

/-- The second right row is literally the normalized unary `[1,b]`. -/
noncomputable def caiFuSymmetricTernaryUnaryNamedRight
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) (b : P.K) :
    CaiFuNamedRightProjectiveUnary
      (caiFuBoundedCopyPresentation
        (caiFuSymmetricTernaryUnaryPresentation P table b) 4) b where
  label := ⟨1, by simp [caiFuBoundedCopyPresentation,
    caiFuSymmetricTernaryUnaryPresentation,
    caiFuBoundedCopyPalette, Presentation.withPalette]⟩
  arityEq := by
    simp [caiFuBoundedCopyPresentation,
      caiFuSymmetricTernaryUnaryPresentation,
      caiFuBoundedCopyPalette, Presentation.withPalette,
      booleanUnarySignature]
  scalar := 1
  scalar_ne_zero := one_ne_zero
  table := by
    intro state
    fin_cases state
    · simp [caiFuBoundedCopyPresentation,
        caiFuSymmetricTernaryUnaryPresentation,
        caiFuBoundedCopyPalette, booleanUnarySignature,
        unaryRatioVector, Presentation.withPalette]
      change (1 : P.K) = (1 : P.K) * 1
      simp
    · simp [caiFuBoundedCopyPresentation,
        caiFuSymmetricTernaryUnaryPresentation,
        caiFuBoundedCopyPalette, booleanUnarySignature,
        unaryRatioVector, Presentation.withPalette]
      change b = (1 : P.K) * b
      simp

/-- The first right source row is an actual all-negative ternary
boundary in the exact fixed bounded-copy palette. -/
theorem caiFuSymmetricTernaryUnary_namedTable_actual
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) (b : P.K) :
    table ∈ actualBoundaryValues
      (caiFuBoundedCopyPresentation
        (caiFuSymmetricTernaryUnaryPresentation P table b) 4).palette
      3 (fun _ => false) := by
  let Q := caiFuBoundedCopyPresentation
    (caiFuSymmetricTernaryUnaryPresentation P table b) 4
  have h := caiFuNamedRightSource_actualBoundaryValues
    Q 3
      (⟨0, by simp [Q, caiFuBoundedCopyPresentation,
        caiFuSymmetricTernaryUnaryPresentation,
        caiFuBoundedCopyPalette, Presentation.withPalette]⟩ : Fin Q.palette.right.length)
      (by simp [Q, caiFuBoundedCopyPresentation,
        caiFuSymmetricTernaryUnaryPresentation,
        caiFuBoundedCopyPalette, Presentation.withPalette])
  simpa [Q, caiFuBoundedCopyPresentation,
    caiFuSymmetricTernaryUnaryPresentation,
    caiFuBoundedCopyPalette, Presentation.withPalette] using h

/-- Reverse incidence is a paid one-query value-preserving map from
the fixed bounded-copy presentation to its exact right-language CSP. -/
noncomputable def caiFuBoundedCopyReverseFiniteQuery
    (P : Presentation 2) (maxArity : ℕ) :
    StructuredFiniteQuery
      (planeInputBitEncoding (caiFuBoundedCopyPresentation P maxArity))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget (caiFuBoundedCopyPresentation P maxArity))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)) :=
  ({ transformProgram :=
       caiFuBoundedCopyPlaneReverseSourceProgram P maxArity
     recoverProgram := projectSecond
       (planeInputBitEncoding (caiFuBoundedCopyPresentation P maxArity))
       (valueBitEncoding P)
     correct := fun input => by
       simp only [projectSecond_run,
         caiFuBoundedCopyPlaneReverseSourceProgram_run]
       exact (caiFuBoundedCopyPlaneReverseSource_value
         P maxArity input).symm } :
    ProgramRecovery
      (planeInputBitEncoding (caiFuBoundedCopyPresentation P maxArity))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget (caiFuBoundedCopyPresentation P maxArity))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right))).toStructuredFiniteQuery 0

/-- Switching from the literal two-row palette to the background
presentation leaves the same numeric CSP, rotation word and planar
certificate. -/
theorem caiFuSymmetricTernaryUnary_valid_iff
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) (b : P.K)
    (input : RawInstance × RawCode) :
    RawPlanarIncidenceValid
        (caiFuSymmetricTernaryUnaryPresentation P table b)
        (languageOfList
          (caiFuSymmetricTernaryUnaryPresentation P table b).palette.right)
        input ↔
      RawPlanarIncidenceValid P
        (caiFuTableUnaryLanguage P table b) input := by
  constructor
  · intro h
    exact ⟨h.wellFormed, h.rotationAccepted, h.codeMatches, h.planar⟩
  · intro h
    exact ⟨h.wellFormed, h.rotationAccepted, h.codeMatches, h.planar⟩

/-- Identity-byte conversion of the certified two-row planar source
back to the original exact presentation. -/
noncomputable def caiFuSymmetricTernaryUnaryReturnProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) (b : P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource
        (caiFuSymmetricTernaryUnaryPresentation P table b)
        (languageOfList
          (caiFuSymmetricTernaryUnaryPresentation P table b).palette.right))
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuTableUnaryLanguage P table b))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (caiFuSymmetricTernaryUnaryPresentation P table b)
        (languageOfList
          (caiFuSymmetricTernaryUnaryPresentation P table b).palette.right))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuTableUnaryLanguage P table b)) := by
  let bits := prodBitEncoding RawInstance.complexityBitEncoding
    rawCodeBitEncoding
  let raw := (Program.identity bits).restrictInput
    (predicate := RawPlanarIncidenceValid
      (caiFuSymmetricTernaryUnaryPresentation P table b)
      (languageOfList
        (caiFuSymmetricTernaryUnaryPresentation P table b).palette.right))
  exact raw.certifyOutput (by
    intro input
    exact (caiFuSymmetricTernaryUnary_valid_iff
      P table b input.val).mp input.property)

/-- The return program keeps the underlying instance. -/
@[simp] theorem caiFuSymmetricTernaryUnary_returnProgram_run_val
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) (b : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource
      (caiFuSymmetricTernaryUnaryPresentation P table b)
      (languageOfList
        (caiFuSymmetricTernaryUnaryPresentation P table b).palette.right)) :
    ((caiFuSymmetricTernaryUnaryReturnProgram P table b).run input).val =
      input.val := rfl

/-- The return program keeps the planar incidence CSP value. -/
theorem caiFuSymmetricTernaryUnary_returnProgram_value
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) (b : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource
      (caiFuSymmetricTernaryUnaryPresentation P table b)
      (languageOfList
        (caiFuSymmetricTernaryUnaryPresentation P table b).palette.right)) :
    fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuTableUnaryLanguage P table b)
        ((caiFuSymmetricTernaryUnaryReturnProgram P table b).run input) =
      fixedLanguageRawPlanarIncidenceCSPValue
        (caiFuSymmetricTernaryUnaryPresentation P table b)
        (languageOfList
          (caiFuSymmetricTernaryUnaryPresentation P table b).palette.right)
        input := rfl

/-- The finite-query reduction for the symmetric ternary table with a unary. -/
noncomputable def caiFuSymmetricTernaryUnaryReturnFiniteQuery
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) (b : P.K) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (caiFuSymmetricTernaryUnaryPresentation P table b)
        (languageOfList
          (caiFuSymmetricTernaryUnaryPresentation P table b).palette.right))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuTableUnaryLanguage P table b))
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue
        (caiFuSymmetricTernaryUnaryPresentation P table b)
        (languageOfList
          (caiFuSymmetricTernaryUnaryPresentation P table b).palette.right))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuTableUnaryLanguage P table b)) :=
  ({ transformProgram :=
       caiFuSymmetricTernaryUnaryReturnProgram P table b
     recoverProgram := projectSecond
       (fixedLanguageRawPlanarIncidenceSourceBitEncoding
         (caiFuSymmetricTernaryUnaryPresentation P table b)
         (languageOfList
           (caiFuSymmetricTernaryUnaryPresentation P table b).palette.right))
       (valueBitEncoding P)
     correct := fun input => by
       simp only [projectSecond_run]
       exact (caiFuSymmetricTernaryUnary_returnProgram_value
         P table b input).symm } :
    ProgramRecovery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (caiFuSymmetricTernaryUnaryPresentation P table b)
        (languageOfList
          (caiFuSymmetricTernaryUnaryPresentation P table b).palette.right))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuTableUnaryLanguage P table b))
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue
        (caiFuSymmetricTernaryUnaryPresentation P table b)
        (languageOfList
          (caiFuSymmetricTernaryUnaryPresentation P table b).palette.right))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuTableUnaryLanguage P table b))).toStructuredFiniteQuery 0

/-- The checked GW degree-three/four source reaches the exact
two-symbol encoded planar CSP language through a literal physical
ternary contraction and paid reverse incidence. -/
theorem caiFuSymmetricTernaryUnary_encodedHard
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (b : P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hb : b ≠ 0) (hfourth : b ^ 4 ≠ 1) :
    FixedLanguageRawPlanarIncidenceCSPTuringHard P
      (caiFuTableUnaryLanguage P table b) := by
  let Q := caiFuSymmetricTernaryUnaryPresentation P table b
  have hactual : table ∈ actualBoundaryValues
      (caiFuBoundedCopyPresentation Q 4).palette 3
        (fun _ => false) := by
    exact caiFuSymmetricTernaryUnary_namedTable_actual P table b
  let right : CaiFuNamedRightProjectiveUnary
      (caiFuBoundedCopyPresentation Q 4) b :=
    caiFuSymmetricTernaryUnaryNamedRight P table b
  have hnotQ : ¬ FixedLanguageProductType
      (caiFuBoundedCopyPresentation Q 4)
      (caiFuOneTableLanguage table) := by
    change ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)
    exact hnot
  obtain ⟨binary, scalar, power, hscalar, hbinary,
      hsymmetricBinary, hnotEasy⟩ :=
    caiFuBoundedCopy_symmetricSeed_actualBinary
      Q table b hsymmetric hb hfourth hnotQ hactual right
  let weightQ : Q.K := b
  let scalarQ : Q.K := scalar
  have hscalarQ : scalarQ ≠ 0 := hscalar
  let binaryQ : (Fin 2 → Fin 2) → Q.K := binary
  have hsymmetricQ : binaryQ ![0, 1] = binaryQ ![1, 0] :=
    hsymmetricBinary
  let x : Q.K := binaryQ ![0, 0]
  let y : Q.K := binaryQ ![0, 1]
  let z : Q.K := binaryQ ![1, 1]
  have hmatrix : binaryQ =
      (fun bits : Fin 2 → Fin 2 =>
        caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1)) := by
    funext bits
    have hbits : bits = ![bits 0, bits 1] := by
      funext port
      fin_cases port <;> rfl
    rw [hbits]
    generalize hfirst : bits 0 = first
    generalize hsecond : bits 1 = second
    fin_cases first <;> fin_cases second
    · simp [caiFuSymmetricBinaryMatrix, x]
    · simp [caiFuSymmetricBinaryMatrix, y]
    · simpa [caiFuSymmetricBinaryMatrix, y] using hsymmetricQ.symm
    · simp [caiFuSymmetricBinaryMatrix, z]
  have hactual16 :
      (fun bits : Fin 2 → Fin 2 =>
        scalarQ * caiFuSymmetricBinaryMatrix x y z
          (bits 0) (bits 1)) ∈
      actualBoundaryValues
        (caiFuBoundedCopyPresentation Q 16).palette
        2 (fun _ => false) := by
    have hwiden := caiFuActualBoundaryValues_widenCopyBound
      Q.palette.right (small := 4) (large := 16) (n := 2)
      (fun _ => false) (by decide) _ hbinary
    have hmul (bits : Fin 2 → Fin 2) :
        scalarQ * binaryQ bits = scalar * binary bits := by
      rfl
    change (fun bits : Fin 2 → Fin 2 =>
      scalarQ * caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1)) ∈
      actualBoundaryValues
        (caiFuBoundedCopyPalette Q.palette.right 16)
        2 (fun _ => false)
    have hwideQ : (fun bits : Fin 2 → Fin 2 =>
        scalarQ * binaryQ bits) ∈
      actualBoundaryValues
        (caiFuBoundedCopyPalette Q.palette.right 16)
        2 (fun _ => false) := by
      simpa only [hmul] using hwiden
    simpa only [hmatrix] using hwideQ
  let rightQ : CaiFuNamedRightProjectiveUnary Q weightQ :=
    right.fromBoundedCopy Q b
  have hseed : CaiFuGWBinaryDegree34EncodedHard
      (caiFuGWBinarySinglePresentation Q
        (caiFuBinaryDressedMatrix x y z weightQ power)) := by
    have hmodel := guo_williams_binary_plane_degree34_hard_seed Q
      x (y * weightQ ^ power.val)
        (z * weightQ ^ (2 * power.val)) hnotEasy
    exact CaiFuGWBinaryDegree34EncodedHard.of_model
      (caiFuGWBinarySinglePresentation Q
        (caiFuBinaryDressedMatrix x y z weightQ power)) hmodel
  let physical := caiFuGWBinaryDegree34BoundedActualFiniteQuery
    Q x y z weightQ rightQ power scalarQ hscalarQ hactual16
  let reverse := caiFuBoundedCopyReverseFiniteQuery Q 16
  intro problem
  obtain ⟨outer⟩ := hseed problem
  let toOriginal := caiFuSymmetricTernaryUnaryReturnFiniteQuery P table b
  let inner := toOriginal.comp (reverse.comp physical)
  exact ⟨outer.compOfOracleOutputSize inner []
    (fixedLanguageRawPlanarIncidence_valueBitEncoding_polynomialOutputSize
      P (caiFuTableUnaryLanguage P table b))⟩

/-- The arity-three seed consumed by Cai–Fu's checked Theorem
3.11(A) terminal is fully supplied by the physical degree-three/four
GW source and the two-symbol query above. -/
theorem caiFuSymmetricTernaryUnary_encodedHardSeed
    (P : Presentation 2) :
    CaiFuSymmetricTernaryUnaryHardnessAtEncodedSource P := by
  intro table b hsymmetric hnot hb hfourth
  exact caiFuSymmetricTernaryUnary_encodedHard
    P table b hsymmetric hnot hb hfourth

end SymPlGH.Bridge
