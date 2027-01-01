module

public import SymPlGH.Problem.GeneratedEntryProductMaps
public import SymPlGH.Problem.Source.SourceDomainBinaryProductBatch
public import SymPlGH.Problem.TwoSorted.TwoSortedTypedPublicFiniteQuery

/-!
# Paying for phase and Laurent binary labels

The torsion phase and every fixed Laurent substitution are
characters of the same generated entry group. Each can be appended
to a typed language containing the original block, with all other
labels and placement policies retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH
open SymPlGH.Problem
open SymPlGH.Reduction.Exact

variable {l r : ℕ}

/-- A group character on the symmetric block is the extension by
zero of its rectangular cross table. -/
theorem groupMappedInteraction_crossTable (P : Presentation l r)
    (hzero : ∀ x y, P.block x y ≠ 0)
    (χ : ghBinaryValueGroup P.symmetricBlockPresentation →* P.field.Kˣ) :
    (groupMappedInteraction P.symmetricBlockPresentation χ).table =
      symmetricBlock (fun x y => (χ (crossEntryGroup P hzero x y)).val) := by
  let Q := P.symmetricBlockPresentation
  let W := groupMappedInteraction Q χ
  let N (x : Fin l) (y : Fin r) := (χ (crossEntryGroup P hzero x y)).val
  change W.table = symmetricBlock N
  have cross (x : Fin l) (y : Fin r) :
      W.table (Fin.castAdd r x) (Fin.natAdd l y) = N x y :=
    groupMappedInteraction_value_of_ne Q χ _ _ (crossEntry_nonzero P hzero x y)
  funext i j
  refine Fin.addCases ?_ ?_ i <;> clear i
  · intro x
    refine Fin.addCases ?_ ?_ j
    · intro y
      rw [symmetricBlock_left_left]
      exact (groupMappedInteraction_zero_iff Q χ _ _).mpr (symmetricBlock_left_left P.block x y)
    · intro y
      rw [symmetricBlock_left_right]
      exact cross x y
  · intro x
    refine Fin.addCases ?_ ?_ j
    · intro y
      rw [symmetricBlock_right_left, W.symmetric]
      exact cross y x
    · intro y
      rw [symmetricBlock_right_right]
      exact (groupMappedInteraction_zero_iff Q χ _ _).mpr (symmetricBlock_right_right P.block x y)

/-- Retain the original mixed language and append a character of
the entries of its distinguished original binary label. -/
def groupMappedBinaryAppendStructuredFiniteQuery
    {q b u dt : ℕ} (Q : SymPlGH.GHStatement.Presentation q)
    (M : Fin b → Matrix (Fin q) (Fin q) Q.field.K)
    (U : Fin u → Fin q → Q.field.K) (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (hOld : M old = Q.interaction.table)
    (χ : ghBinaryValueGroup Q →* Q.field.Kˣ) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding Q.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding Q.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M (groupMappedInteraction Q χ).table)
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) :=
  domainBinaryAppendProductStructuredFiniteQuery Q.field.planarHomBasis M U (fun _ => 1)
    D B T (B old) (groupMappedInteraction Q χ).table old (fun _ _ hp => hp)
    (fun i j => by rw [hOld, groupMappedInteraction_zero_iff]; exact id)
    (by simpa only [hOld] using groupMappedInteraction_hasProductMaps Q χ)

variable (P : Presentation l r) (hzero : ∀ x y, P.block x y ≠ 0)
variable {J : Type} [Fintype J] (data : CrossGeneratorData P J)

/-- Evaluation of an exponent vector at fixed field units. -/
def laurentValue {K : Type} [Field K] (z : J → Kˣ) (v : J → Multiplicative ℤ) : K :=
  ∏ j : J, (z j : K) ^ (v j).toAdd

/-- The phase-free Laurent cross table, with the original support. -/
def crossLaurentInteraction (z : J → P.field.Kˣ) : Matrix (Fin (l + r)) (Fin (l + r)) P.field.K :=
  symmetricBlock (fun x y => laurentValue z (data.exponent (crossEntryGroup P hzero x y)))

/-- A labeled phase block is paid by its original block, even when
other binary and unary labels remain in the query language. -/
def crossPhaseAppendStructuredFiniteQuery
    {b u dt : ℕ} (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K)
    (U : Fin u → Fin (l + r) → P.field.K) (D : Fin dt → Set (Fin (l + r)))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (hOld : M old = P.symmetricBlockPresentation.interaction.table) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M (symmetricBlock (crossGeneratorPhase P hzero data)))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  have reduction := groupMappedBinaryAppendStructuredFiniteQuery P.symmetricBlockPresentation
    M U D B T old hOld data.phase
  rw [groupMappedInteraction_crossTable P hzero data.phase] at reduction
  exact reduction

/-- A fixed Laurent substitution gives a binary label with the same
placement policy as the original block. -/
def crossLaurentAppendStructuredFiniteQuery
    {b u dt : ℕ} (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K)
    (U : Fin u → Fin (l + r) → P.field.K) (D : Fin dt → Set (Fin (l + r)))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (hOld : M old = P.symmetricBlockPresentation.interaction.table)
    (z : J → P.field.Kˣ) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M (crossLaurentInteraction P hzero data z))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let χ := phaseExponentReplacementHom (1 : ghBinaryValueGroup P.symmetricBlockPresentation
    →* P.field.Kˣ) data.exponent z
  have reduction := groupMappedBinaryAppendStructuredFiniteQuery P.symmetricBlockPresentation
    M U D B T old hOld χ
  have evaluation (x : Fin l) (y : Fin r) :
      (χ (crossEntryGroup P hzero x y)).val =
        laurentValue z (data.exponent (crossEntryGroup P hzero x y)) := by
    simp [χ, phaseExponentReplacementHom_val, laurentValue]
  rw [groupMappedInteraction_crossTable P hzero χ] at reduction
  have same : (fun x y => (χ (crossEntryGroup P hzero x y)).val) =
      fun x y => laurentValue z (data.exponent (crossEntryGroup P hzero x y)) :=
    funext (fun x => funext (evaluation x))
  rw [same] at reduction
  exact reduction

end SymPlGH.TwoSorted
