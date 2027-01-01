module

public import SymPlGH.Problem.NormalizedCrossPublicComparison
public import SymPlGH.Problem.Source.SourceDomainAliasBatch
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import SymPlGH.Problem.Native.NativeSchurPayment
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import SymPlGH.Problem.Source.SourceDomainWordExpansionBatch

/-!
# Multiplying the interaction by a placed cross table

The two-sorted graph writer orders every occurrence from the left
shore to the right. A table paid in that orientation suffices for
the symmetric block, whose public query compiler uses both sorted
orientations of each connected component.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation PlanarHom.FiniteLanguageAliases
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical Matrix

def ForwardPolicy (_ : Fin 1) (s t : Fin 2) : Prop := s = 0 ∧ t = 1

theorem markedMixedCode_forward (input : PlaneInput) :
    EncodedGraph ForwardPolicy emptyPolicies input.markedMixedCode := by
  apply encodedInput_encode_withDomains (g := input.toOrdinaryInput.val.toPlanarHomMixedCode)
    (δ := input.declaredTag)
    (hg := input.toOrdinaryInput.val.toPlanarHomMixedCode_valid
      (Classical.choose input.toOrdinaryInput.property))
  · constructor
    · intro edge inside
      obtain ⟨ends,member,rfl⟩ := List.mem_map.mp inside
      change ends ∈ input.val.edges.map (fun e => (e.1,input.val.leftVertices + e.2)) at member
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp member
      obtain ⟨rank,rfl⟩ := List.mem_iff_get.mp he
      have wellFormed := (Classical.choose input.property) rank
      let a : Fin input.val.leftVertices := ⟨(input.val.edges.get rank).1,wellFormed.1⟩
      let b : Fin input.val.rightVertices := ⟨(input.val.edges.get rank).2,wellFormed.2⟩
      change input.declaredTag (Fin.castAdd input.val.rightVertices a) = 0 ∧
        input.declaredTag (Fin.natAdd input.val.leftVertices b) = 1
      simp [PlaneInput.declaredTag,GraphCode.vertexSide]
    · intro u impossible
      cases impossible
  · exact input.toOrdinaryInput.to_planar_hom_mixed_planar_valid.2

abbrev ForwardInput := {g : MixedCode // EncodedGraph ForwardPolicy emptyPolicies g}
abbrev ForwardBits : SymPlGH.BitEncoding ForwardInput :=
  SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph ForwardPolicy emptyPolicies)

def bareToForwardProgram : Program PlaneInput ForwardInput publicInputBits ForwardBits :=
  Program.ofPolytime _ _ (fun g => ⟨g.markedMixedCode,markedMixedCode_forward g⟩)
    (PolytimeComputable.transport_encoding id _ (fun _ => rfl) (fun _ => rfl)
      bareToCrossTypedProgram.polytime)

abbrev ValueBits_paidOrderedCrossProduct (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation
abbrev FieldBits_paidOrderedCrossProduct (F : ExactFieldPresentation) := (numberFieldEncoding F.planarHomBasis).toFinEncoding

set_option backward.isDefEq.respectTransparency false in
/-- Use a fixed word of placed left-to-right labels for each edge
of a public symmetric cross block. -/
def orderedCrossWordToPublicFiniteQuery
    {Q W : Type} {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}
    {l r b : ℕ} (F : ExactFieldPresentation) (block : Fin l → Fin r → F.K)
    (tables : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) F.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (word : List (Fin b))
    (placed : ∀ label ∈ word, B label 0 1)
    (read : ∀ i j,
      wordMatrices (fun _ : Fin 1 => word) tables 0 (Fin.castAdd r i) (Fin.natAdd l j) = block i j)
    (access : DomainProductQuery F.planarHomBasis tables (fun i : Fin 0 => i.elim0)
      (fun _ => 1) (crossDomains l r) B emptyPolicies qbits wbits oracle) :
    StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding qbits
      (ValueBits_paidOrderedCrossProduct F) wbits
      (SymPlGH.GHStatement.value (unmarkedPresentation F block).symmetricBlockPresentation) oracle := by
  let P := unmarkedPresentation F block
  let labels (_ : Fin 1) := word
  let U : Fin 0 → Fin (l+r) → F.K := Fin.elim0
  let Dom := crossDomains l r
  have policy (label : Fin 1) (x y : Fin 2) (h : ForwardPolicy label x y) :
      ∀ entry ∈ labels label, B entry x y := by
    rcases h with ⟨rfl,rfl⟩
    exact placed
  let expand := domainBinaryWordExpansionStructuredFiniteQuery F.planarHomBasis labels tables U
    (fun _ => 1) Dom ForwardPolicy B emptyPolicies policy
  have matrixRead (label : Fin 1) (s t : Fin 2) (place : ForwardPolicy label s t)
      (a : Fin (l+r)) (ha : a ∈ Dom s) (b : Fin (l+r)) (hb : b ∈ Dom t) :
      wordMatrices labels tables label a b = P.symmetricBlockPresentation.interaction.table a b := by
    rcases place with ⟨rfl,rfl⟩
    obtain ⟨a,rfl⟩ := (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r)).surjective a
    obtain ⟨b,rfl⟩ := (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r)).surjective b
    rcases a with a | a <;> rcases b with b | b
    · change (Fin.castAdd r b : Fin (l+r)) ∈ Dom 1 at hb
      simp [Dom,crossDomains,PlanarHom.FixedRealRootRestrictions.Bipartite.domains] at hb
    · change wordMatrices labels tables label (Fin.castAdd r a) (Fin.natAdd l b) =
        symmetricBlock P.block (Fin.castAdd r a) (Fin.natAdd l b)
      rw [show label = 0 from Subsingleton.elim _ _, symmetricBlock_left_right]
      exact read a b
    · change (Fin.natAdd l a : Fin (l+r)) ∈ Dom 0 at ha
      simp [Dom,crossDomains,PlanarHom.FixedRealRootRestrictions.Bipartite.domains] at ha
    · change (Fin.natAdd l a : Fin (l+r)) ∈ Dom 0 at ha
      simp [Dom,crossDomains,PlanarHom.FixedRealRootRestrictions.Bipartite.domains] at ha
  let toForward := ProgramRecovery.ofParsimonious (FieldBits_paidOrderedCrossProduct F)
    (source := bareValue P)
    (target := fun g : ForwardInput =>
      totalEvaluation (wordMatrices labels tables) (extendedUnaries U Dom) (fun _ => 1) g.val)
    ⟨bareToForwardProgram,fun input => by
      change totalEvaluation (wordMatrices labels tables) (extendedUnaries U Dom) (fun _ => 1)
        input.markedMixedCode = bareValue P input
      rw [PlanarHom.TypedGadgetAppend.totalEvaluation_congr_on_domains F.planarHomBasis
        (wordMatrices labels tables) (fun _ => P.symmetricBlockPresentation.interaction.table)
        U (fun _ => 1) Dom ForwardPolicy emptyPolicies matrixRead
        input.markedMixedCode (markedMixedCode_forward input)]
      have read := markedMixedValue_eq_bareValue P input
      rw [← read]
      exact totalEvaluation_valid _ _ _ _ input.markedMixedCode_valid⟩
  let reduction := access.comp (expand.comp (toForward.toStructuredFiniteQuery 0))
  exact (reduction.recodeValues (ghFieldAnswerToPublic F) (Program.identity wbits)
    (ghFieldAnswerToPublic_run F) (fun _ => rfl)).comp (publicBlockReverseFiniteQuery P)

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

local notation "Dom" => crossDomains l r

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
