module

public import SymPlGH.Problem.Paid.PaidDressedGramCoefficient
public import SymPlGH.Problem.ConstantDomainSupportClass
public import SymPlGH.Problem.Native.NativeColumnForwardInput
public import SymPlGH.Problem.TwoSorted.TwoSortedBareHardness
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import PlanarHom.IncidencePartition

/-!
# A paid Gram component as a two-sorted public block

Both roles choose from the same physical component. The mixed code
retains the direction of each occurrence, so a Hermitian table
needs no symmetry assumption.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation Qbar toPlanarHomGraph)
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.MixedRootedClass
open SymPlGH.TwoSorted.NativeColumnCoupon (forwardCode forwardCode_plane forwardCodeProgram forwardCodeIncidence)
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical BigOperators Matrix

variable {q : ℕ}

abbrev OrderedInput := {g : MixedCode // g.PlanarValid 1 0}
abbrev orderedInputBits := SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0)

abbrev PaidGramComponentPublic.fieldBits (F : ExactFieldPresentation) := (numberFieldEncoding F.planarHomBasis).toFinEncoding
open PaidGramComponentPublic

/-- Allow every vertex to use the shared colour set. The directed
input writer has already put the first role at the source of each
occurrence. Its isolated vertices have the same choices as before. -/
theorem forwardCode_orderedSquareValue_eq (P : Presentation q q) (input : PlaneInput) :
    totalEvaluation (fun _ : Fin 1 => Matrix.of P.block) Fin.elim0 (fun _ => 1) (forwardCode input) =
      bareValue P input := by
  let g := forwardCode input
  let valid := (forwardCode_plane input).1
  let rename := forwardCodeIncidence input
  change totalEvaluation (fun _ : Fin 1 => Matrix.of P.block) Fin.elim0 (fun _ => 1) g = _
  rw [totalEvaluation_valid _ _ _ _ valid, evaluate_homogeneous, rename.partition]
  unfold MultiGraph.partition MultiGraph.assignmentWeight bareValue
  simp only [Finset.prod_const_one, one_mul]
  let combine :=
    Equiv.sumArrowEquivProdArrow (Fin input.val.leftVertices) (Fin input.val.rightVertices) (Fin q)
  let terms (a : (Fin input.val.leftVertices ⊕ Fin input.val.rightVertices) → Fin q) :=
    ∏ e : Fin input.val.edges.length, P.block
      (a (.inl ⟨(input.val.edges.get e).1, (Classical.choose input.property e).1⟩))
      (a (.inr ⟨(input.val.edges.get e).2, (Classical.choose input.property e).2⟩))
  calc
    _ = ∑ a, terms a := Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ])
      (fun _ _ => rfl)
    _ = _ := (combine.symm.sum_comp terms).symm.trans (by rw [Fintype.sum_prod_type]; rfl)

/-- A bare square block in the common exact field needs one ordered
mixed query, with no domain-field records. -/
def orderedSquareBareFiniteQuery (P : Presentation q q) :
    StructuredFiniteQuery publicInputBits orderedInputBits
      (fieldBits P.field) (fieldBits P.field) (bareValue P)
      (fun g : OrderedInput => totalEvaluation (fun _ : Fin 1 => Matrix.of P.block) Fin.elim0
        (fun _ => 1) g.val) := by
  let writer := (forwardCodeProgram.certifyOutput forwardCode_plane)
  let query : ProgramRecovery publicInputBits orderedInputBits (fieldBits P.field) (fieldBits P.field)
      (bareValue P)
      (fun g : OrderedInput => totalEvaluation (fun _ : Fin 1 => Matrix.of P.block) Fin.elim0
        (fun _ => 1) g.val) :=
    { transformProgram := writer
      recoverProgram := projectSecond publicInputBits (fieldBits P.field)
      correct := forwardCode_orderedSquareValue_eq P }
  exact query.toStructuredFiniteQuery 0

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- The Gram on a support component is a paid square rectangular
block. The costed query reads the literal field values at its two
roles and works on arbitrary public inputs. -/
theorem exists_paidDressedGramComponentPublic
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (side : Bool) {I : Type} [Fintype I]
    (component : Dom (crossCapRoot side) → I) (selected : I)
    (support : ∀ x y, D.dressedGramOn N side x y ≠ 0 ↔ component x = component y)
    (colour : Fin q ≃ {x : Dom (crossCapRoot side) // component x = selected}) :
    ∃ (P : Presentation q q),
      (∀ x y, P.field.intoQbar (P.block x y) = D.dressedGramOn N side (colour x).val (colour y).val) ∧
      Nonempty (SymPlGH.GHStatement.PublicFiniteQuery
        P.symmetricBlockPresentation D.originalPresentation.symmetricBlockPresentation) := by
  let tag := crossCapRoot side
  obtain ⟨E,_,b,M,B,_,_,gL,gR,_,_,_,_,lTag,rTag,_,lRead,rRead,⟨available⟩⟩ :=
    D.exists_paidDressedCrossGram N relations
  let source := cond side gR gL
  have placed : B source tag tag := by cases side <;> assumption
  have read (x y : Dom tag) : E.intoQbar (M source x.val y.val) = D.dressedGramOn N side x y := by
    cases side
    · exact lRead x y
    · exact rRead x y
  let Y (_ : Fin 1) : Matrix (Dom tag) (Dom tag) E.K := fun x y => M source x.val y.val
  have live (x y : Dom tag) : Y 0 x y ≠ 0 ↔ component x = component y := by
    rw [← map_ne_zero E.intoQbar]
    change E.intoQbar (M source x.val y.val) ≠ 0 ↔ _
    rw [read]
    exact support x y
  have preserves (j : Fin 1) (x y : Dom tag) (off : component x ≠ component y) : Y j x y = 0 := by
    exact not_ne_iff.mp (fun nz => off ((live x y).mp nz))
  have singleton (x : Dom tag) : Nat.card {i : Dom tag // id i = x} = 1 := by
    let _ : Unique {i : Dom tag // id i = x} := ⟨⟨x,rfl⟩, fun i => Subtype.ext i.property⟩
    exact Nat.card_unique
  let restrict := constantDomainSupportClassStructuredFiniteQuery E.planarHomBasis
    M (fun j : Fin 0 => j.elim0) Dom B emptyPolicies (fun _ : Fin 1 => source) tag
    (fun _ => placed) id 1 one_pos singleton Y (fun _ _ _ => rfl) component selected preserves 0 live
  let A : Matrix {x : Dom tag // component x = selected} {x : Dom tag // component x = selected} E.K :=
    supportComponentTables Y component selected 0
  let P := unmarkedPresentation E (fun x y => A (colour x) (colour y))
  let rename := PlanarHom.ActualTwins.reindexStructuredFiniteQuery E.planarHomBasis A (fun _ => 1) colour
  refine ⟨P, fun x y => read (colour x).val (colour y).val, ?_⟩
  have labels : (fun _ : Fin 1 => A) = supportComponentTables Y component selected := rfl
  have query : SymPlGH.GHStatement.PublicFiniteQuery
      P.symmetricBlockPresentation D.originalPresentation.symmetricBlockPresentation := by
    rw [← labels] at restrict
    exact available.comp (restrict.comp (rename.comp
      ((orderedSquareBareFiniteQuery P).comp (publicBlockToBareFieldFiniteQuery P))))
  exact ⟨query⟩

/-- If the original presentation is not Turing hard, the dressed Gram matrix restricted to one
    support component is the block of a presentation that is not Turing hard. -/
theorem exists_nonhard_dressedGramComponent
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (side : Bool) {I : Type} [Fintype I]
    (component : Dom (crossCapRoot side) → I) (selected : I)
    (support : ∀ x y, D.dressedGramOn N side x y ≠ 0 ↔ component x = component y)
    (colour : Fin q ≃ {x : Dom (crossCapRoot side) // component x = selected})
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    ∃ (P : Presentation q q),
      (∀ x y, P.field.intoQbar (P.block x y) = D.dressedGramOn N side (colour x).val (colour y).val) ∧
      ¬ SymPlGH.GHStatement.IsTuringHard P.symmetricBlockPresentation := by
  obtain ⟨P,read,⟨query⟩⟩ := D.exists_paidDressedGramComponentPublic N relations side
    component selected support colour
  exact ⟨P,read,SymPlGH.GHStatement.notTuringHard_of_publicFiniteQuery P.symmetricBlockPresentation
    D.originalPresentation.symmetricBlockPresentation query notHard⟩

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
