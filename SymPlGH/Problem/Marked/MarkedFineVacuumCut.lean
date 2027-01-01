module

public import SymPlGH.Problem.SupportedFineVacuum
public import SymPlGH.Problem.Marked.MarkedCheckerboardPacketEnds

/-!
# Read the fine vacuum as an endomorphism

Moving one neutral port through the cut keeps the graph and
the exact scalar. Real occupied charts read the same coefficient
as a matrix entry.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] {side : Bool}

local notation "Colour" => (Fin l ⊕ Fin r)
local notation "One" => (Fin 1 → Colour)
local notation "site" => (fun _ : Fin 1 => side)
local notation "word" => neutralChannelWord side
local notation "embed" => P.field.complexEmbedding

private theorem movedWord :
    operatorContour (Fin.elim0 : Fin 0 → Bool) word ∘
      (finAddFlip : Fin (1+1) ≃ Fin (1+1)).symm = operatorContour site site := by
  funext i
  fin_cases i <;> rfl

private def atCut (G : MarkedRectangularOperator R Fin.elim0 word 0 0) :
    MarkedRectangularOperator R site site 0 0 where
  gadget := movedWord ▸ G.gadget.rotateMarkedBoundary (a := 1) (b := 1)
  entry i := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [ResidueBoundaryGadget.castMarkedWord_current, ResidueBoundaryGadget.rotateMarkedBoundary_current]
    have h : (finAddFlip : Fin (1+1) ≃ Fin (1+1)).symm (Fin.castAdd 1 (0 : Fin 1).rev) =
        Fin.natAdd 0 (1 : Fin 2) := by decide
    rw [h,Pi.zero_apply,add_zero]
    simpa only [Pi.zero_apply,sub_zero,show word (1 : Fin 2) = side from rfl] using G.exit (1 : Fin 2)
  exit i := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [ResidueBoundaryGadget.castMarkedWord_current, ResidueBoundaryGadget.rotateMarkedBoundary_current]
    have h : (finAddFlip : Fin (1+1) ≃ Fin (1+1)).symm (Fin.natAdd 1 (0 : Fin 1)) =
        Fin.natAdd 0 (0 : Fin 2) := by decide
    rw [h,Pi.zero_apply,sub_zero]
    simpa only [Pi.zero_apply,sub_zero,show word (0 : Fin 2) = side from rfl] using G.exit (0 : Fin 2)

private theorem atCut_table (G : MarkedRectangularOperator R Fin.elim0 word 0 0) (x y : One) :
    (atCut G).table y x = G.table (Fin.append y x) Fin.elim0 := by
  change (movedWord ▸ G.gadget.rotateMarkedBoundary (a := 1) (b := 1) :
    ResidueBoundaryGadget R (operatorContour site site)).tensor (operatorContour x y) = _
  rw [ResidueBoundaryGadget.castMarkedWord_tensor, ResidueBoundaryGadget.rotateMarkedBoundary_tensor]
  change G.gadget.tensor ((operatorContour x y) ∘ (finAddFlip : Fin (1+1) ≃ Fin (1+1))) =
    G.gadget.tensor (operatorContour Fin.elim0 (Fin.append y x))
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A paid two-leg state in a real chart gives its paid matrix
on that very one-leg chart, with the same field scalar. -/
theorem ResiduePalette.currentCodeMapBank_fineStateToMatrix
    (J : Matrix One I ℂ) (real : ∀ x i, star (J x i) = J x i) {A : Matrix I I ℂ}
    (placed : (Matrix.of fun ab (_ : Unit) => entries A ab) ∈
      R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart (orderedProductChart J J)) :
    A ∈ R.currentCodeMapBank site site 0 0 J J := by
  obtain ⟨G,s,live,table⟩ := placed
  refine ⟨atCut G,s,live,?_⟩
  ext y x
  have read := congrArg (fun M : Matrix (Fin 2 → Colour) (Fin 0 → Colour) ℂ =>
    M (Fin.append y x) Fin.elim0) table
  change embed ((atCut G).table y x) = _
  rw [atCut_table]
  change embed (G.table (Fin.append y x) Fin.elim0) = _ at read
  rw [read]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_unique,emptyPacketChart,Matrix.of_apply,entries,star_one,mul_one,
    Fintype.sum_prod_type,real]
  congr 1
  conv_rhs =>
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ((J ⊗ₖ J) ((Fin.appendEquiv 1 1).symm (Fin.append y x)) (i,j)) * A i j =
    (J y i * A i j) * J x j
  change (J ⊗ₖ J) ((Fin.appendEquiv 1 1).symm ((Fin.appendEquiv 1 1) (y,x))) (i,j) * A i j = _
  rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
  ring

variable [DecidableEq I] [Nonempty I]

/-- The common projection selects the actual vacuum endomorphism
and its two-leg state on the same fine chart. -/
theorem SupportedAnchoredExpectation.exists_paidVacuum
    (J : Matrix One I ℂ) (iso : Jᴴ * J = 1) (real : ∀ x i, star (J x i) = J x i)
    {E : Matrix (I × I) (I × I) ℂ}
    (G : SupportedAnchoredExpectation (I := I) R word 0 (orderedProductChart J J) E)
    (D : SplitExpectationModel I E) (one : ∀ a, D.multiplicity a = 1)
    (code : D.commutantChannel ∈ R.currentCodeMapBank word word 0 0
      (orderedProductChart J J) (orderedProductChart J J))
    (uniform : (Matrix.of (fun _ _ => 1) : Matrix (I × I) Unit ℂ) ∈
      R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart (orderedProductChart J J)) :
    ∃ root : Fin D.blockCount,
      (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
      (Matrix.of fun ab (_ : Unit) => entries (D.codeAtom root) ab) ∈
        R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart (orderedProductChart J J) ∧
      D.codeAtom root ∈ R.currentCodeMapBank site site 0 0 J J := by
  obtain ⟨root,line,seed⟩ := G.exists_paidVacuumState
    (orderedProductChart_isometry J J iso iso) D one code emptyPacketChart uniform
  exact ⟨root,line,seed,R.currentCodeMapBank_fineStateToMatrix J real seed⟩

end SymPlGH.TwoSorted
