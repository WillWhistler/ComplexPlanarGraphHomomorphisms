module

public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15StepsBothSidesJunction

/-!
# Section 15.11, Lemma 15.42 (8a): the contraction at the place, for both orders of the two letters

For nonempty strings `S`, `S'` of legs and a place `c`, the map `ε_{S,S'}` from `(S Vᵛ)^c ⊗ (V S')^c` to `(S S')^c`
applies the cap of the leg to the two letters `Vᵛ V` in the middle (`capConcatTo`), and the map `ε'_{S,S'}` from
`(S V)^c ⊗ (Vᵛ S')^c` to `(S S')^c` applies the cap `e_x ⊗ ē_y ↦ [x = y]` to the two letters `V Vᵛ` in the middle;
in both the junction of the two strings lies at the place. Both commute with the passages of the fine classes of rows
and of columns of Lemma 15.39.

The map `ε'_{S,S'}` is the uncut cap of the two middle letters of `(S V Vᵛ S')^c` (Lemma 15.52) after the
concatenation of `(S V)^c` and `(Vᵛ S')^c`, which is the part of `(S V Vᵛ S')^c` cut by the place at the junction
(Lemma 15.38, a junction at the place); both commute with the passages.

* `capConcatVV`: the map `ε'_{S,S'}`;
* `CapConcatVVPasses`: `ε'_{S,S'}` commutes with a family of passages for all nonempty `S`, `S'`;
* `capConcatVV_passes`: `ε'` commutes with passages that pass the junctions at the place and the uncut caps;
* `Corner.contractionAtPlace`: **Lemma 15.42**, `ε` and `ε'` at every place, for the fine classes of both sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

theorem append_capVV_junction (S S' : List Bool) :
    (S ++ [true]) ++ (false :: S') = S ++ ([true, !true] ++ S') := by
  simp

/-- **The contraction at the place in the order `V`, `Vᵛ`** `ε'_{S,S'} : (S V)^c ⊗ (Vᵛ S')^c → (S S')^c`
(Lemma 15.42): the two strings concatenated, the cap `e_x ⊗ ē_y ↦ [x = y]` of the leg on the two letters `V Vᵛ` in the
middle, cut to the place on the inputs and on the output. -/
def capConcatVV (S S' : List Bool) :
    Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (S ++ S'))
      ((CodeFamily.Tup (shoreFamily M) sort × strType q (S ++ [true])) ×
        (CodeFamily.Tup (shoreFamily M) sort × strType q (false :: S'))) ℂ :=
  returning (shoreKindCharts M) sort pc (S ++ S') * uncutCap M sort S S' true *
    strConcatTo (shoreKindCharts M) sort (S ++ [true]) (false :: S') (S ++ ([true, !true] ++ S'))
      (append_capVV_junction S S') *
    (returning (shoreKindCharts M) sort pc (S ++ [true]) ⊗ₖ returning (shoreKindCharts M) sort pc (false :: S'))

/-- **(8a) in the order `V`, `Vᵛ`, for a family of passages**: for all nonempty strings `S`, `S'`, the contraction
`ε'_{S,S'}` commutes with the passages, `c_{S S'} (1 ⊗ ε') = (ε' ⊗ 1) c_{S V, Vᵛ S'}`. -/
def CapConcatVVPasses {Dw : Type} [Fintype Dw] [DecidableEq Dw]
    (c : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q T) × Dw)
      (Dw × (CodeFamily.Tup (shoreFamily M) sort × strType q T)) ℂ) : Prop :=
  ∀ (S S' : List Bool), S ≠ [] → S' ≠ [] →
    PassesHostMap (c (S ++ [true])) (c (false :: S')) (c (S ++ S')) (capConcatVV M sort pc S S')

variable {d : FineCodeData M.X charts.right charts.left}
  (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)

/-- The concatenation of two strings cut by the place, onto any string equal to their concatenation, commutes with
the passages once the passages pass the junctions at the place. -/
theorem junctionTo_commutes (hJ : PassesJunctionsAtPlace M sort pc FPc) (b : Bool) (T T' U : List Bool)
    (h : T ++ T' = U) :
    CommutesPass (successiveCarrierPassage (finePassOf (FPc T) b) (finePassOf (FPc T') b)) (finePassOf (FPc U) b)
      (strConcatTo (shoreKindCharts M) sort T T' U h *
        (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T')) := by
  subst h
  exact hJ b T T'

/-- The concatenation of two strings cut by an idempotent place lands in the string returning to it, onto any string
equal to their concatenation. -/
theorem returning_junctionTo (hp : (shoreFamily M).frameProd sort pc pc = pc) (T T' U : List Bool)
    (h : T ++ T' = U) :
    returning (shoreKindCharts M) sort pc U * (strConcatTo (shoreKindCharts M) sort T T' U h *
        (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T')) =
      strConcatTo (shoreKindCharts M) sort T T' U h *
        (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T') := by
  subst h
  exact Corner.returning_junctionCut_idem M sort hp T T'

/-- `ε'_{S,S'}` is the uncut cap of the two middle letters of `(S V Vᵛ S')^c` after the concatenation cut by the
place at the junction. -/
theorem capConcatVV_eq (hp : (shoreFamily M).frameProd sort pc pc = pc) (S S' : List Bool) :
    capConcatVV M sort pc S S' = uncutCapAt M sort pc S S' true *
      (strConcatTo (shoreKindCharts M) sort (S ++ [true]) (false :: S') (S ++ ([true, !true] ++ S'))
          (append_capVV_junction S S') *
        (returning (shoreKindCharts M) sort pc (S ++ [true]) ⊗ₖ returning (shoreKindCharts M) sort pc (false :: S'))) := by
  have e := returning_junctionTo M sort pc hp (S ++ [true]) (false :: S') (S ++ ([true, !true] ++ S'))
    (append_capVV_junction S S')
  unfold uncutCapAt capConcatVV
  rw [Matrix.mul_assoc _ (returning (shoreKindCharts M) sort pc (S ++ ([true, !true] ++ S'))), e]
  simp only [Matrix.mul_assoc]

/-- **(8a) in the order `V`, `Vᵛ`, from the junctions and the uncut caps**: if the passages of the side `b` pass the
junctions at an idempotent place and the uncut caps of the two letters `V Vᵛ` commute with them, then `ε'` commutes
with them. -/
theorem capConcatVV_passes (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hJ : PassesJunctionsAtPlace M sort pc FPc) (b : Bool)
    (hcap : ∀ (S S' : List Bool), S ≠ [] → S' ≠ [] →
      CommutesPass (finePassOf (FPc (S ++ ([true, !true] ++ S'))) b) (finePassOf (FPc (S ++ S')) b)
        (uncutCapAt M sort pc S S' true)) :
    CapConcatVVPasses M sort pc (fun T => finePassOf (FPc T) b) := by
  intro S S' hS hS'
  rw [passesHostMap_iff_commutesPass, capConcatVV_eq M sort pc hp]
  exact (junctionTo_commutes M sort pc FPc hJ b (S ++ [true]) (false :: S') (S ++ ([true, !true] ++ S'))
    (append_capVV_junction S S')).passComp (hcap S S' hS hS')

end Generic

section Concrete

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

include xfer roots conj keep positive d in
/-- **Lemma 15.42 (8a) Contraction at the place.** For nonempty strings `S`, `S'` of legs and a place `c`, the map
`ε_{S,S'}` from `(S Vᵛ)^c ⊗ (V S')^c` to `(S S')^c` that applies the cap of the leg to the two letters in the middle,
whose junction lies at the place, commutes with the passages of the fine classes of both sides (rows `b = false`,
columns `b = true`) of Lemma 15.39; so does the map `ε'_{S,S'}` for the two letters in the order `V`, `Vᵛ`. -/
theorem contractionAtPlace {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (b : Bool) :
    CapConcatPasses M (shoreKindCharts M) sort pc
        (fun T => finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc T) b) ∧
      CapConcatVVPasses M sort pc
        (fun T => finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc T) b) := by
  have hp := (isPlace_letterFacts M sort pc hpc).1
  have hJ := bothSides_passesJunctionsAtPlace M xfer roots conj keep positive d sort hpc
  refine ⟨?_, capConcatVV_passes M sort pc _ hp hJ b ?_⟩
  · cases b
    · exact rowsPass_capConcat_place M xfer roots conj keep positive d
        (transfer_finitePowerRays M xfer roots conj keep positive 0 0) sort hpc
    · exact colsPass_capConcat_place M xfer roots conj keep positive d sort hpc
  · intro S₁ S₂ h₁ h₂
    cases b
    · exact capsUncutRows_of_strip M xfer roots conj keep positive d sort hpc
        (stripPass_capStr_commutes M xfer roots conj keep positive) S₁ S₂ h₁ h₂ true
    · exact capsUncutCols_of_strip M xfer roots conj keep positive d sort hpc
        (stripPassC_capStr_commutes M xfer roots conj keep positive) S₁ S₂ h₁ h₂ true

end Corner

end Concrete

end SymPlGH.Paper.Section15Steps
