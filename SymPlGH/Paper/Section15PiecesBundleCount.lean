module

public import SymPlGH.Paper.Section15PiecesCentreUnit

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemmas 15.17(b) and 15.69: the first count over the labels of the bundle of the centre

The code of the centre at a cell (`zWordCode`, read as the code `KZ` of the opened new codes) lives on the host word,
whose base word carries the fine labels of both sides, `|S| |T|` many (`RNatCell.fineLabel_card`): the whole doubled
wire, over all pairs of a coarse class of rows and a coarse class of columns. So `KZ` is the bundle of the centre.

The sum `Σ_a |tr ς_a|²` over an orthonormal basis of the bundle does not depend on the orthonormal basis
(`sum_normSq_trace_unitary`): for every unitary change of coordinates `U` it is the sum over the coordinates of `KZ`.
In particular it holds for the orthonormal basis `(e_a)` of the labels of the bundle, where `ς_a` is the matrix by which
`e_a` acts on the leg when the centre acts through its own product, its unit acting as the identity
(`RNatCell.centreHead_ownProduct`).

* `RNatCell.pieces_b_bundle`: **Lemma 15.17(b)** and **Lemma 15.69**, the first count as printed: for every
  orthonormal basis of the bundle of the centre, `Σ_a |tr ς_a|² = d ct`, `ct = |Γ₀| |S| |T| / (d |Γ|)`; with the count
  `|S| |T|` of the fine labels of the base word and the action through the own product of the centre.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix

/-- **The sum of the squared traces over an orthonormal basis does not depend on the basis**: for matrices `A_z`
indexed by the coordinates and a unitary change of coordinates `U` (`U Uᴴ = 1`), the matrices
`B_t = Σ_z U(z, t) A_z` of the new basis vectors have `Σ_t |tr B_t|² = Σ_z |tr A_z|²`. -/
theorem sum_normSq_trace_unitary {H ι n : Type} [Fintype H] [DecidableEq H] [Fintype ι] [Fintype n]
    (A : H → Matrix n n ℂ) (U : Matrix H ι ℂ) (hU : U * Uᴴ = 1) :
    ∑ t, star (∑ z, U z t • A z).trace * (∑ z, U z t • A z).trace = ∑ z, star (A z).trace * (A z).trace := by
  have tr : ∀ t, (∑ z, U z t • A z).trace = ∑ z, U z t * (A z).trace := fun t => by
    rw [Matrix.trace_sum]; simp only [Matrix.trace_smul, smul_eq_mul]
  have hz : ∀ z z', ∑ t, star (U z t) * U z' t = if z = z' then 1 else 0 := fun z z' => by
    have e := congrFun (congrFun hU z') z
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at e
    rw [show (if z = z' then (1 : ℂ) else 0) = if z' = z then 1 else 0 from by
      by_cases h : z = z' <;> simp [h, eq_comm], ← e]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  calc ∑ t, star (∑ z, U z t • A z).trace * (∑ z, U z t • A z).trace
      = ∑ t, ∑ z, ∑ z', (star (A z).trace * (A z').trace) * (star (U z t) * U z' t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [tr, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [star_mul']; ring
    _ = ∑ z, ∑ z', (star (A z).trace * (A z').trace) * ∑ t, (star (U z t) * U z' t) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ z, star (A z).trace * (A z).trace := by
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [hz, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option quotPrecheck false

set_option hygiene false in
local notation "ZB" => centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)

variable (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option hygiene false in
local notation "DtS" => cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)

set_option hygiene false in
local notation "AH" => centreHeadAct (Dt := DtS) rfl (centreKappa Yc) (zWordCode Yc).eOf

set_option hygiene false in
local notation "KZ" => (openedNewCodes (DtS) L).family.code (Sum.inr RNatSort.centre)

set_option hygiene false in
local notation "GZ" => ((FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
  ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
  (FineCut.summandBalanced Yc.jFineCut)).cutAlg.G

open Classical in
set_option maxHeartbeats 4000000 in
/-- **Lemma 15.17(b) and Lemma 15.69, the first count over the labels of the bundle of the centre.** At the cut of a
cell, the code `KZ` of the centre lives on the host word, whose base word carries `|S| |T|` fine labels, those of all
pairs of coarse classes, so that it is the bundle of the centre. For every orthonormal basis `(e_t)` of the bundle,
in particular the orthonormal basis of its labels, given by a unitary change `U` of the coordinates of `KZ`, let
`ς_t = Σ_z U(z, t) A_z` be the matrix by which `e_t` acts on the leg on either fused letter `j`, the centre acting
through its own product so that its unit acts as the identity. Then
`Σ_t |tr ς_t|² = d ct` with `ct = |Γ₀| |S| |T| / (d |Γ|)`. On the leg `V = L_1` the label acts by the transpose `ς_tᵀ` of its matrix on the
dual leg `l(L, −1)` (the fused letter `0`), with the same trace, and the count holds there as printed. -/
theorem pieces_b_bundle_core (L : CrossLaws (DtS)) (a : Fin (ZB).r) :
    (∀ (ι : Type) [Fintype ι] (U : Matrix (KZ).H ι ℂ), U * Uᴴ = 1 → ∀ j : Fin 2,
      ∑ t, star (∑ z, U z t • Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace *
        (∑ z, U z t • Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace =
          (Yc.hostDB : ℂ) * (((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
            ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
            ((Yc.hostDB : ℂ) * (Fintype.card (GZ) : ℂ)))) ∧
    (∀ (ι : Type) [Fintype ι] (U : Matrix (KZ).H ι ℂ), U * Uᴴ = 1 →
      ∑ t, star ((∑ z, U z t • Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z)ᵀ).trace *
        ((∑ z, U z t • Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z)ᵀ).trace =
          (Yc.hostDB : ℂ) * (((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
            ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
            ((Yc.hostDB : ℂ) * (Fintype.card (GZ) : ℂ)))) ∧
    type_of% @SymPlGH.Evaluation.Odd.Record.RNatCell.fineLabel_card ∧
    type_of% @centreHead_ownProduct := by
  have main : ∀ (ι : Type) [Fintype ι] (U : Matrix (KZ).H ι ℂ), U * Uᴴ = 1 → ∀ j : Fin 2,
      ∑ t, star (∑ z, U z t • Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace *
        (∑ z, U z t • Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace =
          (Yc.hostDB : ℂ) * (((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
            ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
            ((Yc.hostDB : ℂ) * (Fintype.card (GZ) : ℂ))) := by
    intro ι _ U hU j
    rw [sum_normSq_trace_unitary _ U hU]
    exact (pieces_b_grades Yc hper Hg Hz comp kc Dd L a).2.2.2.2.2 j
  refine ⟨main, fun ι _ U hU => ?_, @SymPlGH.Evaluation.Odd.Record.RNatCell.fineLabel_card,
    @centreHead_ownProduct⟩
  exact (Finset.sum_congr rfl fun t _ => by rw [Matrix.trace_transpose]).trans (main ι U hU 0)

end RNatCell

end SymPlGH.Paper.Section15
