module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadAll
public import SymPlGH.Evaluation.Odd.Fine.PairReadOld
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# Old naturality of the reading at every point pair of the cell (Lemma 15.17)

Lemma 15.17, Lemma 13.19 (a bimodule map of the opening
is natural for the passages of the codes), Theorem 15.11 (the crossings of the two outer codes
of different sorts are the literal exchange).

The reading of an actual map at the last two slots of the cell is natural for the passage of every outer code through
the lines of the last two slots followed by the base word (`cellLastRead_oldNatural`, from `Fine.PairReads.oldNatural`
on the full frame of the opening, with the literal mixed crossings `outer_cross_block`). On the pairs of outer points
these blocks are the blocks of the passage of the outer code through the two pins (the lines of the two outer codes)
and the base word (`linesPassBlock_pairTupEquivAt`, by the exchange of the blocks of opposite crossings), so:

* `RNatCell.pairReadAll_oldNatural`: the reading at every point pair of an actual map is a map of carriers of the outer
  codes, from the pins tensored with the base word of the source to the pins tensored with the base word of the
  target.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

/-! ### The blocks through the lines of the last two slots on the pairs of outer points -/

section Blocks

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- The entry `0` of the identification at a pair is the first point. -/
theorem pairTupEquivAt_rfl_zero (p : oneSlotPt S) :
    (pairTupEquivAt (S := S) (rfl : (![false, true] : Fin 2 → Bool) = ![false, true]) p) 0 = p.1 :=
  rfl

/-- The entry `1` of the identification at a pair is the second point. -/
theorem pairTupEquivAt_rfl_one (p : oneSlotPt S) :
    (pairTupEquivAt (S := S) (rfl : (![false, true] : Fin 2 → Bool) = ![false, true]) p) 1 = p.2 :=
  rfl

/-- **The passage blocks of an outer code through the lines of two slots of the sorts `false`, `true` and a carrier**
are, on the pairs of outer points, the blocks of its passage through the two pins and the carrier (the exchange of the
blocks of opposite crossings, `cross_block_swap`). -/
theorem linesPassBlock_pairTupEquivAt {t : Fin 2 → Bool} (ht : t = ![false, true]) {Z : Type} [Fintype Z]
    [DecidableEq Z] (C : S.outer.Carrier Z) (o : Bool) (a b : S.outer.X o) :
    (Fine.linesPassBlock S.outer t (fun s => C.pass s) o a b).submatrix ((pairTupEquivAt ht).prodCongr (Equiv.refl Z))
        ((pairTupEquivAt ht).prodCongr (Equiv.refl Z)) =
      passageBlock ((((S.outer.lineCarrier false).tensor (S.outer.lineCarrier true)).tensor C).pass o) a b := by
  subst ht
  ext ⟨p, z⟩ ⟨p', z'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id,
    Fine.linesPassBlock, Fine.linesBlock, Matrix.sum_apply, kroneckerMap_apply, Matrix.of_apply,
    CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage, lineCarrier_pass, cableBlocks,
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.mul_apply,
    pairTupEquivAt_rfl_zero, pairTupEquivAt_rfl_one, Fin.succ_zero_eq_one]
  refine Finset.sum_congr rfl fun h _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun h' _ => ?_
  show passageBlock (S.outer.cross false o) p.1 p'.1 b h' * passageBlock (S.outer.cross true o) p.2 p'.2 h' h = _
  rw [Fine.cross_block_swap S.outer false o, Fine.cross_block_swap S.outer true o]

end Blocks

/-! ### The reading at the cell is old-natural -/

section Cell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped RNatCell.Notation.Rng Notation.EActC RNatCell.Notation.LObj_2 RNatCell.Notation.Alph RNatCell.Notation.CBase
  RNatCell.Notation.CR RNatCell.Notation.PB

/-- **The reading at the cell is natural for the passages of the outer codes through the lines of the last two slots
and the base words** (Lemma 15.17, proof: old naturality; `Fine.PairReads.oldNatural` on the full frame of the opening,
whose crossings of codes of different sorts are the literal exchange, Theorem 15.11). -/
theorem cellLastRead_oldNatural {U W : Detectors.Alpha.AWords (LObj)} {g : U ⟶ W} (hg : g.hom ∈ (EActC).actual)
    (o : Bool) (a b : S.outer.X o) :
    Fine.linesPassBlock S.outer (Fine.lastTwo O.sort) (fun s => (wordCar (PB) ((CBase) W)).pass s) o a b * (CR) g =
      (CR) g *
        Fine.linesPassBlock S.outer (Fine.lastTwo O.sort) (fun s => (wordCar (PB) ((CBase) U)).pass s) o a b := by
  have hne : Fine.lastTwo O.sort 0 ≠ Fine.lastTwo O.sort 1 := by
    rw [cell_lastTwo M O l₀ hl₀ r₀ hr₀]
    decide
  have hφ := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _
    (Detectors.Alpha.DetectorFamily.realize_actual (A := Alph) hg)
  unfold cellLastRead
  exact Fine.PairReads.oldNatural (fun s => O.full s) hne (fun s t hst e i => outer_cross_block (Ne.symm hst) e i)
    (Fine.pairReads_pairRead hφ) o a b

end Cell

/-! ### The reading at every point pair is a map of carriers of the outer codes -/

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.CBaseY

/-- **The reading at every point pair of an actual map is old-natural** (Lemma 15.17; in its proof the maps defining
the representative of a chain, on their supporting objects, are natural for the passages of another copy `B`): it is a
map of carriers of the outer codes, from the two pins (the lines of the two outer codes) tensored with the base word of
the source to the two pins tensored with the base word of the target. -/
theorem pairReadAll_oldNatural {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    CodeFamily.Carrier.Hom
      (((S.outer.lineCarrier false).tensor (S.outer.lineCarrier true)).tensor (Fine.wordCar (PBY) ((CBaseY) U)))
      (((S.outer.lineCarrier false).tensor (S.outer.lineCarrier true)).tensor (Fine.wordCar (PBY) ((CBaseY) W)))
      (pairReadAll Y g) := by
  intro o a b
  have h := cellLastRead_oldNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw hg o a b
  rw [← linesPassBlock_pairTupEquivAt (cell_last_two Y), ← linesPassBlock_pairTupEquivAt (cell_last_two Y)]
  unfold pairReadAll
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
