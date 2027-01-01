module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeStab
public import SymPlGH.Evaluation.Odd.Record.RealizeTwistConj
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slot twists of the realizations at the cell (Lemmas 13.27 and 15.17)

Lemma 15.17 (`F_R(X_)` is the sum over the position pairs `c` of the transported `X^c`),
Lemma 13.27 (the slot arrows act on the maps by conjugation with `α_g`).

A slot permutation `k` of the record acts on the old slots as a slot permutation `g₀` of the opening
(`FrameChain.oldSlotMove`), with `α'_k K = K α_{g₀}` for the chain of the old reference into the regular frame
(`FrameChain.slotAct_frameChainOf`). So the slot twist by `k` of the realization at the cell of a map commuting with
the left multiplications is the realization of its conjugate by the compressed slot action `α_{g₀}`
(`otwist_cellRealizeAtL`): the realization at the position `k` of the cell of a map realized at the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.TPk

/-- **The slot twist of a realization at the cell is the realization of the conjugate by the old slot move**
(Lemmas 13.27 and 15.17): for a slot permutation `k` of the record and a slot permutation `g₀` of the opening acting on
the slots as the old slot move of `k`, the slot twist by `k` of the realization of a map commuting with the left
multiplications is the realization of its conjugate by `α_{g₀}`. -/
theorem otwist_cellRealizeAtL (k : (Rn).Perms) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hg₀ : slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k))
    {Ty Tz : Type} [Fintype Ty] [DecidableEq Ty] [Fintype Tz] [DecidableEq Tz] {x y : List (Fin (Rn).letters)}
    (ex : WordIdx (Rn).letterDim x ≃ Ty) (ey : WordIdx (Rn).letterDim y ≃ Tz) {f : _}
    (hfl : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (f : Matrix (Fin _ × Tz) (Fin _ × Ty) ℂ))
    (hf : MatOverL X.L f) (hf' : MatOverL X.L (kronConj (Y.O.res.α g₀) f)) :
    RecordDatum.otwist (RLaws) k (RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) ex ey hK
        (oldUnitCol_overL Y N R' X hO) hf) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) ex ey hK (oldUnitCol_overL Y N R' X hO)
        hf' := by
  have hB : (R'.α ((TPk) k))ᴴ * R'.α ((TPk) k) = 1 := by
    rw [R'.conjTranspose_α, ← R'.α_mul, inv_mul_cancel, R'.α_one]
  exact RecordDatum.otwist_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) ex ey hK
    (oldUnitCol_overL Y N R' X hO) k (A' := R'.α ((TPk) k))
    (fun i j => ResolvedChargedData.ExtendedReaders.emb_slot (X := X) k i j) hB (R'.α_unitary _)
    (R'.α_mul_compMul _) (Fine.slotAct_adj_mul Y.O.res g₀) (Y.O.res.α_unitary g₀) (Fine.slotAct_mul_hom Y.O.res g₀)
    (FrameChain.slotAct_frameChainOf S.outer N.G N.mixed Cd Y.O R' ((TPk) k) g₀ hg₀) hfl hf hf'

/-- **Every slot permutation of the record moves the old slots by a slot permutation of the opening.** -/
theorem exists_oldSlotMove (k : (Rn).Perms) :
    ∃ g₀ : SlotPerm (S.outer.slotCount Y.O.sort),
      slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k) :=
  slotPerm_surjective Y.O.sort _ (FrameChain.sort_oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
