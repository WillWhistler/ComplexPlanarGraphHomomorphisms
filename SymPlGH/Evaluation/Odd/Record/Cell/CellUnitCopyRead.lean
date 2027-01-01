module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellUnitCopyFix
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyFix
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading at the cell fixes the reading there of the isometry of a code (Lemma 15.17)

Lemma 15.17 (the code realized in the opened word of the letters of its realization), (d).

* `sectorEmb_pair_iff`: a tuple of two slots of the sorts `false`, `true` carries the points `a`, `b` exactly when it
  is the tuple of the pair `(a, b)`;
* `cellPairRead_apply`: the reading at the last two slots of a matrix with rows indexed by the pairs of points is the
  matrix at the pair of the tuple;
* `cellLastRead_fix_of_rangeIso`: **the reading of an actual endomorphism fixing the projection of a code fixes the
  reading at the cell of every matrix whose reading lies on the range vectors of the code**;
* `cellTransport_unitCopyOne_of_rangeIso`: hence the `α_x`-conjugate of its transport fixes the unit copy of the
  code at every position pair `x`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open scoped Kronecker

section Pair

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **A tuple of two slots of the sorts `false`, `true` carries the points `a`, `b` exactly when it is the tuple of
the pair `(a, b)`.** -/
theorem sectorEmb_pair_iff {t : Fin 2 → Bool} (ht : t = ![false, true]) (τ' : S.outer.Tup t)
    (a : S.outer.X false) (b : S.outer.X true) :
    (S.outer.sectorEmb t τ' 0 = ⟨false, a⟩ ∧ S.outer.sectorEmb t τ' 1 = ⟨true, b⟩) ↔
      τ' = pairTupEquivAt ht (a, b) := by
  subst ht
  have e : pairTupEquivAt (S := S) (rfl : (![false, true] : Fin 2 → Bool) = ![false, true]) (a, b) =
      (pairTupEquiv S).symm (a, b) := rfl
  rw [e, Equiv.eq_symm_apply]
  change (⟨false, τ' 0⟩ = (⟨false, a⟩ : S.outer.Pt) ∧ ⟨true, τ' 1⟩ = (⟨true, b⟩ : S.outer.Pt)) ↔
    (τ' 0, τ' 1) = (a, b)
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

end Pair

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CTY Notation.CBaseY Notation.CRY Notation.PTE

/-- **The reading at the last two slots of a matrix with rows indexed by the pairs of points** is the matrix at the
pair of the tuple. -/
theorem cellPairRead_apply {W H : Type} (E : Matrix ((S.outer.X false × S.outer.X true) × W) H ℂ)
    (τ' : S.outer.Tup (Fine.lastTwo Y.O.sort)) (w : W) (h : H) :
    FrameChain.cellPairRead S.outer Y.O E (τ', w) h = E ((PTE).symm τ', w) h := by
  unfold FrameChain.cellPairRead FrameChain.cellPairInd
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single ((PTE).symm τ')]
  · rw [ite_eq_left ((sectorEmb_pair_iff (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec) τ' _ _).mpr (by simp)), one_mul]
  · intro f₀ _ hf₀
    rw [ite_eq_right fun h' => hf₀ ?_, zero_mul]
    have e := (sectorEmb_pair_iff (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec) τ' f₀.1 f₀.2).mp h'
    rw [e, Equiv.symm_apply_apply]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- **A reading fixing a matrix `Rv` fixes the reading at the cell of every matrix whose reading lies on the columns
of `Rv`.** -/
theorem cellLastRead_fix_of_cols {U : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ U) {Q H : Type} [Fintype Q]
    (Rv : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) U)) Q ℂ)
    (hRv : (CRY) g * Rv = Rv)
    (E : Matrix ((S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) U)) H ℂ) (Cm : Matrix Q H ℂ)
    (hE : ∀ f₀ w h, E (f₀, w) h = ∑ a, Rv ((PTE) f₀, w) a * Cm a h) :
    (CRY) g * FrameChain.cellPairRead S.outer Y.O E = FrameChain.cellPairRead S.outer Y.O E := by
  have hR : FrameChain.cellPairRead S.outer Y.O E = Rv * Cm := by
    ext ⟨τ', w⟩ h
    rw [cellPairRead_apply, hE, Equiv.apply_symm_apply, Matrix.mul_apply]
  rw [hR]
  exact (Matrix.mul_assoc _ _ _).symm.trans (congrArg (· * Cm) hRv)

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The reading of an actual endomorphism fixing the projection of a code fixes its range vectors**, as a matrix. -/
theorem cellLastRead_mul_rangeIso {g : U ⟶ U} (hg : g.hom ∈ (EActY).actual) (hge : e ≫ g = e) :
    (CRY) g * (Matrix.of fun q a => K.rangeIso q a :
        Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) U)) (Fin K.code.P.rank) ℂ) =
      Matrix.of fun q a => K.rangeIso q a := by
  have hfix := cellLastRead_fix_rangeIso Y K hg hge
  ext ⟨t, y⟩ a
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply]
  exact hfix t y a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
