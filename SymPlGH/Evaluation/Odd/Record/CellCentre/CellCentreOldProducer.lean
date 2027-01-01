module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreOldPart
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreNewPass
public import SymPlGH.Evaluation.Odd.Codes.WordOldPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRelPassYOld
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterLeft
public import SymPlGH.Evaluation.Odd.Codes.FrameChainOldPass
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCodeFlips
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The old codes pass the bundle columns of the centre as they cross the centre code (Lemma 15.17)

Lemma 15.17 (the crossings with the old codes are the old passage and its inverse), Lemmas 13.19 and 15.17 and
Section 15.

* `oldCable_mul_embR`: the passage of an old code through a code of the cell is the
  restriction of its passage through the opened word, and the range of the code is old-natural (`oldE`), so the
  passage through the opened word carries the range to the range by the crossing;
* `hostCarrier_pass_block`: an old code passes the host word as it passes the base word of the opened word;
* `pins_pass_block`, `pinsHost_pass_block`: an old code passes the old word of the last two slots beside the host word
  as it passes the opened word, on the coordinates `pinsHostEquiv`;
* `tupCol_centreRangeCol`: the range column of the centre at the labels of the last two slots is the isometry `embR`
  of the code on its range, on these coordinates;
* `centreBundleMat_eq_tupCol`: the bundle columns of the centre are the regular projection of the old word after the
  range column at the labels of the last two slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix MulOpposite
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Evaluation.Odd.Codes.CopyFrame (oldWord)
open SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily (mat)

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.AlphY Notation.cw Notation.NW Notation.OW
  Notation.ZH_Z0 Notation.PcY

variable {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  {Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom}

/-- **An old code passes the host word as it passes the base word of the opened word** (Section 15). -/
theorem hostCarrier_pass_block (s : Bool) (a k : S.outer.X s) (z z' : ZH) :
    passageBlock ((hostCarrier Y N R' X E (U := U)).pass (Sum.inl s)) a k z z' =
      passageBlock ((oldWordCarrier S (keptWord Y U)).pass s) a k ((cellKeptEquiv Y U).symm z)
        ((cellKeptEquiv Y U).symm z') := by
  have h1 := relPassYOld_cell Y N R' X E ((AlphY).rword U) s
  have h2 := oldWordCarrier_kept_pass Y U s
  refine (congrArg (fun P => passageBlock P a k z z') h1).trans ?_
  refine Eq.trans ?_ (congrArg (fun P => passageBlock P a k ((cellKeptEquiv Y U).symm z)
    ((cellKeptEquiv Y U).symm z')) h2).symm
  simp only [passageBlock, reindexCarrierPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.apply_symm_apply, Equiv.coe_refl, id]

/-- The pins of the two-letter old word of the sorts `false`, `true` are the points of the one-slot algebra. -/
theorem pairTupEquivAt_tupWord (p : (N.family).word (oldWord N.τ ![false, true])) :
    (pairTupEquivAt (S := S) (rfl : (![false, true] : Fin 2 → Bool) = ![false, true])).symm
      (CopyFrame.tupWord S.outer N.G N.mixed ![false, true] p) = (p.1, p.2.1) := by
  obtain ⟨x₀, x₁, ⟨⟩⟩ := p
  rfl

/-- **An old code passes the two-letter old word of the last two slots as it passes the pins** (Lemma 15.17). -/
theorem pins_pass_block {t : Fin 2 → Bool} (ht : t = ![false, true]) (s : Bool) (k b : S.outer.X s)
    (p p' : (N.family).word (oldWord N.τ t)) :
    passageBlock (((N.family).codeWordCarrier (oldWord N.τ t)).pass (Sum.inl s)) k b p p' =
      passageBlock ((pinCarrier S).pass s) k b
        ((pairTupEquivAt ht).symm (CopyFrame.tupWord S.outer N.G N.mixed t p))
        ((pairTupEquivAt ht).symm (CopyFrame.tupWord S.outer N.G N.mixed t p')) := by
  subst ht
  rw [pairTupEquivAt_tupWord, pairTupEquivAt_tupWord]
  obtain ⟨x₀, x₁, ⟨⟩⟩ := p
  obtain ⟨y₀, y₁, ⟨⟩⟩ := p'
  have hL : passageBlock (((N.family).codeWordCarrier (oldWord N.τ ![false, true])).pass (Sum.inl s)) k b
      (x₀, x₁, ()) (y₀, y₁, ()) = ∑ h, passageBlock (S.outer.cross s false) h b x₀ y₀ *
        passageBlock (S.outer.cross s true) k h x₁ y₁ := by
    erw [FrobCodeFamily.Carrier.tensor_pass_block_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    erw [FrobCodeFamily.Carrier.tensor_pass_block_apply]
    congr 1
    refine (Fintype.sum_eq_single k fun l hl => ?_).trans ?_
    · erw [FrobCodeFamily.Carrier.unitC_pass, coordinateCodeExchange_block]
      split_ifs with hk
      · exact absurd hk.symm hl
      · exact mul_zero _
    · erw [FrobCodeFamily.Carrier.unitC_pass, coordinateCodeExchange_block]
      split_ifs with hk
      · exact mul_one _
      · exact absurd rfl hk
  rw [hL]
  show _ = passageBlock (successiveCarrierPassage (S.outer.cross s false) (S.outer.cross s true)) k b
    (x₀, x₁) (y₀, y₁)
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_apply]
  rfl

open scoped Notation.HC

/-- **The coordinates of the old word of the last two slots beside the host word as those of the opened word.** -/
abbrev pinsHostEquiv : (N.family).word (oldWord N.τ (Fine.lastTwo Y.O.sort)) × ZH ≃ openedIdx S (keptWord Y U) :=
  ((CopyFrame.tupWord S.outer N.G N.mixed (Fine.lastTwo Y.O.sort)).trans (pairTupEquivAt (HC)).symm).prodCongr
    (cellKeptEquiv Y U).symm

/-- **An old code passes the old word of the last two slots beside the host word as it passes the opened word.** -/
theorem pinsHost_pass_block (s : Bool) (a b : S.outer.X s) :
    passageBlock ((((N.family).codeWordCarrier (oldWord N.τ (Fine.lastTwo Y.O.sort))).tensor
        (hostCarrier Y N R' X E (U := U))).pass (Sum.inl s)) a b =
      (passageBlock (oldCable S s (keptWord Y U)) a b).submatrix (pinsHostEquiv Y N (U := U))
        (pinsHostEquiv Y N (U := U)) := by
  ext ⟨p, z⟩ ⟨p', z'⟩
  have hR : ∀ o o' : openedIdx S (keptWord Y U), passageBlock (oldCable S s (keptWord Y U)) a b o o' =
      ∑ k, passageBlock ((pinCarrier S).pass s) k b o.1 o'.1 *
        passageBlock ((oldWordCarrier S (keptWord Y U)).pass s) a k o.2 o'.2 := by
    intro o o'
    show passageBlock (successiveCarrierPassage ((pinCarrier S).pass s) ((oldWordCarrier S (keptWord Y U)).pass s))
      a b o o' = _
    rw [passageBlock_successiveCarrierPassage, Matrix.sum_apply]
    rfl
  refine (FrobCodeFamily.Carrier.tensor_pass_block_apply _ _ _ _ _ _ _ _ _).trans
    ((Finset.sum_congr rfl fun k _ => ?_).trans (hR _ _).symm)
  have h1 := pins_pass_block N (HC) s k b p p'
  have h2 := hostCarrier_pass_block Y N R' X E s a k z z'
  exact congrArg₂ (· * ·) h1 h2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
