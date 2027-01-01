module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreNewPass
public import SymPlGH.Evaluation.Odd.Codes.FrameChainNewOldPass
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreOldProducer
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostNewPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The new codes pass the bundle columns of the centre (Lemma 15.17, the checking rule)

Lemma 15.17 (the inclusion of the centre code into the vacuum is natural by the checking rule of Section 15),
Lemmas 13.19 and 15.17.

When the bundle columns of the centre are the regular projection of the old word after a column through the labels
of the last two slots, every new code passes them as it crosses the centre code as soon as it does so on the old word
of the last two slots (`centreBundlePass_of_lastTwo`): the regular projection is a code diagram of the old word, and
the new codes pass the earlier slots literally (`tupCol_hom_new`). There a new code passes the pins and the host word as
it passes the opened word of the centre code (`newPins_pass_block`, `newPinsHost_pass_block`), and the crossing with the
centre code is the restriction of that passage to the range (Lemma 15.17). With the identification of the bundle
columns with the range column of the centre (`centreBundleMat_eq_tupCol`, `tupCol_centreRangeCol`), every new code of
the cell passes the bundle columns (`centreBundlePass_cell`), and part A of the centrality holds at the cell
(`centreCentralNewRegroup_cell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.AlphY Notation.cw Notation.NW Notation.WireNil
  Notation.HostW_2 Notation.OW

/-- The letters of the new word are new codes. -/
theorem mem_newWord_inr' {s : Bool ⊕ N.τ} (hs : s ∈ NW) : ∃ t : N.τ, s = Sum.inr t := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
  exact ⟨_, rfl⟩

/-- **A new code passes the two-letter old word of the last two slots as it passes the pins** (Lemma 15.17): by the
inverses of the passages of the two outer codes through it. -/
theorem newPins_pass_block {t₂ : Fin 2 → Bool} (ht : t₂ = ![false, true]) (t : N.τ) (k b : (N.G.code t).H)
    (p p' : (N.family).word (oldWord N.τ t₂)) :
    passageBlock (((N.family).codeWordCarrier (oldWord N.τ t₂)).pass (Sum.inr t)) k b p p' =
      passageBlock (successiveCarrierPassage (N.mixed.mix false t)ᴴ (N.mixed.mix true t)ᴴ) k b
        ((pairTupEquivAt ht).symm (CopyFrame.tupWord S.outer N.G N.mixed t₂ p))
        ((pairTupEquivAt ht).symm (CopyFrame.tupWord S.outer N.G N.mixed t₂ p')) := by
  subst ht
  rw [pairTupEquivAt_tupWord, pairTupEquivAt_tupWord]
  obtain ⟨x₀, x₁, ⟨⟩⟩ := p
  obtain ⟨y₀, y₁, ⟨⟩⟩ := p'
  have hL : passageBlock (((N.family).codeWordCarrier (oldWord N.τ ![false, true])).pass (Sum.inr t)) k b
      (x₀, x₁, ()) (y₀, y₁, ()) = ∑ h, passageBlock (N.mixed.mix false t)ᴴ h b x₀ y₀ *
        passageBlock (N.mixed.mix true t)ᴴ k h x₁ y₁ := by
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
  show _ = passageBlock (successiveCarrierPassage (N.mixed.mix false t)ᴴ (N.mixed.mix true t)ᴴ) k b
    (x₀, x₁) (y₀, y₁)
  rw [passageBlock_successiveCarrierPassage]
  rw [Matrix.sum_apply]
  rfl

open scoped Notation.HC Notation.NO

/-- **A new code passes the old word of the last two slots beside the host word as it passes the opened word of the
host**, for the new codes realized in opened words (Lemma 15.17). -/
theorem newPinsHost_pass_block {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
    {Cd : (NO).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    {pts : ∀ c, SortPoints R'.toSlotFrame ((NO).letterSort c)}
    {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NO).charged)
      (NO).letterSort (pointReaders R'.toSlotFrame pts rdr))
    (E : X.ExtendedReaders) (U : Detectors.Alpha.AWords (LObjY)) (t : τ) (a b : (Dt t).code.H) :
    passageBlock ((((NO).family.codeWordCarrier (oldWord (NO).τ (Fine.lastTwo Y.O.sort))).tensor
        (hostCarrier Y (NO) R' X E (U := U))).pass (Sum.inr t)) a b =
      (passageBlock ((Dt t).cable (keptWord Y U)) a b).submatrix (pinsHostEquiv Y (NO) (U := U))
        (pinsHostEquiv Y (NO) (U := U)) := by
  ext ⟨p, z⟩ ⟨p', z'⟩
  have hR : ∀ o o' : openedIdx S (keptWord Y U), passageBlock ((Dt t).cable (keptWord Y U)) a b o o' =
      ∑ k, passageBlock (successiveCarrierPassage ((NO).mixed.mix false t)ᴴ ((NO).mixed.mix true t)ᴴ) k b o.1 o'.1 *
        passageBlock ((Dt t).wordCable (keptWord Y U)) a k o.2 o'.2 := by
    intro o o'
    show passageBlock (successiveCarrierPassage (successiveCarrierPassage ((NO).mixed.mix false t)ᴴ
      ((NO).mixed.mix true t)ᴴ) ((Dt t).wordCable (keptWord Y U))) a b o o' = _
    erw [passageBlock_successiveCarrierPassage, Matrix.sum_apply]
    rfl
  refine (FrobCodeFamily.Carrier.tensor_pass_block_apply _ _ _ _ _ _ _ _ _).trans
    ((Finset.sum_congr rfl fun k _ => ?_).trans (hR _ _).symm)
  have h1 := newPins_pass_block (NO) (HC) t k b p p'
  have h2 : passageBlock ((hostCarrier Y (NO) R' X E (U := U)).pass (Sum.inr t)) a k z z' =
      passageBlock ((Dt t).wordCable (keptWord Y U)) a k ((cellKeptEquiv Y U).symm z) ((cellKeptEquiv Y U).symm z') :=
    congrArg (fun P => passageBlock P a k z z') (hostCarrier_pass_inr Y Dt L R' X E U t)
  exact congrArg₂ (· * ·) h1 h2

open scoped Notation.DtK

end RNatCell

end SymPlGH.Evaluation.Odd.Record
