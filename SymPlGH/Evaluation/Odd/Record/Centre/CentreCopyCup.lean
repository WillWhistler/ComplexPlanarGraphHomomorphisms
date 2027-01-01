module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The weights of the copy of the centre are the cup of its code (Lemma 15.17 and Section 13)

Lemma 15.17 (the lifted block unit `p̂_i = √d_B Σ (m^* η)(h, h') …`), Section 13.

The coproduct of the unit `m^* η` of the code of the centre on its range is the cup of the code (`FrobCode.cup`), read
on the coordinates of the code of the sort of the centre through `centreH_eq` (`RNatCell.centreCopyVec_eq_cup`); so the
weights `root · c(h, h')` of the copy, with `c` a field lift of `m^* η`, are `emb root` times that cup
(`RNatCell.emb_centreCopy_weight`): the bridge `hw` of the pinned place cut of the left landing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The cup of a code read along an equality of codes.** -/
theorem cup_cast_of_eq {K K' : FrobCode} (h : K = K') (a b : K'.H) :
    K.cup (cast (congrArg (fun K'' : FrobCode => K''.H) h).symm a)
        (cast (congrArg (fun K'' : FrobCode => K''.H) h).symm b) = K'.cup a b := by
  subst h
  rfl

variable {q : ℕ} {P : SymPlGH.TwoSorted.Presentation q q} {R₀ : SymPlGH.TwoSorted.ResiduePalette P}
  {D : SymPlGH.TwoSorted.FramedProductData P R₀} {period : ℕ} [NeZero period]
  {pair : OddSupportPair (SymPlGH.TwoSorted.FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : SymPlGH.TwoSorted.FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

open scoped SymPlGH.Evaluation.Odd.Record.Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)

/-- **The coproduct of the unit of the code of the centre is its cup**, read on the coordinates of the sort of the
centre. -/
theorem centreCopyVec_eq_cup (h h' : K.codeR.H) :
    centreCopyVec Y K (h, h') () =
      (N.family.code (Sum.inr zs)).cup (cast (centreH_eq Y N K zs hZ).symm h)
        (cast (centreH_eq Y N K zs hZ).symm h') :=
  (cup_cast_of_eq hZ h h').symm

variable {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))

/-- **The weights of the copy of the centre are the cup of the code of its sort** (the bridge `hw`):
`emb (root · c(h, h')) = emb root · cup(h, h')` for the field lift `c` of `m^* η`. -/
theorem emb_centreCopy_weight (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K) (h h' : K.codeR.H) :
    X.L.complexEmbedding (root * (hF.vec h h').choose) =
      X.L.complexEmbedding root * (N.family.code (Sum.inr zs)).cup (cast (centreH_eq Y N K zs hZ).symm h)
        (cast (centreH_eq Y N K zs hZ).symm h') := by
  rw [map_mul, (hF.vec h h').choose_spec, centreCopyVec_eq_cup Y N K zs hZ h h']

end SymPlGH.Evaluation.Odd.Record.RNatCell
