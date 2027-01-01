module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The reading at the cell fixes the range vectors of a code (Lemma 15.17)

Lemma 15.17 (the code realized in the opened word of the letters of its realization).

For a code on a word over the alphabet of the cell (`CellWordCode`) with projection `e`, the reading at the cell of
an actual endomorphism `g` with `e ≫ g = e` fixes the orthonormal range vectors of the code
(`cellLastRead_fix_rangeIso`): the reading is multiplicative (`cellLastRead_comp`), and the range vectors lie on the
reading of the projection (`CellWordCode.rangeIso_range`, `rangeIso_iso`). This is the hypothesis of `centreCopy_e`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)

open scoped Notation.ZY Notation.YB Notation.AlphY Notation.EActY Notation.CRY

/-- Sums over the coordinates of the code are sums over the labels of the last two slots and the word. -/
theorem sum_codeH (f : (ZY).code.H → ℂ) :
    ∑ q, f q = ∑ p : S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)), f p :=
  Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl

/-- **The reading of the projection of the code fixes its range vectors.** -/
theorem cellLastRead_e_rangeIso
    (x : S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
    (a : Fin (ZY).code.P.rank) :
    ∑ q : S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)),
      (CRY) e x q * (ZY).rangeIso q a = (ZY).rangeIso x a := by
  have hP : (ZY).code.P * (ZY).rangeIso = (ZY).rangeIso := by
    have h1 : (ZY).code.P * (ZY).rangeIso = ((ZY).rangeIso * (ZY).rangeIsoᴴ) * (ZY).rangeIso :=
      congrArg (fun M => M * (ZY).rangeIso) (ZY).rangeIso_range.symm
    rw [h1, Matrix.mul_assoc, (ZY).rangeIso_iso, Matrix.mul_one]
  have e1 := congrFun (congrFun hP (x : (ZY).code.H)) a
  erw [Matrix.mul_apply, sum_codeH Y K] at e1
  exact e1

set_option maxHeartbeats 2200000 in
/-- **The reading of an actual endomorphism fixing the projection of the code fixes its range vectors.** -/
theorem cellLastRead_fix_rangeIso {g : U ⟶ U} (hg : g.hom ∈ (EActY).actual) (hge : e ≫ g = e) :
    ∀ t y a, ∑ t', ∑ z, (CRY) g (t, y) (t', z) * (ZY).rangeIso (t', z) a = (ZY).rangeIso (t, y) a := by
  intro t y a
  have hcomp := cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv K.he hg
  rw [hge] at hcomp
  set rI : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
    (Fin (ZY).code.P.rank) ℂ := Matrix.of fun x b => (ZY).rangeIso x b with hrI
  have hP' : (CRY) e * rI = rI := by
    ext x b
    rw [Matrix.mul_apply]
    exact cellLastRead_e_rangeIso Y K x b
  calc ∑ t', ∑ z, (CRY) g (t, y) (t', z) * (ZY).rangeIso (t', z) a = ((CRY) g * rI) (t, y) a := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rfl
    _ = ((CRY) g * ((CRY) e * rI)) (t, y) a := by rw [hP']
    _ = (((CRY) g * (CRY) e) * rI) (t, y) a := by rw [Matrix.mul_assoc]
    _ = ((CRY) e * rI) (t, y) a := (congrFun (congrFun (congrArg (fun M => M * rI) hcomp) (t, y)) a).symm
    _ = _ := by rw [hP']; rfl

variable {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

/-- **The copy of the centre lies on the projection of the host** (`CopyCutData.c_e`), for the realization of an
actual endomorphism `g` with `e ≫ g = e` (the host projection). -/
theorem centreCopy_e_of (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) {g : U ⟶ U} (hg : g.hom ∈ (EActY).actual) (hge : e ≫ g = e) :
    RecordDatum.ocomp (X.adjoinWireDatum_laws E false) (realNat Y N R' X E hK hO g hg)
        (centreCopy E hK hO hF root i) = centreCopy E hK hO hF root i :=
  centreCopy_e Y N R' K zs hZ X E hK hO hF root i hg (cellLastRead_fix_rangeIso Y K hg hge)

end SymPlGH.Evaluation.Odd.Record.RNatCell
