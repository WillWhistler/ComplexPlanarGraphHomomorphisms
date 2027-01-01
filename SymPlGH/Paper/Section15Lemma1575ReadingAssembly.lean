module


public import SymPlGH.Paper.Section15Lemma1575ReadingAbstract
public import SymPlGH.Paper.Section15Lemma1575ReadingLaws
public import SymPlGH.Paper.Section15Lemma1575ReadingTrace
public import SymPlGH.Paper.Section15Lemma1575ReadingChain
public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE
public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd
public import SymPlGH.Paper.Section15PiecesLiftCrossWords

/-!
# Lemma 15.75 (T2b), (T2e): the inverse of the transport is a reading of the calculi, in the setting of (T2)

In the setting of (T2), the transport along the string `T₁` relates the maps of the calculus at `e` to those at the cut
`ẽ` reached (`StrRelW`); it is a bijection, and its inverse `τ`, the transport along the dual string
(`wordInvTransport`), is a reading of the calculus at `ẽ` in that at `e`: linear, injective, respecting composition,
identities, adjoints, products and the passages, and keeping the traces up to the traces of the cuts; it is inverse to
the transport on the maps of the lifts and on the words, and it keeps the maps passed by the pieces (the lifted maps),
carrying their cut by `ẽ` to their cut by `e`.

* `transportRel_of_setting`: the transport as a relation of the calculi (`CalcTransportRel`);
* `transportReading_of_inputs`: **the reading**, from the transport through every piece (`OnePieceAll`), the counting
  (every piece onto at its cut), the products and the passages (`StrRelWProdLaw`, `StrRelWCrossLaw`) and the transport
  of the maps of the lifts of single bundles (`SingleTransportLaw`).

Paper: Lemma 15.75 (T2b), (T2c), (T2e); the proof, *properties* (i)–(v), *strings with a transparent map*, *the carried
coordinates*.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)


set_option quotPrecheck false in
set_option hygiene false in
local notation "GX" => fun (x : Cs.X pieceSort) => pieceProj M xfer roots conj keep positive d lxfer hpc R x

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CW" => calcW M xfer roots conj keep positive d lxfer hpc hper R

/-- **Every piece is onto at its cut** (at the lifts of all words): the counting of Lemma 15.75 (T2b), in the form of
`strW_surj`. -/
def OnePieceOnto (O : OuterOpening (shoreFamily M)) : Prop :=
  ∀ (B B' : List (LiftObj M xfer roots conj keep positive d hpc)) (x : Cs.X pieceSort) (e e' : Fin k → ℂ),
    IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
      (frobRegAlg R).unit e →
    IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
      (frobRegAlg R).unit e' →
    InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e →
    regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e →
    regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e' →
    leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) = rightCut M xfer roots conj keep positive d lxfer hpc R e' (GX x) →
    ∀ h₁ ∈ CW B B' e', ∃ h ∈ CW B B' e, OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h h₁

/-- **The transport along the string as a relation of the calculi** at `e` and at the cut `ẽ` reached. -/
def transportRel_of_setting (O : OuterOpening (shoreFamily M)) (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ}
    (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f) :
    CalcTransportRel (CL e) (CL f) where
  rel U U' := StrRelW M xfer roots conj keep positive d lxfer hpc R xs U U' e
  add h1 h2 := strRelW_add M xfer roots conj keep positive d lxfer hpc R h1 h2
  smul c _ _ h1 := strRelW_smul M xfer roots conj keep positive d lxfer hpc R c h1
  exists_rel h hh := strW_exists_on hone xs e f he hch h hh
  fst_zero h' hh' r := strW_fst_zero M xfer roots conj keep positive d lxfer hpc hper R xs he hch hh' r
  snd_zero h hh r := strW_snd_zero_on hone xs e f he hch h hh r

/-- **The inverse of the transport is a reading of the calculi** in the setting of (T2), inverse to the transport on the
maps of the lifts and on the words and keeping the lifted maps, from the transport through every piece, the counting, the products and passages,
and the transport of the maps of the lifts of single bundles. -/
theorem transportReading_of_inputs (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f)
    (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    (hsurj : OnePieceOnto M xfer roots conj keep positive d lxfer hpc hper R O)
    (hprod : StrRelWProdLaw M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f)
    (hcross : StrRelWCrossLaw M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f)
    (hsingle : SingleTransportLaw M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f) :
    ∃ τ : CalcReading (CL e) (CL f),
      InvTransport M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ ∧
      InvTransportW M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ ∧
      ∀ (U U' : List (LiftObj M xfer roots conj keep positive d hpc))
        (g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ),
        IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
        PassesPieces M xfer roots conj keep positive d lxfer hpc R g →
        τ.τ U U' (wordLeft M xfer roots conj keep positive d lxfer hpc R U' f * g) =
          wordLeft M xfer roots conj keep positive d lxfer hpc R U' e * g := by
  set xs := L.map Prod.fst with hxs
  have he := isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  obtain ⟨hf, hf0⟩ := isNumCentralProj_end_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  have hch := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  obtain ⟨-, -, ⟨dd, hdd, hcl⟩, -, -, -, heC, hfC, -⟩ := h
  have hb : ∀ U U' : List (LiftObj M xfer roots conj keep positive d hpc),
      Function.Bijective (strGraphWSnd M xfer roots conj keep positive d lxfer hpc hper R xs U U' e f) := fun U U' =>
    (strGraphW_bijective M xfer roots conj keep positive d lxfer hpc hper R (O := O) (hone U U') (hsurj U U') he hch).2
  set T := transportRel_of_setting M xfer roots conj keep positive d lxfer hpc hper R O xs hone he hch with hT
  set τ := fun U U' : List (LiftObj M xfer roots conj keep positive d hpc) =>
    wordInvTransport M xfer roots conj keep positive d lxfer hpc hper R xs U U' e f with hτdef
  have hτ : T.IsInv τ := fun h' hh' => wordInvTransport_rel M xfer roots conj keep positive d lxfer hpc hper R (hb _ _) hh'
  have hCe := wordRight_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R heC.1
  have hCf := wordRight_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hfC.1
  let ρ := T.reading hτ
    (fun f g hf' hg => cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he.2.1 hf' hg)
    (fun f g hf' hg => cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hf.2.1 hf' hg)
    (fun f hf' => cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R he.2.2 hf')
    (fun f hf' => cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hf.2.2 hf')
    (fun f g hf' hg => cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he.2.1 he.1 hCe hf' hg)
    (fun f g hf' hg => cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hf.2.1 hf.1 hCf hf' hg)
    (fun U => cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e U)
    (fun U => cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R f U)
    (fun g hg => calcW_mul_cut M xfer roots conj keep positive d lxfer hpc hper R he hg)
    (fun g hg => (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R hf hg).2.2)
    (fun U V => Submodule.subset_span ⟨_, isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R U V, rfl⟩)
    (fun U V => Submodule.subset_span ⟨_, isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R U V, rfl⟩)
    (fun hf₁ hg₁ hf₁' hg₁' r1 r2 => strW_comp hone xs e f he hch _ _ _ _ hf₁ hg₁ hf₁' hg₁' r1 r2)
    (fun hf₁ hf₁' r => strW_conjTranspose hone xs e f he hch _ _ hf₁ hf₁' r)
    (fun hf₁ hg₁ hf₁' hg₁' r1 r2 => hprod _ _ _ _ _ _ _ _ hf₁ hg₁ hf₁' hg₁' r1 r2)
    (fun U V => hcross U V)
    (trace_leftMulR_ne_zero M xfer roots conj keep positive d lxfer hpc R hf hf0)
    (fun hf₁ hf₁' r => strW_trace hone hdd hdd (fun x => (hcl x).1) (fun x => (hcl x).2) xs e f he hch _ _ hf₁ hf₁' r)
  refine ⟨ρ, ⟨fun U U' h' hh' => (hτ h' hh').1, fun U U' h hh => hτ.onto h hh,
    fun U U' h' hh' h0 => hτ.injective h' hh' h0, fun U U' U'' f₁ f₂ h1 h2 => ρ.comp f₁ f₂ h1 h2,
    fun U U' h' hh' => ρ.adj h' hh', fun U U' V V' f₁ f₂ h1 h2 => ρ.prod f₁ f₂ h1 h2, ?_⟩,
    fun U U' h' hh' => (hτ h' hh').2,
    fun U U' g hg hp => hτ.eq (Submodule.subset_span ⟨g, hg, rfl⟩) (Submodule.subset_span ⟨g, hg, rfl⟩)
      (strW_of_passes hg hp xs e f he hch)⟩
  intro B B' g hg
  obtain ⟨hm, hm', hr⟩ := hsingle B B' g hg
  exact ⟨hm', hτ.eq hm hm' hr⟩

end SymPlGH.Paper.Section15Steps
