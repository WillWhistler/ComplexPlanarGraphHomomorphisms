module

public import SymPlGH.Paper.Section15PiecesChartDomainAppend
public import SymPlGH.Paper.Section15PiecesChartStringUnitCol
public import SymPlGH.Paper.Section15Lemma1575T2eCoordsPhys

/-!
# The signed reading of an insertion

Injectivity of the physical chart on the domain identifies the values at
the unit. Left linearity identifies the two maps, so the product formula
for the signed reading applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Za" => zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj)
  (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ka" => fun xs ys : List (Cs.X pieceSort) => Equiv.cast (congrArg (LL k) (Za xs ys))

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uv" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uvec" => unitVecNil M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dmn" => stringDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ot" => oneTensorStr M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dw" => fun n : ℕ => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wh" => wordL M xfer roots conj keep positive d hpc

include hper in
/-- A column obtained from any vector of the domain is fixed by the domain projection. -/
theorem chart_domain_fix_vecCol (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (n : ℕ) (p : Fin n → PA)
    (hP : DP e n p * DP e n p = DP e n p)
    {v : LL k (zw n) → ℂ} (hv : v ∈ Dmn e n p) :
    DP e n p * VC (zw n) v = VC (zw n) v := by
  let E : SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R :=
    ⟨e, hc, chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC⟩
  have hm := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC n p
  have hL := (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hm).1
  have hfix : DP e n p *ᵥ v = v := by
    obtain ⟨w, rfl⟩ := hv
    change DP e n p *ᵥ (DP e n p *ᵥ w) = DP e n p *ᵥ w
    rw [Matrix.mulVec_mulVec, hP]
  rw [← chart_vecCol_mulVec M xfer roots conj keep positive d lxfer hpc R hL, hfix]

/-- For maps landing in the domain, their physical readings at the unit determine them. -/
theorem chart_domain_map_ext (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (ys : List (Cs.X pieceSort)) (p : Fin ys.length → PA)
    {u v : Matrix (LL k (zw ys.length)) (LL k []) ℂ}
    (hu : u ∈ (Kc e).maps [] (zw ys.length)) (hv : v ∈ (Kc e).maps [] (zw ys.length))
    (hfu : DP e ys.length p * u = u) (hfv : DP e ys.length p * v = v)
    (hinj : Set.InjOn (Ch e ys) (Dmn e ys.length p)) (heq : Ch e ys (Uv u) = Ch e ys (Uv v)) :
    u = v := by
  let E : SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R :=
    ⟨e, hc, chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC⟩
  have mem (w : Matrix (LL k (zw ys.length)) (LL k []) ℂ) (hw : DP e ys.length p * w = w) :
      Uv w ∈ Dmn e ys.length p := by
    refine ⟨Uv w, ?_⟩
    change DP e ys.length p *ᵥ (w *ᵥ Uvec) = w *ᵥ Uvec
    rw [Matrix.mulVec_mulVec, hw]
  have col (w : Matrix (LL k (zw ys.length)) (LL k []) ℂ) (hw : w ∈ (Kc e).maps [] (zw ys.length)) :
      VC (zw ys.length) (Uv w) = w :=
    vecCol_unit_eq M xfer roots conj keep positive d lxfer hpc R w
      (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hw).1
  have h := congrArg (VC (zw ys.length)) (hinj (mem _ hfu) (mem _ hfv) heq)
  exact (col u hu).symm.trans (h.trans (col v hv))

/-- Read a product with a carried right factor after undoing the row reindexing. -/
theorem chart_domain_append_read_prod {e f : Fin k → ℂ}
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    {u : Matrix (LL k (zw xs.length)) (LL k []) ℂ} {v : Matrix (LL k (zw ys.length)) (LL k []) ℂ}
    (hu : u ∈ (Kc e).maps [] (zw xs.length)) (hv : v ∈ (Kc f).maps [] (zw ys.length))
    {z : Matrix (LL k (zw (xs ++ ys).length)) (LL k []) ℂ}
    (hz : z = (LP u (τ.τ [] (zw ys.length) v)).submatrix ((Ka) xs ys) id) :
    ω.ω [] (zw xs.length ++ zw ys.length) (z.submatrix ((Ka) xs ys).symm id) =
      (ω.ω [] (zw xs.length) u ⊗ₖ (ω.carried τ).ω [] (zw ys.length) v).submatrix
        (ω.split (zw xs.length) (zw ys.length)) (ω.split [] []) := by
  rw [hz, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Function.id_comp, Matrix.submatrix_id_id]
  exact ω.prod (X := []) (X' := zw xs.length) (Y := []) (Y' := zw ys.length)
    u (τ.τ [] (zw ys.length) v) hu (τ.maps _ hv)

set_option quotPrecheck false in
set_option hygiene false in
local notation "W₁" => zw xs.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₁" => zw ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "T₁" => zw (xs ++ ys).length

set_option quotPrecheck false in
set_option hygiene false in
local notation "insT" => fun b : Matrix (LL k V₁) (LL k []) ℂ =>
  (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Dw) (xs ++ ys).length) ((Dw) (xs ++ ys).length) ℂ)) *
    PS (xs ++ ys) * Ot ys xs (Ch f ys (Uv b)) * PS (xs ++ ys)

/-- An insertion of the second string after the first has the signed reading of
the tensor product with the first unit column. -/
theorem chart_domain_append_read (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) (pT : Fin (xs ++ ys).length → PA)
    (happ : (DP e (xs ++ ys).length pT).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (τ.τ V₁ V₁ (DP f ys.length p')))
    {μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ} {Sw : Matrix (Wh T₁) (Wh T₁) ℂ} {one : LL k T₁ → ℂ}
    (hphys : ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys) pT μ Sw one)
    (one₁ : LL k W₁ → ℂ)
    (hP : DP e xs.length p * DP e xs.length p = DP e xs.length p)
    (hone : one₁ ∈ Dmn e xs.length p) (hcol : VC W₁ one₁ ∈ (Kc e).maps [] W₁)
    (hins : ∀ x' ∈ (Kc e).maps [] V₁, ∀ b ∈ (Kc f).maps [] V₁, τ.τ [] V₁ b = x' →
      Ch e (xs ++ ys) (Uv ((LP (VC W₁ one₁) x').submatrix ((Ka) xs ys) id)) = (insT) b) :
    ∀ b ∈ (Kc f).maps [] V₁, ∀ z ∈ (Kc e).maps [] T₁,
      DP f ys.length p' * b = b → DP e (xs ++ ys).length pT * z = z →
      Ch e (xs ++ ys) (Uv z) = (insT) b →
      ω.ω [] (W₁ ++ V₁) (z.submatrix ((Ka) xs ys).symm id) =
        (ω.ω [] W₁ (VC W₁ one₁) ⊗ₖ (ω.carried τ).ω [] V₁ b).submatrix
          (ω.split W₁ V₁) (ω.split [] []) := by
  intro b hb z hz hfb hfz heq
  have htb := τ.maps _ hb
  have hm := chart_domain_append_mem M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    xs ys hcol htb
  have hfu := chart_domain_fix_vecCol M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    xs.length p hP hone
  have hfm := chart_domain_append_fix_tau M xfer roots conj keep positive d lxfer hpc hper R O
    hc hC hf hF τ xs ys p p' pT happ hcol hb hfu hfb
  have hinj := hphys.2.2.2.2.2.1
  have eq := chart_domain_map_ext M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    (xs ++ ys) pT hz hm hfz hfm hinj (heq.trans (hins _ htb b hb rfl).symm)
  exact chart_domain_append_read_prod M xfer roots conj keep positive d lxfer hpc hper R ω τ
    xs ys hcol hb eq

end SymPlGH.Paper.Section15Steps
