module

public import SymPlGH.Paper.Section15PiecesChartDomainAppend
public import SymPlGH.Paper.Section15PiecesChartStringUnitCol

/-!
# Inserting the first string's unit

Insertion by the unprojected unit column weights the initial letters by the
letter unit. The chart factors through the domain projection, so projecting
that column first does not affect the reading.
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
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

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
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wh" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wa" => wordAppend M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UN" => (frobRegAlg R).unit

set_option quotPrecheck false in
set_option hygiene false in
local notation "Iu" => insUnit M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "GW" => gapWeightI M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "GD" => gapDropI M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "W₁" => zw xs.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₁" => zw ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "T₁" => zw (xs ++ ys).length

private theorem chart_insert_unit_cast {X Y : List Obj} (h : X = Y) (b : (Z₀).L) (w : Wh X) :
    cast (congrArg Wh (congrArg (List.cons Z₀) h)) (b, w) = (b, cast (congrArg Wh h) w) := by
  subst Y
  rfl

private theorem chart_insert_unit_coords (u : (Z₀).L → ℂ) (xs ys : List (Cs.X pieceSort))
    (w : Wh T₁) :
    Su u xs.length (Wa W₁ V₁ (cast (congrArg Wh (Za xs ys)) w)).1 = GW u ys xs w ∧
    (Wa W₁ V₁ (cast (congrArg Wh (Za xs ys)) w)).2 = GD ys xs w := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨b, w⟩ := w
    have h := chart_insert_unit_cast M xfer roots conj keep positive d hpc (Za xs ys) b w
    rw [h]
    exact ⟨congrArg (fun c => u b * c) (ih w).1, (ih w).2⟩

private theorem chart_insert_unit_apply {U V : List Obj}
    (v : Wh U → ℂ) (y : LL k V → ℂ) (a : Fin k) (w : Wh (U ++ V)) :
    (LP (VC U (chartPure UN v)) (1 : Matrix (LL k V) (LL k V) ℂ) *ᵥ y) (a,w) =
      v (Wa U V w).1 * y (a, (Wa U V w).2) := by
  rw [chart_vecCol_pure, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [liftWordProd_one_right_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  simp
  change (∑ i : Fin k, ∑ l : Wh V, if (Wa U V w).2 = l then
    (if a = i then v (Wa U V w).1 * y (i,l) else 0) else 0) = _
  simp

/-- Multiplying a column by the unprojected unit on the left inserts its
letter weights in the initial segment. -/
theorem chart_insert_unit (u : (Z₀).L → ℂ) (xs ys : List (Cs.X pieceSort))
    (x' : Matrix (LL k V₁) (LL k []) ℂ) :
    Uv ((LP (VC W₁ (chartPure UN (Su u xs.length))) x').submatrix ((Ka) xs ys) id) =
      Iu u [] xs ys (Uv x') := by
  rw [liftWordProd_split, liftWordProd_nil_left]
  funext ⟨a,w⟩
  change ((_ * x') *ᵥ (fun p => UN p.1)) (liftCast M xfer roots conj keep positive d hpc
    (Za xs ys) (a, w)) = GW u ys xs w * Uv x' (a, GD ys xs w)
  rw [liftCast_mk, ← Matrix.mulVec_mulVec, chart_insert_unit_apply]
  obtain ⟨h₁, h₂⟩ := chart_insert_unit_coords M xfer roots conj keep positive d lxfer hpc u xs ys w
  change Su u xs.length (Wa W₁ V₁ (cast (congrArg Wh (Za xs ys)) w)).1 *
    Uv x' (a, (Wa W₁ V₁ (cast (congrArg Wh (Za xs ys)) w)).2) = _
  rw [h₁, h₂]

private theorem chart_insert_unit_absorb (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) {U V T : List Obj} (h : T = U ++ V)
    (A : Matrix (LL k T) (LL k T) ℂ) (F : Matrix (LL k U) (LL k U) ℂ)
    (G : Matrix (LL k V) (LL k V) ℂ)
    (ha : A.submatrix (Equiv.cast (congrArg (LL k) h)).symm (Equiv.cast (congrArg (LL k) h)).symm = LP F G)
    (hf : F ∈ (Kc e).maps U U) (hg : G ∈ (Kc e).maps V V) (hi : F * F = F)
    (v : LL k U → ℂ) (x : Matrix (LL k V) (LL k []) ℂ) :
    A * (LP (VC U (F *ᵥ v)) x).submatrix (Equiv.cast (congrArg (LL k) h)) id =
      A * (LP (VC U v) x).submatrix (Equiv.cast (congrArg (LL k) h)) id := by
  subst T
  let E : SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R :=
    ⟨e, hc, chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC⟩
  have hfb := SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hf
  have hgl := (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hg).1
  have hmul : LP F G * LP F (1 : Matrix (LL k V) (LL k V) ℂ) = LP F G := by
    rw [← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R F F G 1 hfb.2 hgl,
      hi, Matrix.mul_one]
  change A = LP F G at ha
  change A * LP (VC U (F *ᵥ v)) x = A * LP (VC U v) x
  rw [ha, chart_vecCol_mulVec M xfer roots conj keep positive d lxfer hpc R hfb.1,
    liftWordProd_split M xfer roots conj keep positive d lxfer hpc R (F * VC U v) x,
    liftWordProd_mul_one, Matrix.mul_assoc (LP F _), ← Matrix.mul_assoc (LP F G),
    hmul, ← liftWordProd_split]

/-- Projecting the first unit before insertion leaves its physical chart
unchanged. No condition on the second column is needed. -/
theorem chart_insert_unit_projected (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) (pT : Fin (xs ++ ys).length → PA)
    (happ : (DP e (xs ++ ys).length pT).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (τ.τ V₁ V₁ (DP f ys.length p')))
    (hP : DP e xs.length p * DP e xs.length p = DP e xs.length p)
    (hfac : ∀ v : LL k T₁ → ℂ, Ch e (xs ++ ys) (DP e (xs ++ ys).length pT *ᵥ v) =
      Ch e (xs ++ ys) v)
    (u : (Z₀).L → ℂ) (x' : Matrix (LL k V₁) (LL k []) ℂ) :
    Ch e (xs ++ ys) (Uv ((LP (VC W₁ (DP e xs.length p *ᵥ chartPure UN (Su u xs.length))) x').submatrix
      ((Ka) xs ys) id)) = Ch e (xs ++ ys) (Iu u [] xs ys (Uv x')) := by
  have hm := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O
    hc hC xs.length p
  have hm' := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O
    hf hF ys.length p'
  have h := chart_insert_unit_absorb M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    (Za xs ys) _ _ _ happ hm (τ.maps _ hm') hP (chartPure UN (Su u xs.length)) x'
  rw [← chart_insert_unit M xfer roots conj keep positive d lxfer hpc R u xs ys x']
  refine (hfac _).symm.trans (Eq.trans ?_ (hfac _))
  rw [mapUnitVec, mapUnitVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

end SymPlGH.Paper.Section15Steps
