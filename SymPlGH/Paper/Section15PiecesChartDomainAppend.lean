module

public import SymPlGH.Paper.Section15PiecesChartStringDomainMem
public import SymPlGH.Paper.Section15PiecesT3_1572OmegaGap
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsCalc

/-!
# Domains of concatenated strings of charts

The empty string contributes the identity at the cut. For a nonempty
string the first letter may be split off on either side of concatenation.
The resulting projection fixes products of maps from the unit fixed by
the two factors.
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

/-- Concatenate the pair labels of two strings in their original order. -/
def chartAppendPairs {α β : Type} :
    (xs ys : List α) → (Fin xs.length → β) → (Fin ys.length → β) → Fin (xs ++ ys).length → β
  | [], _, _, p' => p'
  | _ :: xs, ys, p, p' => Fin.cons (α := fun _ => β) (p 0)
      (chartAppendPairs xs ys (fun t => p t.succ) p')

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
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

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
local notation "Qd" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordLeft M xfer roots conj keep positive d lxfer hpc R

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

private theorem chart_domain_append_cons (B : Obj) {V W T : List Obj}
    (h : T = V ++ W) (h' : [B] ++ T = ([B] ++ V) ++ W)
    (F : Matrix (LL k [B]) (LL k [B]) ℂ)
    (G : Matrix (LL k V) (LL k V) ℂ) (H : Matrix (LL k W) (LL k W) ℂ)
    (A : Matrix (LL k T) (LL k T) ℂ)
    (ha : A.submatrix (Equiv.cast (congrArg (LL k) h)).symm (Equiv.cast (congrArg (LL k) h)).symm = LP G H) :
    (LP F A).submatrix (Equiv.cast (congrArg (LL k) h')).symm (Equiv.cast (congrArg (LL k) h')).symm =
      LP (LP F G) H := by
  subst T
  change A = LP G H at ha
  rw [ha, liftWordProd_assoc, submatrix_wordAssoc_single]
  rfl

include hper in
/-- The domain of a concatenation is the balanced product of its two domains in the split coordinates. -/
theorem chart_domain_append (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ} (hc : Cp e) (hC : NC O e)
    (xs ys : List (Cs.X pieceSort)) (p : Fin xs.length → PA) (p' : Fin ys.length → PA) :
    (DP e (xs ++ ys).length (chartAppendPairs xs ys p p')).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (DP e ys.length p') := by
  induction xs with
  | nil =>
    change DP e ys.length p' = LP (WL [] e) (DP e ys.length p')
    rw [liftWordProd_split, ← wordLeft_append, liftWordProd_nil_left]
    exact (cutLiftCalc_cut_mul M xfer roots conj keep positive d lxfer hpc hper R hc.2.1
      (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC ys.length p')).symm
  | cons x xs ih =>
    have ih' := ih (fun t => p t.succ)
    have h := chart_domain_append_cons M xfer roots conj keep positive d lxfer hpc R Z₀
      (Za xs ys) (Za (x :: xs) ys) ((Qd e (p 0).1 (p 0).2).submatrix (sL Z₀) (sL Z₀))
      (DP e xs.length fun t => p t.succ) (DP e ys.length p')
      (DP e (xs ++ ys).length (chartAppendPairs xs ys (fun t => p t.succ) p')) ih'
    change (DP e ((xs ++ ys).length + 1)
      (Fin.cons (α := fun _ => PA) (p 0) (chartAppendPairs xs ys (fun t => p t.succ) p'))).submatrix
        ((Ka) (x :: xs) ys).symm ((Ka) (x :: xs) ys).symm =
      LP (DP e (xs.length + 1) p) (DP e ys.length p')
    rw [stringDomainProj, stringDomainProj]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact h

private theorem chart_domain_prod_cast (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) {U V T : List Obj} (h : T = U ++ V)
    {u : Matrix (LL k U) (LL k []) ℂ} {v : Matrix (LL k V) (LL k []) ℂ}
    (hu : u ∈ (Kc e).maps [] U) (hv : v ∈ (Kc e).maps [] V) :
    (LP u v).submatrix (Equiv.cast (congrArg (LL k) h)) id ∈ (Kc e).maps [] T := by
  subst T
  exact cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1
    (chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC) hu hv

/-- The product of maps from the unit, written on the concatenated string, is a map at the cut. -/
theorem chart_domain_append_mem (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ} (hc : Cp e) (hC : NC O e)
    (xs ys : List (Cs.X pieceSort))
    {u : Matrix (LL k (zw xs.length)) (LL k []) ℂ} {v : Matrix (LL k (zw ys.length)) (LL k []) ℂ}
    (hu : u ∈ (Kc e).maps [] (zw xs.length)) (hv : v ∈ (Kc e).maps [] (zw ys.length)) :
    (LP u v).submatrix ((Ka) xs ys) id ∈ (Kc e).maps [] (zw (xs ++ ys).length) :=
  chart_domain_prod_cast M xfer roots conj keep positive d lxfer hpc hper R O hc hC (Za xs ys) hu hv

private theorem chart_domain_fix_cast (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) {U V T : List Obj} (h : T = U ++ V)
    (A : Matrix (LL k T) (LL k T) ℂ) (F : Matrix (LL k U) (LL k U) ℂ)
    (G : Matrix (LL k V) (LL k V) ℂ)
    (hA : A.submatrix (Equiv.cast (congrArg (LL k) h)).symm (Equiv.cast (congrArg (LL k) h)).symm = LP F G)
    (hG : G ∈ (Kc e).maps V V)
    {u : Matrix (LL k U) (LL k []) ℂ} {v : Matrix (LL k V) (LL k []) ℂ}
    (hu : u ∈ (Kc e).maps [] U) (hfu : F * u = u) (hgv : G * v = v) :
    A * (LP u v).submatrix (Equiv.cast (congrArg (LL k) h)) id =
      (LP u v).submatrix (Equiv.cast (congrArg (LL k) h)) id := by
  subst T
  let E : SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R :=
    ⟨e, hc, chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC⟩
  have hur := (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hu).2
  have hgl := (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hG).1
  change A = LP F G at hA
  change A * LP u v = LP u v
  rw [hA, ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R F u G v hur hgl, hfu, hgv]

/-- The concatenated projection fixes the product of maps fixed by the respective projections. -/
theorem chart_domain_append_fix (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ} (hc : Cp e) (hC : NC O e)
    (xs ys : List (Cs.X pieceSort)) (p : Fin xs.length → PA) (p' : Fin ys.length → PA)
    {u : Matrix (LL k (zw xs.length)) (LL k []) ℂ} {v : Matrix (LL k (zw ys.length)) (LL k []) ℂ}
    (hu : u ∈ (Kc e).maps [] (zw xs.length)) (_hv : v ∈ (Kc e).maps [] (zw ys.length))
    (hfixu : DP e xs.length p * u = u) (hfixv : DP e ys.length p' * v = v) :
    DP e (xs ++ ys).length (chartAppendPairs xs ys p p') * (LP u v).submatrix ((Ka) xs ys) id =
      (LP u v).submatrix ((Ka) xs ys) id :=
  chart_domain_fix_cast M xfer roots conj keep positive d lxfer hpc hper R O hc hC (Za xs ys) _ _ _
    (chart_domain_append M xfer roots conj keep positive d lxfer hpc hper R O hc hC xs ys p p')
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC ys.length p')
    hu hfixu hfixv

/-- When the second projection is carried from another cut, the product with the
carried map is still fixed. The labels of the full string may be given independently. -/
theorem chart_domain_append_fix_tau (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) (pT : Fin (xs ++ ys).length → PA)
    (happ : (DP e (xs ++ ys).length pT).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (τ.τ (zw ys.length) (zw ys.length) (DP f ys.length p')))
    {u : Matrix (LL k (zw xs.length)) (LL k []) ℂ} {v : Matrix (LL k (zw ys.length)) (LL k []) ℂ}
    (hu : u ∈ (Kc e).maps [] (zw xs.length)) (hv : v ∈ (Kc f).maps [] (zw ys.length))
    (hfixu : DP e xs.length p * u = u) (hfixv : DP f ys.length p' * v = v) :
    DP e (xs ++ ys).length pT * (LP u (τ.τ [] (zw ys.length) v)).submatrix ((Ka) xs ys) id =
      (LP u (τ.τ [] (zw ys.length) v)).submatrix ((Ka) xs ys) id := by
  have hp := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hf hF ys.length p'
  refine chart_domain_fix_cast M xfer roots conj keep positive d lxfer hpc hper R O hc hC (Za xs ys)
    _ _ _ happ (τ.maps _ hp) hu hfixu ?_
  rw [← τ.comp v _ hv hp, hfixv]

end SymPlGH.Paper.Section15Steps
