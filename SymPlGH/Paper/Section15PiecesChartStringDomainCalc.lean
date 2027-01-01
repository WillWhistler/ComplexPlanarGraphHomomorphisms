module

public import SymPlGH.Paper.Section15PiecesChartStringDomainMem
public import SymPlGH.Paper.Section15Lemma1575StringProductMap

/-!
# Lemma 15.75 (T2e): the vectors of the product of the factors that are maps of the calculus

For a string of `n` letters at a cut `e` and the projection `P` onto the product `𝖣 = 𝖠₁ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠_n` of the
factors of its letters (`stringDomainProj`, `stringDomain`):

* `vecCol_mapUnitVec_of_mem_cutLiftCalc`: a map of the calculus at a central cut from the unit is the column of its
  vector, its value at the unit;
* `stringDomain_vecCol_of_map`: for a map `h` of the calculus from the unit into the word of the string, the vector of
  `P h` lies in `𝖣`, and its column is the map `P h` of the calculus;
* `stringDomain_vecCol_of_fixed`: a map `h` of the calculus from the unit with `P h = h` has its vector in `𝖣`, with
  the column `h`;
* `stringDomain_leftActions_comm_of_vecCol_mem`: the vectors of `𝖣` whose columns are maps of the calculus have equal
  left and right actions of `𝒩`; so if all vectors of `𝖣` have this property, the left actions of `𝒩` commute on `𝖣`.
  The operators with a vector are those passed by the lifts.

Paper: Lemma 15.75 (T2e), the proof, *the algebra of a string*.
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
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "vc" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dm" => stringDomain M xfer roots conj keep positive d lxfer hpc R

/-- **A map of the calculus at a central cut from the unit is the column of its vector**, its value at the unit. -/
theorem vecCol_mapUnitVec_of_mem_cutLiftCalc {e : Fin k → ℂ} (hcen : RegAlgCentral (frobRegAlg R) e)
    {U : List Obj} {h : Matrix (LL k U) (LL k []) ℂ}
    (hh : h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] U) :
    vc U (mapUnitVec M xfer roots conj keep positive d lxfer hpc R h) = h :=
  vecCol_unit_eq M xfer roots conj keep positive d lxfer hpc R h
    (cutLiftCalc_comm_wordLeft M xfer roots conj keep positive d lxfer hpc hper R hcen hh)

/-- **The vector of `P h` lies in the product of the factors, with the column `P h`, a map of the calculus**
(Lemma 15.75 (T2e)): for a map `h` of the calculus at the cut `e` from the unit into the word of a string of `n`
letters, and `P` the projection onto the product `𝖣` of the factors of the letters. -/
theorem stringDomain_vecCol_of_map (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ) {h : Matrix (LL k (zw n)) (LL k []) ℂ}
    (hh : h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw n)) :
    mapUnitVec M xfer roots conj keep positive d lxfer hpc R (Pr e n p * h) ∈ Dm e n p ∧
      vc (zw n) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R (Pr e n p * h)) = Pr e n p * h ∧
      Pr e n p * h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw n) := by
  have hm : Pr e n p * h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw n) :=
    cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hh
      (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC n p)
  refine ⟨⟨mapUnitVec M xfer roots conj keep positive d lxfer hpc R h, ?_⟩,
    vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hc.1 hm, hm⟩
  change Pr e n p *ᵥ (h *ᵥ _) = (Pr e n p * h) *ᵥ _
  rw [Matrix.mulVec_mulVec]

/-- **A map of the calculus from the unit fixed by `P` has its vector in the product of the factors, with the
column the map** (Lemma 15.75 (T2e)). -/
theorem stringDomain_vecCol_of_fixed (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ) {h : Matrix (LL k (zw n)) (LL k []) ℂ}
    (hh : h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw n))
    (hP : Pr e n p * h = h) :
    mapUnitVec M xfer roots conj keep positive d lxfer hpc R h ∈ Dm e n p ∧
      vc (zw n) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R h) = h := by
  have H := stringDomain_vecCol_of_map M xfer roots conj keep positive d lxfer hpc hper R O hc hC n p hh
  rw [hP] at H
  exact ⟨H.1, H.2.1⟩

include hper in
/-- **The product of the factors is closed under the left actions of `𝒩`.** -/
theorem stringDomain_wordLeft_mem (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ) (z : Fin k → ℂ) {v : LL k (zw n) → ℂ}
    (hv : v ∈ Dm e n p) : Lf (zw n) z *ᵥ v ∈ Dm e n p := by
  obtain ⟨x, rfl⟩ := hv
  refine ⟨Lf (zw n) z *ᵥ x, ?_⟩
  have hcomm := cutLiftCalc_comm_wordLeft M xfer roots conj keep positive d lxfer hpc hper R hc.1
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC n p) z
  change Pr e n p *ᵥ (Lf (zw n) z *ᵥ x) = Lf (zw n) z *ᵥ (Pr e n p *ᵥ x)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm]

/-- **On the vectors of the product of the factors that are maps of the calculus the left actions of `𝒩` commute**
(Lemma 15.75 (T2e)): if the columns of `v` and of `z v` are maps of the calculus from the unit, then
`z (w v) = w (z v)`, the right action of `w` agreeing with its left action on both. -/
theorem vecCol_mem_leftActions_comm {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e) {U : List Obj}
    {v : LL k U → ℂ} (z w : Fin k → ℂ)
    (hv : vc U v ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] U)
    (hzv : vc U (Lf U z *ᵥ v) ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] U) :
    Lf U z *ᵥ (Lf U w *ᵥ v) = Lf U w *ᵥ (Lf U z *ᵥ v) := by
  have h1 := (cutLiftCalc_unit_actions M xfer roots conj keep positive d lxfer hpc hper R he hv).1 w
  have h2 := (cutLiftCalc_unit_actions M xfer roots conj keep positive d lxfer hpc hper R he hzv).1 w
  rw [← h1, ← h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R U z w]

/-- **If the column of every vector of the product of the factors is a map of the calculus, the left actions of `𝒩`
commute on the product** (Lemma 15.75 (T2e); the vectors are those of the operators passed by the lifts). -/
theorem stringDomain_leftActions_comm_of_vecCol_mem (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ)
    (hall : ∀ v ∈ Dm e n p,
      vc (zw n) v ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw n))
    {v : LL k (zw n) → ℂ} (hv : v ∈ Dm e n p) (z w : Fin k → ℂ) :
    Lf (zw n) z *ᵥ (Lf (zw n) w *ᵥ v) = Lf (zw n) w *ᵥ (Lf (zw n) z *ᵥ v) :=
  vecCol_mem_leftActions_comm M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 z w (hall v hv)
    (hall _ (stringDomain_wordLeft_mem M xfer roots conj keep positive d lxfer hpc hper R O hc hC n p z hv))

end SymPlGH.Paper.Section15Steps
