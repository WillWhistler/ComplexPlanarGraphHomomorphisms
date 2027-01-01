module

public import SymPlGH.Paper.Section15Lemma1575SignedGlue
public import SymPlGH.Paper.Section15PiecesChartCloseUnitAppend

/-!
# Signed reading and trace for the empty word

The signed coordinates of the empty word form a singleton of parity zero.
The domain projection, product, and projected unit column all equal the
identity of the calculus there. Summing the coordinates gives the scalar
reading, and pairing with the unit gives its trace.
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

/-- The empty reading as a matrix on one even point. -/
def chartDualNilRead (I : Type) [Fintype I] : (I → ℂ) →ₗ[ℂ] Matrix Unit Unit ℂ where
  toFun a := Matrix.of fun _ _ => ∑ i, a i
  map_add' a b := by ext; simp [Finset.sum_add_distrib]
  map_smul' c a := by ext; simp [Finset.mul_sum]

private theorem chart_dual_nil_scalar {I : Type} [Fintype I] [DecidableEq I]
    (hc : Fintype.card I = 1) (par : I → ZMod 2) (hp : ∀ s, par s = 0)
    (sp : I ≃ I × I) (P M U : Matrix I I ℂ) (hP : P = 1) (hM : M = 1) (hU : U = 1) :
    Set.BijOn (chartDualNilRead I) (LinearMap.range (Matrix.toLin' P)) Set.univ ∧
    (∀ a b, chartDualNilRead I (M *ᵥ fun s => a (sp s).1 * b (sp s).2) =
      chartDualNilRead I a * chartDualNilRead I b) ∧
    (∀ a, chartDualNilRead I (parityOpS par *ᵥ a) =
      parityOpS (fun _ : Unit => 0) * chartDualNilRead I a * parityOpS (fun _ : Unit => 0)) ∧
    chartDualNilRead I (stringColOf U) = 1 ∧
    ∀ a : I → ℂ, 1 * (star (stringColOf U) ⬝ᵥ a) = (chartDualNilRead I a).trace := by
  subst P M U
  obtain ⟨t, ht⟩ := Fintype.card_eq_one_iff.mp hc
  have hsum (v : I → ℂ) : ∑ i, v i = v t :=
    Fintype.sum_eq_single t (fun i hi => absurd (ht i) hi)
  have ev (v : I → ℂ) : chartDualNilRead I v () () = v t := hsum v
  have hpar : parityOpS par = 1 := by
    unfold parityOpS
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    simp [hp]
  have hparU : parityOpS (fun _ : Unit => 0) = 1 := by
    unfold parityOpS
    rw [← Matrix.diagonal_one]
    congr 1
  have hu : stringColOf (1 : Matrix I I ℂ) = fun _ => 1 := by
    funext i
    simp [stringColOf, Matrix.one_apply]
  refine ⟨⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a _ b _ h
    have h' := congrArg (fun T : Matrix Unit Unit ℂ => T () ()) h
    rw [ev, ev] at h'
    exact funext fun i => by rw [ht i, h']
  · intro T _
    refine ⟨fun _ => T () (), ⟨fun _ => T () (), ?_⟩, ?_⟩
    · exact Matrix.one_mulVec _
    · ext ⟨⟩ ⟨⟩
      rw [ev]
  · intro a b
    ext ⟨⟩ ⟨⟩
    rw [Matrix.one_mulVec, ev, Matrix.mul_apply, Fintype.sum_unique]
    change a (sp t).1 * b (sp t).2 = chartDualNilRead I a () () * chartDualNilRead I b () ()
    rw [ht (sp t).1, ht (sp t).2, ev, ev]
  · intro a
    rw [hpar, hparU, Matrix.one_mulVec, Matrix.one_mul, Matrix.mul_one]
  · ext ⟨⟩ ⟨⟩
    rw [hu, ev, Matrix.one_apply_eq]
  · intro a
    rw [hu, Matrix.trace, Fintype.sum_unique]
    change 1 * (star (fun _ : I => (1 : ℂ)) ⬝ᵥ a) = chartDualNilRead I a () ()
    simp [dotProduct, ev, hsum]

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
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordLeft M xfer roots conj keep positive d lxfer hpc R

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

open SymPlGH.Evaluation.Odd.Codes

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UN" => (frobRegAlg R).unit

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPM" => strProdMap M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "oneV" => fun (c : Fin k → ℂ) (n : ℕ) (p : Fin n → PA) =>
  DP c n p *ᵥ chartPure UN (Su u n)

private theorem chart_dual_nil_prod (e : Fin k → ℂ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) :
    SPM e μ 0 = WL [] e := by
  have h : strProdMat M xfer roots conj keep positive d hpc μ 0 = (1 : Matrix (Wd []) (Wd []) ℂ) := by
    ext ⟨⟩ ⟨⟩
    rfl
  have h' := congrArg (fun B : Matrix (Wd []) (Wd []) ℂ =>
    WL [] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ B)) h
  rw [Matrix.one_kronecker_one, Matrix.mul_one] at h'
  exact h'

/-- The empty word has the even scalar reading. Its unit pairs with every
signed vector to give the trace of that vector's reading. -/
theorem chart_dual_nil (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (ω : CutSignedCoords (Kc e)) (p : Fin 0 → PA)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (Wd (zw 0)) (Wd (zw 0)) ℂ) (u : (Z₀).L → ℂ) :
    ReadingLawsSigned M xfer roots conj keep positive d lxfer hpc hper R e ω [] p μ Sw
      ((oneV) e 0 p) (SPM e μ 0) Unit (fun _ => 0) (chartDualNilRead (ω.S [])) ∧
    ∀ a : ω.S [] → ℂ, 1 * (star (stringColOf (ω.ω [] [] (VC [] ((oneV) e 0 p)))) ⬝ᵥ a) =
      (chartDualNilRead (ω.S []) a).trace := by
  have hid := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e []
  have hm : SPM e μ 0 = (Kc e).idm [] :=
    chart_dual_nil_prod M xfer roots conj keep positive d lxfer hpc R e μ
  have hu : VC [] ((oneV) e 0 p) = (Kc e).idm [] :=
    chart_close_unit_nil M xfer roots conj keep positive d lxfer hpc hper R O hc hC u p
  have hm' : SPM e μ 0 ∈ (Kc e).maps [] [] := by rw [hm]; exact hid
  have hu' : VC [] ((oneV) e 0 p) ∈ (Kc e).maps [] [] := by rw [hu]; exact hid
  obtain ⟨hbij, hmul, hpar, hunit, htrace⟩ := chart_dual_nil_scalar
    (omega_nil_card M xfer roots conj keep positive d lxfer hpc hper R e ω) (ω.par [])
    (omega_nil_par M xfer roots conj keep positive d lxfer hpc hper R e ω) (ω.split [] [])
    (ω.ω [] [] ((Kc e).idm [])) (ω.ω [] [] (SPM e μ 0)) (ω.ω [] [] (VC [] ((oneV) e 0 p)))
    (ω.id []) ((congrArg (ω.ω [] []) hm).trans (ω.id [])) ((congrArg (ω.ω [] []) hu).trans (ω.id []))
  exact ⟨⟨hid, hm', fun _ _ _ _ hv hw =>
    strProdMap_vecCol M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1 μ 0 hv hw,
    hbij, fun a _ b _ => hmul a b, hpar, ⟨hu', hunit⟩,
    fun z hz hfix => omega_col_mem_range ω hid hz hfix⟩, htrace⟩

end SymPlGH.Paper.Section15Steps
