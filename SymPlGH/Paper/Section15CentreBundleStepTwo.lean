module

public import SymPlGH.Paper.Section15CentreBundleSlices
public import SymPlGH.Paper.Section15StepsLiftsPsiLoopHat

/-!
# Lemma 15.69, the first count: a matrix of the dual leg as a vector of the host

A matrix `K` of the dual leg `Vᵛ` acts on the cut leg `H = r(p_c)(𝒩 ⊗ Vᵛ)` as the contraction `B_z = β(· ⊗ E z)`
with the vector `z₀ = p_c ⊗ vec(Kᵀ)` of the host: `Q (1 ⊗ K) Q = √c B_{z₀}`, `Q` the cut of the leg at the place
(`legHs_sandwich_eq_hostAct`). This holds for every `K`, also off the chart: before the cut by the host, the
contraction with `p_c ⊗ vec(A)` is `c^{-1/2} ρ(A) Q`, `ρ(A)` the right action of `A` on the letter `Vᵛ`
(`slotAt_capCon_place`). A vector `w` of the host returning to the place is `p_c ⊗ vec(N_w)`, `N_w` its matrix read
by `𝟙^*` on the lists (`hostLegMat`), and the lists read by `𝟙^*` on both sides of `B_w` give its transpose:
`√c U^* B_w U = N_wᵀ`, `U = 𝟙 ⊗ ·` (`hostBlock_dualLeg_transpose`).

With the blocks `s_{a a'}` of the passage of the host through the object, the map of the slices of the labels of a
lift on the dual leg is then, in closed form (`liftDualSlices_channel_closed`),

  `Σ_t σ_t K σ_t^* = |α|² Σ_{a, a'} x̂_aᵀ N_{a a'}ᵀ conj(x̂_{a'})`,  `N_{a a'} = N_{s_{a a'} z₀}`,

that is `(Σ_t σ_t K σ_t^*)ᵀ = |α|² Σ_{a, a'} x̂_{a'}^* N_{a a'} x̂_a` (`liftDualSlices_channel_closed_transpose`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Read

variable {q : ℕ}

/-- A matrix of `V` read on the letter `strType q [false]`. -/
def legRead (A : Matrix (Fin q) (Fin q) ℂ) : Matrix (strType q [false]) (strType q [false]) ℂ :=
  Matrix.of fun i j => A i.1 j.1

/-- A matrix of the letter `strType q [false]` read on `Fin q`. -/
def vdMat (K : Matrix (strType q [false]) (strType q [false]) ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun a b => K (a, ()) (b, ())

theorem sum_strFalse (f : strType q [false] → ℂ) : ∑ i, f i = ∑ a : Fin q, f (a, ()) := by
  rw [sum_strCons]
  exact Finset.sum_congr rfl fun a _ => sum_strNil _

theorem legRead_mul (A B : Matrix (Fin q) (Fin q) ℂ) : legRead A * legRead B = legRead (A * B) := by
  ext i j
  simp only [legRead, Matrix.mul_apply, Matrix.of_apply]
  rw [sum_strFalse]

theorem legRead_transpose (A : Matrix (Fin q) (Fin q) ℂ) : (legRead A)ᵀ = legRead Aᵀ := by
  ext i j
  rfl

theorem legRead_conjTranspose (A : Matrix (Fin q) (Fin q) ℂ) : (legRead A)ᴴ = legRead Aᴴ := by
  ext i j
  rfl

theorem legRead_smul (x : ℂ) (A : Matrix (Fin q) (Fin q) ℂ) : x • legRead A = legRead (x • A) := by
  ext i j
  rfl

theorem legRead_sum {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin q) (Fin q) ℂ) :
    ∑ k ∈ s, legRead (A k) = legRead (∑ k ∈ s, A k) := by
  ext i j
  simp only [legRead, Matrix.sum_apply, Matrix.of_apply]

theorem vdMat_legRead (A : Matrix (Fin q) (Fin q) ℂ) : vdMat (legRead A) = A := by
  ext a b
  rfl

theorem legRead_vdMat (K : Matrix (strType q [false]) (strType q [false]) ℂ) : legRead (vdMat K) = K := by
  ext i j
  rfl

theorem trace_legRead (A : Matrix (Fin q) (Fin q) ℂ) : (legRead A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, legRead, Matrix.of_apply]
  rw [sum_strFalse]

end Read

section Blocks

variable {R A Xo : Type} [Fintype A] [Fintype Xo]

/-- The column block of a map out of `A ⊗ X` at a point `x` of `X`. -/
def blockCol (Z : Matrix R (A × Xo) ℂ) (x : Xo) : Matrix R A ℂ := Matrix.of fun r a => Z r (a, x)

/-- The block of a map of `A ⊗ X` at two points of `X`. -/
def blockOf (B : Matrix (A × Xo) (A × Xo) ℂ) (x x' : Xo) : Matrix A A ℂ := Matrix.of fun a a' => B (a, x) (a', x')

/-- **A sandwich in blocks**: `Z B Z^* = Σ_{x, x'} Z_x B_{x x'} Z_{x'}^*`. -/
theorem blocks_sandwich (Z : Matrix R (A × Xo) ℂ) (B : Matrix (A × Xo) (A × Xo) ℂ) :
    Z * B * Zᴴ = ∑ x, ∑ x', blockCol Z x * blockOf B x x' * (blockCol Z x')ᴴ := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.conjTranspose_apply,
    blockCol, blockOf, Finset.sum_mul]
  -- both sides are the sum over `(a', x', a, x)` in two orders
  conv_lhs => enter [2, a', 2, x']; rw [Finset.sum_comm]
  conv_lhs => enter [2, a']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

end Blocks

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "Pm" => legMs (q := q) sort pc
local notation "rtci" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ))

/-- **The concatenation with `𝟙 ⊗ e_j` on the right**: `ε(x ⊗ (𝟙 ⊗ e_j)) = x ⊗ e_j` (the unit law of the
concatenation on the second list). -/
theorem conc_legBasis_right (x : Gm → ℂ) (j : Fin q) :
    εE *ᵥ (fun r : Gm × Gh => x r.1 * legBasis (M := M) (sort := sort) (Tb := [false]) (j, ()) r.2) =
      fun p => x (p.1, (p.2.1, ())) * if p.2.2 = ((j, ()) : strType q [false]) then 1 else 0 := by
  funext ⟨g, t⟩
  show (strConcat (shoreKindCharts M) sort [true] [false] *ᵥ _) (g, t) = _
  rw [strConcat_mulVec_apply]
  refine (sum_adjRight_single_mulVec_const (F := shoreFamily M) (Y := strType q [true]) sort
    ((shoreKindCharts M).strCarrier [true])
    (fun r => x r * if (strAppendEquiv (q := q) [true] [false] t).2 = ((j, ()) : strType q [false]) then 1 else 0)
    _).trans ?_
  rfl

/-- **`p_c ⊗ vec(A)` as a combination of concatenations**:
`p_c ⊗ vec(A) = Σ_{i j} A_{i j} ε((p_c ⊗ e_i) ⊗ (𝟙 ⊗ e_j))`, `p_c ⊗ e_i = P(𝟙 ⊗ e_i)`. -/
theorem place_vec_decomp (A : Matrix (Fin q) (Fin q) ℂ) :
    (fun p : Eh => pc p.1 * A p.2.1 p.2.2.1) = ∑ i : Fin q, ∑ j : Fin q, A i j •
      (εE *ᵥ fun r : Gm × Gh => (Pm *ᵥ legBasis (M := M) (sort := sort) (Tb := [true]) (i, ())) r.1 *
        legBasis (M := M) (sort := sort) (Tb := [false]) (j, ()) r.2) := by
  funext p
  obtain ⟨g, t⟩ := p
  simp only [conc_legBasis_right, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hP : ∀ i : Fin q, (Pm *ᵥ legBasis (M := M) (sort := sort) (Tb := [true]) (i, ())) (g, (t.1, ())) =
      pc g * if t.1 = i then 1 else 0 := by
    intro i
    rw [show Pm = adjLeft (Y := strType q [true]) (shoreFamily M) sort pc from rfl, adjLeft_legBasis]
    by_cases h : t.1 = i
    · subst h; simp
    · simp only [ite_eq_right h]
      rw [ite_eq_right]
      intro hh
      exact h (congrArg Prod.fst hh)
  simp only [hP]
  have ht : ∀ j : Fin q, (t.2 = ((j, ()) : strType q [false])) ↔ t.2.1 = j := by
    intro j
    constructor
    · intro h; rw [h]
    · intro h; show (t.2.1, t.2.2) = (j, ()); rw [h]; rfl
  simp only [ht]
  rw [Finset.sum_eq_single t.1 (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]) (by simp),
    Finset.sum_eq_single t.2.1 (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [ite_true, mul_one]
  ring

/-- The contraction on `h ⊗ ε((p_c ⊗ e_i) ⊗ (𝟙 ⊗ e_j))`: `c^{-1/2} (Q h)_i ⊗ e_j`. -/
theorem capCon_place_legBasis (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (h : Gh → ℂ) (i j : Fin q) :
    capCon M sort pc c *ᵥ (fun p => h p.1 * (εE *ᵥ fun r : Gm × Gh =>
        (Pm *ᵥ legBasis (M := M) (sort := sort) (Tb := [true]) (i, ())) r.1 *
          legBasis (M := M) (sort := sort) (Tb := [false]) (j, ()) r.2) p.2) =
      fun o => (rtci * (Qh *ᵥ h) (o.1, (i, ()))) * if o.2 = (j, ()) then 1 else 0 := by
  rw [capCon_mulVec, adjLeft_legBasis]
  funext o
  congr 2
  have e := congrFun (normCapN_nil (M := M) (sort := sort) (pc := pc) (c := c)
    (fun r : Gh × Gm => h r.1 * (Pm *ᵥ legBasis (M := M) (sort := sort) (Tb := [true]) (i, ())) r.2)) o.1
  simp only [Pi.smul_apply, smul_eq_mul] at e
  rw [e, legCap_cutP_vec hQi hPi, legCap_legBasis hQi h i]

/-- **The contraction with `p_c ⊗ vec(A)`, before the cut by the host** (Lemma 15.69): `β(· ⊗ (p_c ⊗ vec A)) =
c^{-1/2} ρ(A) Q`, `ρ(A)` the right action of `A` on the letter `Vᵛ`. -/
theorem slotAt_capCon_place (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (A : Matrix (Fin q) (Fin q) ℂ) :
    slotAt (capCon M sort pc c) (fun p : Eh => pc p.1 * A p.2.1 p.2.2.1) = rtci • (vdualAct (G := Gs) A * Qh) := by
  refine Matrix.ext_of_mulVec_single fun x => ?_
  set h := (Pi.single x (1 : ℂ) : Gh → ℂ) with hh
  rw [place_vec_decomp, slotAt_mulVec]
  have e2 : (fun p : Gh × Eh => h p.1 * (∑ i : Fin q, ∑ j : Fin q, A i j •
      (εE *ᵥ fun r : Gm × Gh => (Pm *ᵥ legBasis (M := M) (sort := sort) (Tb := [true]) (i, ())) r.1 *
        legBasis (M := M) (sort := sort) (Tb := [false]) (j, ()) r.2)) p.2) =
      ∑ i : Fin q, ∑ j : Fin q, A i j • fun p : Gh × Eh => h p.1 * (εE *ᵥ fun r : Gm × Gh =>
        (Pm *ᵥ legBasis (M := M) (sort := sort) (Tb := [true]) (i, ())) r.1 *
          legBasis (M := M) (sort := sort) (Tb := [false]) (j, ()) r.2) p.2 := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e2]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, capCon_place_legBasis hQi hPi]
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  funext o
  obtain ⟨g, j', u⟩ := o
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hr : (vdualAct (G := Gs) A *ᵥ (Qh *ᵥ h)) (g, (j', u)) = ∑ i : Fin q, A i j' * (Qh *ᵥ h) (g, (i, ())) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [vdualAct, Matrix.of_apply, ite_mul, zero_mul]
    rw [Finset.sum_eq_single g (fun b _ hb => Finset.sum_eq_zero fun _ _ => ite_eq_right (Ne.symm hb)) (by simp)]
    simp only [↓reduceIte]
    exact sum_strFalse _
  rw [hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j' (fun j _ hj => by
      rw [ite_eq_right (fun hh => hj (congrArg Prod.fst hh).symm), mul_zero, mul_zero]) (by simp)]
  split_ifs with hh
  · ring
  · exact absurd rfl hh

/-- **The action of a vector of the host on `H` is cut on the left**: `B_z = Q β(· ⊗ z)`. -/
theorem hostActH_eq_cut (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (z : Eh → ℂ) :
    hostActH M sort pc c z = Qh * slotAt (capCon M sort pc c) z := by
  have h := congrArg (fun X => slotAt X z) (capCon_cut (M := M) (sort := sort) (pc := pc) (c := c) hQi hPi)
  rw [slotAt_mul_kron, Matrix.mul_one, slotAt_mul_left] at h
  exact h

theorem sqrt_mul_inv_sqrt (hc : 0 < c) : ((Real.sqrt c : ℝ) : ℂ) * rtci = 1 := by
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', Complex.ofReal_one]

end Shores

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ} {c : ℝ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Vd" => strType q [false]
local notation "Eh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) bundleSort pc (padded [])
local notation "Qh" => legHs (shoreKindCharts M) bundleSort pc
local notation "Pm" => legMs (q := q) bundleSort pc
local notation "rtci" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ))

/-- **The matrix of a vector of the host read on the lists by `𝟙^*`**: `N_w(a, b) = Σ_g w(g, (a, b))`, so that a
vector returning to the place is `p_c ⊗ vec(N_w)`. -/
def hostLegMat (w : Eh → ℂ) : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun a b => ∑ g : G, w (g, (a, (b, ())))

/-- **A matrix of the dual leg on `H` as a vector of the host** (Lemma 15.69): for every matrix `K` of `Vᵛ`,
`Q (1 ⊗ K) Q = √c B_{z₀}`, `z₀ = p_c ⊗ vec(Kᵀ)`. -/
theorem legHs_sandwich_eq_hostAct (hc : 0 < c) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (K : Matrix Vd Vd ℂ) :
    Qh * ((1 : Matrix G G ℂ) ⊗ₖ K) * Qh =
      ((Real.sqrt c : ℝ) : ℂ) • hostActH M bundleSort pc c (dualLegHostVec (M := M) pc (vdMat K)) := by
  have hz : dualLegHostVec (M := M) pc (vdMat K) = fun p => pc p.1 * (vdMat K)ᵀ p.2.1 p.2.2.1 := rfl
  have hv : (vdualAct (vdMat K)ᵀ : Matrix (G × Vd) (G × Vd) ℂ) = (1 : Matrix G G ℂ) ⊗ₖ K := by
    ext ⟨g, j⟩ ⟨g', i⟩
    simp only [vdualAct, vdMat, Matrix.of_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp; rfl
  rw [hostActH_eq_cut hQi hPi, hz, slotAt_capCon_place hQi hPi, hv, Matrix.mul_smul, smul_smul,
    sqrt_mul_inv_sqrt hc, one_smul, Matrix.mul_assoc]

/-- **A place of the bundle is a point**: `p_c = e_{g₀}`. -/
theorem place_bundle_single (hpc : IsPlace M bundleSort pc) : ∃ g₀ : G, pc = Pi.single g₀ 1 := by
  obtain ⟨lnum, rnum, hl, hr, a, b, -, -, rfl⟩ := hpc
  have hl0 : lnum = 0 := by
    fin_cases lnum
    · rfl
    · exact absurd hl (by decide)
  have hr1 : rnum = 1 := by
    fin_cases rnum
    · exact absurd hr (by decide)
    · rfl
  subst hl0 hr1
  have hlt : (0 : Fin 2) < 1 := by decide
  let z₀ : G := fun i => Fin.cases (motive := fun i => (shoreFamily M).X (bundleSort i)) a
    (fun j => Fin.cases (motive := fun j => (shoreFamily M).X (bundleSort j.succ)) b (fun k => k.elim0) j) i
  have h0 : z₀ 0 = a := rfl
  have h1 : z₀ 1 = b := rfl
  refine ⟨z₀, funext fun z => ?_⟩
  rw [place_apply (F := shoreFamily M) (sort := bundleSort) hlt a b z, Pi.single_apply]
  by_cases hz : z = z₀
  · rw [ite_eq_left hz, hz, h0, h1]
    simp
  · rw [ite_eq_right hz]
    by_cases ha : z 0 = a
    · by_cases hb : z 1 = b
      · exact absurd (bundleTup_ext z z₀ (ha.trans h0.symm) (hb.trans h1.symm)) hz
      · simp [hb]
    · simp [ha]

/-- **A vector of the host returning to the place is `p_c ⊗ vec(N_w)`.** -/
theorem returning_eq_place_vec (hpc : IsPlace M bundleSort pc) (w : Eh → ℂ) (hw : E *ᵥ w = w) :
    w = fun p => pc p.1 * hostLegMat w p.2.1 p.2.2.1 := by
  obtain ⟨hp, -, -, -, -, -⟩ := isPlace_letterFacts M bundleSort pc hpc
  have hM := shoreFamily_mixedLiteral (M := M)
  have hl : adjLeft (Y := strType q (padded [])) (shoreFamily M) bundleSort pc *ᵥ w = w := by
    conv_lhs => rw [← hw]
    rw [Matrix.mulVec_mulVec]
    show (adjLeft (shoreFamily M) bundleSort pc * (adjLeft (shoreFamily M) bundleSort pc *
      adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier (padded [])) pc)) *ᵥ w = w
    rw [← Matrix.mul_assoc, ← adjLeft_mul, hp]
    exact hw
  obtain ⟨g₀, hg₀⟩ := place_bundle_single hpc
  have hw0 : ∀ g t, w (g, t) = if g = g₀ then w (g₀, t) else 0 := by
    intro g t
    have e := congrFun hl (g, t)
    rw [← e, hg₀]
    simp only [adjLeft, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      listLeft_single_bundle hM, Matrix.one_apply]
    by_cases hg : g = g₀
    · subst hg
      simp only [true_and, ite_true]
      rw [Finset.sum_eq_single g (fun g' _ hg' => Finset.sum_eq_zero fun t' _ => by simp [hg']) (by simp)]
      simp
    · simp [hg]
  funext ⟨g, t⟩
  have hsum : hostLegMat w t.1 t.2.1 = w (g₀, t) := by
    simp only [hostLegMat, Matrix.of_apply]
    rw [Finset.sum_eq_single g₀ (fun g' _ hg' => by rw [hw0, ite_eq_right hg']) (by simp)]
    rfl
  rw [hsum, hw0, hg₀, Pi.single_apply]
  split_ifs <;> simp

/-- The action of a returning vector on `H` without the cut on the left: `B_w = c^{-1/2} ρ(N_w) Q`. -/
theorem hostActH_returning (hpc : IsPlace M bundleSort pc) (w : Eh → ℂ) (hw : E *ᵥ w = w) :
    hostActH M bundleSort pc c w = rtci • ((vdualAct (hostLegMat w) : Matrix (G × Vd) (G × Vd) ℂ) * Qh) := by
  obtain ⟨-, -, -, hQi, -, hPi⟩ := isPlace_letterFacts M bundleSort pc hpc
  have hw' := returning_eq_place_vec hpc w hw
  show slotAt (capCon M bundleSort pc c) (E *ᵥ w) = _
  rw [hw]
  calc slotAt (capCon M bundleSort pc c) w
      = slotAt (capCon M bundleSort pc c) (fun p => pc p.1 * hostLegMat w p.2.1 p.2.2.1) := congrArg _ hw'
    _ = _ := slotAt_capCon_place hQi hPi _

/-- **The lists of `B_w` read by `𝟙^*` on both sides**, in entries: `√c Σ_{g, g'} B_w((g, y), (g', y')) =
N_w(y', y)`. -/
theorem sum_hostActH_returning (hpc : IsPlace M bundleSort pc) (hc : 0 < c) (w : Eh → ℂ) (hw : E *ᵥ w = w)
    (y y' : Vd) :
    ((Real.sqrt c : ℝ) : ℂ) * ∑ g : G, ∑ g' : G, hostActH M bundleSort pc c w (g, y) (g', y') =
      hostLegMat w y'.1 y.1 := by
  rw [hostActH_returning hpc w hw]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← mul_assoc, sqrt_mul_inv_sqrt hc, one_mul]
  have e : ∀ g g' : G, ((vdualAct (hostLegMat w) : Matrix (G × Vd) (G × Vd) ℂ) * Qh) (g, y) (g', y') =
      ∑ c0 : Vd, hostLegMat w c0.1 y.1 * Qh (g, c0) (g', y') := by
    intro g g'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [vdualAct, Matrix.of_apply, ite_mul, zero_mul]
    rw [Finset.sum_eq_single g (fun b _ hb => Finset.sum_eq_zero fun _ _ => ite_eq_right (Ne.symm hb)) (by simp)]
    simp only [↓reduceIte]
  simp only [e]
  have e2 : ∀ g : G, ∑ g' : G, ∑ c0 : Vd, hostLegMat w c0.1 y.1 * Qh (g, c0) (g', y') =
      ∑ c0 : Vd, ∑ g' : G, hostLegMat w c0.1 y.1 * Qh (g, c0) (g', y') := fun g => Finset.sum_comm
  simp only [e2]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_legHs hpc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- **A vector of the host returning to the place, read on the dual leg** (Lemma 15.69): for such a vector `w`,
`√c U^* B_w U = N_wᵀ`, `U = 𝟙 ⊗ ·` the lists read by `𝟙`. -/
theorem hostBlock_dualLeg_transpose (hpc : IsPlace M bundleSort pc) (hc : 0 < c) (w : Eh → ℂ) (hw : E *ᵥ w = w) :
    ((Real.sqrt c : ℝ) : ℂ) • ((unitIns (F := shoreFamily M) bundleSort Vd)ᴴ * hostActH M bundleSort pc c w *
      unitIns (F := shoreFamily M) bundleSort Vd) = legRead (hostLegMat w)ᵀ := by
  ext y y'
  have e : ((unitIns (F := shoreFamily M) bundleSort Vd)ᴴ * hostActH M bundleSort pc c w *
      unitIns (F := shoreFamily M) bundleSort Vd) y y' =
      ∑ g : G, ∑ g' : G, hostActH M bundleSort pc c w (g, y) (g', y') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, unitIns, Matrix.of_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
  rw [Matrix.smul_apply, smul_eq_mul, e, sum_hostActH_returning hpc hc w hw]
  rfl

/-- The column blocks of the junction reading: `Z_x = x̂ᵀ U^*`. -/
theorem junctionRead_block (hat : Xo → Matrix (Fin q) (Fin q) ℂ) (x : Xo) :
    blockCol (junctionRead (M := M) hat) x = (legRead (hat x))ᵀ * (unitIns (F := shoreFamily M) bundleSort Vd)ᴴ := by
  ext i ⟨g, c0⟩
  rw [Matrix.mul_apply]
  simp only [blockCol, junctionRead, legRead, Matrix.of_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    unitIns, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- **The map of the slices of a lift on the dual leg, in closed form** (Lemma 15.69): with `z₀ = p_c ⊗
vec(Kᵀ)` and the blocks `s_{a a'}` of the passage of the host through the object,
`Σ_t σ_t K σ_t^* = |α|² Σ_{a, a'} x̂_aᵀ N_{s_{a a'} z₀}ᵀ conj(x̂_{a'})`, read on `Vᵛ`. -/
theorem liftDualSlices_channel_closed (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (H : HostHyps pc c (cX []))
    (α : ℂ) (hat : Xo → Matrix (Fin q) (Fin q) ℂ) (K : Matrix Vd Vd ℂ) :
    ∑ t, liftDualSlices Y α hat t * K * (liftDualSlices Y α hat t)ᴴ =
      legRead ((α * star α) • ∑ a, ∑ a', (hat a)ᵀ *
        (hostLegMat (passageBlock (cX []) a a' *ᵥ dualLegHostVec (M := M) pc (vdMat K)))ᵀ * ((hat a')ᵀ)ᴴ) := by
  rw [liftDualSlices_channel_host hpc Y H α hat K _ (legHs_sandwich_eq_hostAct H.hc H.hQi H.hPi K)]
  set z := dualLegHostVec (M := M) pc (vdMat K) with hzdef
  have hEE : E * E = E := returning_idem (shoreKindCharts M) bundleSort pc (padded []) H.hp
  have hret : ∀ a a', E *ᵥ (passageBlock (cX []) a a' *ᵥ z) = passageBlock (cX []) a a' *ᵥ z := fun a a' => by
    rw [Matrix.mulVec_mulVec, hostBlock_cut_left H.hU H.hEh hEE]
  have hb : ∀ a a', blockOf (Matrix.of fun p p' : (G × Vd) × Xo =>
      hostActH M bundleSort pc c (passageBlock (cX []) p.2 p'.2 *ᵥ z) p.1 p'.1) a a' =
      hostActH M bundleSort pc c (passageBlock (cX []) a a' *ᵥ z) := fun a a' => by ext; rfl
  rw [blocks_sandwich, Finset.smul_sum]
  simp only [hb]
  simp only [Finset.smul_sum, junctionRead_block]
  rw [← legRead_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← legRead_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  have h2 := hostBlock_dualLeg_transpose hpc H.hc _ (hret a a')
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, legRead_transpose, legRead_transpose,
    legRead_conjTranspose]
  calc (α * star α * ((Real.sqrt c : ℝ) : ℂ)) • (legRead (hat a)ᵀ * (unitIns (F := shoreFamily M) bundleSort Vd)ᴴ *
        hostActH M bundleSort pc c (passageBlock (cX []) a a' *ᵥ z) *
        (unitIns (F := shoreFamily M) bundleSort Vd * legRead ((hat a')ᵀ)ᴴ))
      = (α * star α) • (legRead (hat a)ᵀ * (((Real.sqrt c : ℝ) : ℂ) •
          ((unitIns (F := shoreFamily M) bundleSort Vd)ᴴ * hostActH M bundleSort pc c (passageBlock (cX []) a a' *ᵥ z) *
            unitIns (F := shoreFamily M) bundleSort Vd)) * legRead ((hat a')ᵀ)ᴴ) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_smul]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h2, legRead_mul, legRead_mul, legRead_smul]

/-- **The closed form transposed** (Lemma 15.69): `(Σ_t σ_t K σ_t^*)ᵀ = |α|² Σ_{a, a'} x̂_{a'}^* N_{s_{a a'} z₀} x̂_a`. -/
theorem liftDualSlices_channel_closed_transpose (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (H : HostHyps pc c (cX []))
    (α : ℂ) (hat : Xo → Matrix (Fin q) (Fin q) ℂ) (K : Matrix Vd Vd ℂ) :
    (∑ t, liftDualSlices Y α hat t * K * (liftDualSlices Y α hat t)ᴴ)ᵀ =
      legRead ((α * star α) • ∑ a, ∑ a', (hat a')ᴴ *
        hostLegMat (passageBlock (cX []) a a' *ᵥ dualLegHostVec (M := M) pc (vdMat K)) * hat a) := by
  rw [liftDualSlices_channel_closed hpc Y H α hat K, legRead_transpose]
  congr 1
  rw [Matrix.transpose_smul, Matrix.transpose_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
    Matrix.mul_assoc]
  congr 1

end Lift

end SymPlGH.Paper.Section15Steps
