module

public import SymPlGH.Paper.Section15StepsLiftsPsiLoopHat
public import SymPlGH.Paper.Section15StepsLiftsPsiHostChartGen
public import SymPlGH.Paper.Section15StepsLiftsStringLiftHostGen

/-!
# Lemma 15.68: the loops act on `H` through `ψ`, with the passage through the doubled wire, for charts with either leg

The statements of `Section15StepsLiftsPsiLoopHat`, for charts `K` of the shore with the laws of the legs at the place
(`LegPlaceLaws K sort pc`), a lift `Λ` at the place, and a chart `χ : W → E⁰` of a string `W` of fine classes on the
string of the host. Each name carries the suffix `Gen`.

* `chartMatGen`: the matrix `χ(e_w)` on `V`;
* `hostActH_chartHostGen`: `√c B_{F e_w} = Q ρ(χ(e_w)) Q`, `F = E (𝟙 ⊗ χ)`, `ρ` the right action on the letter `Vᵛ`;
* `psi_chart_forwardGen`: for an object with a passage `c` through `W` carrying `F`, that is
  `c_{X,E} (1 ⊗ F) = (F ⊗ 1) c`, `ψ_a (1 ⊗ Q ρ(χ(e_w)) Q) = ∑_{k, w'} c((w', a), (k, w)) Q ρ(χ(e_{w'})) Q ψ_k`;
* `psi_loopHat_forwardGen`: the same for the coordinates `ŵ` of the doubled wire in the order `b`, when
  `χ(e_w) = κ ŵ`, for an object of grade zero and its passage `c_{X,𝖢}` through the doubled wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q}
  {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning K sort pc (padded [])
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl
local notation "Qh" => legHs K sort pc
local notation "Pm" => legMs (q := q) sort pc

/-- **A matrix of `V Vᵛ` beside `𝟙` is the concatenation of the matrix on the two legs beside `𝟙`.** -/
theorem hostConc_matrixGen (A : Fin q × Fin q → ℂ) :
    εE *ᵥ (fun r : Gm × Gh => A (r.1.2.1, r.2.2.1)) = fun p => A (p.2.1, p.2.2.1) := by
  funext ⟨g, t⟩
  show (strConcat K sort [true] [false] *ᵥ _) (g, t) = _
  rw [strConcat_mulVec_apply]
  refine (sum_adjRight_single_mulVec_const (F := shoreFamily M) (Y := strType q [true]) sort
    (K.strCarrier [true]) (fun r => A (r.2.1, (strAppendEquiv [true] [false] t).2.1)) _).trans ?_
  rfl

/-- **The cap of the leg on `h ⊗ (𝟙 ⊗ e_i)`** is the component of `Q h` at `i`. -/
theorem legCap_legBasisGen (hQi : Qh * Qh = Qh) (h : Gh → ℂ) (i : Fin q) :
    legCap K sort pc *ᵥ (fun p : Gh × Gm => h p.1 * legBasis (M := M) (sort := sort) (Tb := [true]) (i, ()) p.2) =
      fun g => (Qh *ᵥ h) (g, (i, ())) := by
  have hP : Pm *ᵥ legBasis (M := M) (sort := sort) (Tb := [true]) (i, ()) =
      fun p => pc p.1 * if p.2 = (i, ()) then 1 else 0 := by
    funext ⟨g, t⟩
    simp only [legMs, adjLeft, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, legBasis]
    split_ifs with h1
    · rw [listLeft_rowSum_eq]
    · simp
  funext g
  unfold legCap
  rw [← Matrix.mulVec_mulVec, kron_mulVec_prodVec, hP, ← Matrix.mulVec_mulVec]
  have e : ∀ t : strType q [false, true], (strConcatTo K sort [false] [true] [false, true] rfl *ᵥ
      fun p : (Gs × strType q [false]) × (Gs × strType q [true]) =>
        (Qh *ᵥ h) p.1 * (pc p.2.1 * if p.2.2 = (i, ()) then 1 else 0)) (g, t) =
      (if (strAppendEquiv [false] [true] t).2 = (i, ()) then 1 else 0) *
        (Qh *ᵥ (Qh *ᵥ h)) (g, (strAppendEquiv [false] [true] t).1) := by
    intro t
    rw [show strConcatTo K sort [false] [true] [false, true] rfl =
      strConcat K sort [false] [true] from rfl, strConcat_mulVec_apply]
    refine (sum_adjRight_single_mulVec (F := shoreFamily M) (Y := strType q [false]) sort
      (K.strCarrier [false]) (Qh *ᵥ h) pc
      (if (strAppendEquiv (q := q) [false] [true] t).2 = (i, ()) then 1 else 0)
      (g, (strAppendEquiv (q := q) [false] [true] t).1)).trans ?_
    rfl
  have hc : ∀ u : Gs × strType q [false, true] → ℂ, ((cupMap (shoreFamily M) (q := q) sort)ᴴ *ᵥ u) g =
      ∑ t : strType q [false, true], legCupVec (q := q) [false, true] rfl t * u (g, t) := by
    intro u
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, cupMap, insertVec, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single g (fun g' _ hg => by simp [hg]) (by simp)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [if_true]
    congr 1
    simp only [legCupVec]
    split_ifs <;> simp
  rw [hc]
  simp only [e]
  refine (Finset.sum_eq_single_of_mem ((i, (i, ())) : strType q [false, true]) (Finset.mem_univ _) ?_).trans ?_
  · intro t _ ht
    have h1 : legCupVec (q := q) [false, true] rfl t = if t.1 = t.2.1 then 1 else 0 := rfl
    have h2 : (strAppendEquiv (q := q) [false] [true] t).2 = t.2 := rfl
    rw [h1, h2]
    by_cases a1 : t.1 = t.2.1
    · by_cases a2 : t.2 = ((i, ()) : strType q [true])
      · exfalso; apply ht
        have h3 : t.2.1 = i := by rw [a2]
        show (t.1, t.2) = (i, (i, ()))
        rw [a2, a1, h3]
      · simp [a2]
    · simp [a1]
  · show (if i = i then (1 : ℂ) else 0) * ((if ((i, ()) : strType q [true]) = (i, ()) then 1 else 0) *
      (Qh *ᵥ (Qh *ᵥ h)) (g, (i, ()))) = _
    simp only [if_true, one_mul]
    rw [Matrix.mulVec_mulVec, hQi]

/-- **The contraction on `h ⊗ ε(x ⊗ y)` for `x = 𝟙 ⊗ e_i`, `y = 𝟙 ⊗ e_j`**: `c^{-1/2} (Q h)_i ⊗ e_j`. -/
theorem capCon_legBasisGen (L : LegPlaceLaws K sort pc) (hQi : Qh * Qh = Qh) (h : Gh → ℂ) (i j : Fin q) :
    capConGen M K sort pc c *ᵥ (fun p => h p.1 * (εE *ᵥ fun r : Gm × Gh =>
        legBasis (M := M) (sort := sort) (Tb := [true]) (i, ()) r.1 *
          legBasis (M := M) (sort := sort) (Tb := [false]) (j, ()) r.2) p.2) =
      fun o => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (Qh *ᵥ h) (o.1, (i, ()))) * if o.2 = (j, ()) then 1 else 0 := by
  rw [capCon_mulVecGen (L := L), adjLeft_legBasis]
  funext o
  congr 2
  have e := congrFun (normCapN_nilGen (M := M) (K := K) (sort := sort) (pc := pc) (c := c) L
    (fun r : Gh × Gm => h r.1 * legBasis (M := M) (sort := sort) (Tb := [true]) (i, ()) r.2)) o.1
  simp only [Pi.smul_apply, smul_eq_mul] at e
  rw [e, legCap_legBasisGen hQi h i]

theorem hostActH_addGen (z z' : Eh → ℂ) :
    hostActHGen M K sort pc c (z + z') = hostActHGen M K sort pc c z + hostActHGen M K sort pc c z' := by
  ext h' h
  simp only [hostActHGen, slotAt, Matrix.of_apply, Matrix.add_apply, Matrix.mulVec_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem hostActH_smulGen (x : ℂ) (z : Eh → ℂ) :
    hostActHGen M K sort pc c (x • z) = x • hostActHGen M K sort pc c z := by
  ext h' h
  simp only [hostActHGen, slotAt, Matrix.of_apply, Matrix.smul_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem hostActH_sumGen {ι : Type} (t : Finset ι) (z : ι → Eh → ℂ) :
    hostActHGen M K sort pc c (∑ k ∈ t, z k) = ∑ k ∈ t, hostActHGen M K sort pc c (z k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      ext h' h
      simp [hostActHGen, slotAt]
  | insert k t hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hostActH_addGen, ih]

end Shores

section Chart

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q}
  {d : FineCodeData M.X S.charts.right S.charts.left}
  {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "E" => returning K sort pc (padded [])
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl
local notation "Qh" => legHs K sort pc

/-- The matrix `χ(e_w)` of a chart on the string of the host, as a matrix on `V`. -/
abbrev chartMatGen {W : List FineLetter} (χ : Matrix (strType q (padded [])) (stringWire d W) ℂ)
    (w : stringWire d W) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j => χ (i, (j, ())) w

/-- **The vectors of a chart in the host act on `H` through the contraction as the chart on `Vᵛ`, cut by the
place**: `√c B_{F e_w} = Q ρ(χ(e_w)) Q`, `F = E (𝟙 ⊗ χ)`. -/
theorem hostActH_chartHostGen (L : LegPlaceLaws K sort pc) (hc : 0 < c) {W : List FineLetter}
    (χ : Matrix (strType q (padded [])) (stringWire d W) ℂ) (w : stringWire d W) :
    ((Real.sqrt c : ℝ) : ℂ) • hostActHGen M K sort pc c (fun t => chartHostGen K sort pc χ t w) =
      Qh * vdualAct (chartMatGen χ w) * Qh := by
  obtain ⟨hp, -⟩ := isPlace_letterFacts M sort pc L.isPlace
  have hQi := L.legHs_idem
  have hPi := L.legMs_idem
  set A : Fin q → Fin q → ℂ := fun i j => χ (i, (j, ())) w with hA
  set vA : Gm × Gh → ℂ := fun r => A r.1.2.1 r.2.2.1 with hvA
  have hz0 : (fun t => chartHostGen K sort pc χ t w) = E *ᵥ (εE *ᵥ vA) := by
    have e := hostConc_matrixGen (M := M) (K := K) (sort := sort) (fun ij : Fin q × Fin q => A ij.1 ij.2)
    rw [show (fun r : Gm × Gh => A r.1.2.1 r.2.2.1) = vA from rfl] at e
    rw [e]
    funext t
    rfl
  have hEz : E *ᵥ (fun t => chartHostGen K sort pc χ t w) = fun t => chartHostGen K sort pc χ t w := by
    rw [hz0, Matrix.mulVec_mulVec, returning_idem K sort pc (padded []) hp]
  have hv : vA = ∑ i : Fin q, ∑ j : Fin q, A i j • fun r : Gm × Gh =>
      legBasis (M := M) (sort := sort) (Tb := [true]) (i, ()) r.1 *
        legBasis (M := M) (sort := sort) (Tb := [false]) (j, ()) r.2 := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, legBasis_eq, mul_ite, mul_one, mul_zero]
    simp [hvA, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]
  have hsc : ((Real.sqrt c : ℝ) : ℂ) * (((Real.sqrt c)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', Complex.ofReal_one]
  refine Matrix.ext_of_mulVec_single fun x => ?_
  set h := (Pi.single x (1 : ℂ) : Gh → ℂ) with hh
  rw [Matrix.smul_mulVec, hostActHGen, slotAt_mulVec, hEz, hz0]
  have e1 : (fun p : Gh × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) =>
      h p.1 * (E *ᵥ (εE *ᵥ vA)) p.2) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) *ᵥ fun p => h p.1 * (εE *ᵥ vA) p.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [e1, Matrix.mulVec_mulVec, capCon_cutGen (L := L) hQi hPi, ← Matrix.mulVec_mulVec]
  have e2 : (fun p : Gh × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) => h p.1 * (εE *ᵥ vA) p.2) =
      ∑ i : Fin q, ∑ j : Fin q, A i j • fun p => h p.1 * (εE *ᵥ fun r : Gm × Gh =>
        legBasis (M := M) (sort := sort) (Tb := [true]) (i, ()) r.1 *
          legBasis (M := M) (sort := sort) (Tb := [false]) (j, ()) r.2) p.2 := by
    rw [hv]
    funext p
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e2]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, capCon_legBasisGen L hQi]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  congr 1
  funext ⟨g, j', u⟩
  obtain rfl : u = () := rfl
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, vdualAct, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_prod_type, Prod.mk.injEq, and_true, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single g (fun b _ hb => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hb))
    (fun h => absurd (Finset.mem_univ g) h)]
  rw [Finset.mul_sum]
  let e : Fin q ≃ strType q [false] := ⟨fun i => (i, ()), fun t => t.1, fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  rw [if_pos rfl]
  rw [show ((Real.sqrt c : ℝ) : ℂ) * (A i j' * ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) * ∑ x_1, ∑ x_2,
      Qh (g, i, ()) (x_1, x_2) * h (x_1, x_2))) =
      ((Real.sqrt c : ℝ) : ℂ) * (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (A i j' * ∑ x_1, ∑ x_2,
      Qh (g, i, ()) (x_1, x_2) * h (x_1, x_2)) by ring, hsc, one_mul]
  rfl

/-- **A chart in the host acts on `H` through `ψ`, letting the chart pass the object** (Lemma 15.68), for charts with
the laws of the legs and a lift `Λ` at the place: when the passage of the object through the host carries the chart
`F = E (𝟙 ⊗ χ)` to a passage `c` through the string `W` of the chart, `c_{X,E} (1 ⊗ F) = (F ⊗ 1) c`,

  `ψ_a (1 ⊗ Q ρ(χ(e_w)) Q) = ∑_{k, w'} c((w', a), (k, w)) Q ρ(χ(e_{w'})) Q ψ_k`,

`ρ` the right action on the letter `Vᵛ` of `H` (`vdualAct`), `Q = r(p_c)` the cut of `H`. -/
theorem psi_chart_forwardGen (L : LegPlaceLaws K sort pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((Gs × strType q (padded T)) × Xo) (Xo × (Gs × strType q (padded T))) ℂ}
    (Λ : LiftAt K sort pc Xo cX) (H : HostHypsGen K pc c (cX [])) {W : List FineLetter}
    (χ : Matrix (strType q (padded [])) (stringWire d W) ℂ) (cross : Matrix (stringWire d W × Xo) (Xo × stringWire d W) ℂ)
    (hK : cX [] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ chartHostGen K sort pc χ) =
      (chartHostGen K sort pc χ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cross)
    (w : stringWire d W) (a : Xo) :
    psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (Qh * vdualAct (chartMatGen χ w) * Qh)) =
      ∑ k, ∑ w', passageBlock cross a k w' w • (Qh * vdualAct (chartMatGen χ w') * Qh * psiRowAtGen Λ k) := by
  set F := chartHostGen K sort pc χ with hF
  set lam := ((Real.sqrt c : ℝ) : ℂ) with hlam
  have hB : ∀ w : stringWire d W, Qh * vdualAct (chartMatGen χ w) * Qh =
      lam • hostActHGen M K sort pc c (fun t => F t w) :=
    fun w => (hostActH_chartHostGen L H.hc χ w).symm
  have hv : ∀ k, passageBlock (cX []) a k *ᵥ (fun t => F t w) =
      ∑ w', passageBlock cross a k w' w • (fun t => F t w') := by
    intro k
    have e := congrArg (fun A => A *ᵥ (Pi.single w (1 : ℂ))) (block_intertwine _ _ F hK a k)
    simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at e
    refine e.trans ?_
    funext t
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  rw [hB, Matrix.kronecker_smul, Matrix.mul_smul, psi_host_forwardGen L Λ H, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hv k, hostActH_sumGen]
  rw [Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  simp only [hostActH_smulGen, Matrix.smul_mul, hB, smul_smul, mul_comm]

/-- **The coordinates of the doubled wire act on `H` through `ψ`, for a chart proportional to them**: when
`χ(e_w) = κ ŵ` for the coordinates `ŵ` of the doubled wire in the order `b` and `κ ≠ 0`, and the passage of the object
through the host carries `F = E (𝟙 ⊗ χ)` to `c`,
`ψ_a (1 ⊗ Q ρ(ŵ) Q) = ∑_{k, w'} c((w', a), (k, w)) Q ρ(ŵ') Q ψ_k`. -/
theorem psi_loopHat_forward_ofChartGen (L : LegPlaceLaws K sort pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((Gs × strType q (padded T)) × Xo) (Xo × (Gs × strType q (padded T))) ℂ}
    (Λ : LiftAt K sort pc Xo cX) (H : HostHypsGen K pc c (cX [])) {b : Bool}
    (χ : Matrix (strType q (padded [])) (stringWire d (loopWord b)) ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (hχ : ∀ w, chartMatGen χ w = κ • loopHat d b w)
    (cross : Matrix (stringWire d (loopWord b) × Xo) (Xo × stringWire d (loopWord b)) ℂ)
    (hK : cX [] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ chartHostGen K sort pc χ) =
      (chartHostGen K sort pc χ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cross)
    (w : stringWire d (loopWord b)) (a : Xo) :
    psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (Qh * loopHatH d b w * Qh)) =
      ∑ k, ∑ w', passageBlock cross a k w' w • (Qh * loopHatH d b w' * Qh * psiRowAtGen Λ k) := by
  have hT : ∀ w, Qh * loopHatH d b w * Qh = κ⁻¹ • (Qh * vdualAct (chartMatGen χ w) * Qh) := by
    intro w
    rw [hχ, vdualAct_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  have h := psi_chart_forwardGen L Λ H χ cross hK w a
  rw [hT, Matrix.kronecker_smul, Matrix.mul_smul, h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [hT, Matrix.smul_mul, smul_comm]

end Chart

section Lift

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed WordChart

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {d : FineCodeData M.X S.charts.right S.charts.left}
  {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Qh" => legHs K sort pc

/-- **The loops act on `H` through `ψ`, letting the loop pass the object** (Lemma 15.68), for charts `K` with the
laws of the legs: for an object `X` of grade zero at the place, a lift `Λ` of it at the place, a realisable chart
`χ : 𝖢_b → E⁰` of the doubled wire `𝖢_b` in the order `b` with row sums a nonzero multiple of the cup and
`χ(e_w) = κ ŵ`, when the unit of the host is transparent for the passages of the fine classes through the host,

  `ψ_a (1 ⊗ Q ρ(ŵ) Q) = ∑_{k, w'} c_{X,𝖢_b}((w', a), (k, w)) Q ρ(ŵ') Q ψ_k`,

`c_{X,𝖢_b} = (1 ⊗ ι^*) c_{L,𝖢_b} (ι ⊗ 1)`, `ρ(ŵ)` the right action of `ŵ` on the letter `Vᵛ` of `H` (`loopHatH`),
`Q = r(p_c)` the cut of `H`. -/
theorem psi_loopHat_forwardGen (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc)
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
    (htr : ∀ b, Transparent (finePassOfGen (FP []) b) (hostUnitGen M K sort pc))
    (X : GradeZeroRangeGen M K d sort pc FP) (Λ : LiftAt K sort pc X.Xo X.pass) (H : HostHypsGen K pc c (X.pass []))
    {b : Bool} {χ : Matrix (strType q (padded [])) (stringWire d (loopWord b)) ℂ}
    (hχr : (stringWC M (d := d) (loopWord b)).Realisable (K.legString (padded [])) χ) {κ : ℂ} (hκ : κ ≠ 0)
    (hχ1 : ∀ t, ∑ x, χ t x = κ * if (paddedEquiv [] t).1 = (paddedEquiv [] t).2.2 then 1 else 0)
    (hχ : ∀ w, chartMatGen χ w = κ • loopHat d b w)
    (w : stringWire d (loopWord b)) (a : X.Xo) :
    psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (Qh * loopHatH d b w * Qh)) =
      ∑ k, ∑ w', passageBlock (X.crossGen (loopWord b)) a k w' w • (Qh * loopHatH d b w' * Qh * psiRowAtGen Λ k) :=
  psi_loopHat_forward_ofChartGen L Λ H χ hκ hχ (X.crossGen (loopWord b))
    (X.passHost_chartHostGen lxfer xfer hpc L htr hχr hκ hχ1) w a

end Lift

end SymPlGH.Paper.Section15Steps
