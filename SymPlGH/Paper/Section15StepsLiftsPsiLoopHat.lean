module

public import SymPlGH.Paper.Section15StepsLiftsPsiHostChart
public import SymPlGH.Paper.Section15BundlesLabelsActDef

/-!
# Lemma 15.68: the loops act on `H` through `ψ`, with the passage through the doubled wire

The vector `F e_w = p_c ⊗ χ(e_w)` of the host (`chartHost`) acts on the leg `H` from the right, through the
contraction `β`, as `√f / √c` times the matrix `ŵ = f^{-1/2} χ(e_w)` (`loopHat`) on the letter `Vᵛ`, cut by the place
on both sides (`hostActH_chartHost`): `√c B_{F e_w} = √f Q ρ(ŵ) Q`, `ρ(ŵ)` the right action of `ŵ` on the `Vᵛ` index
of `H` (`loopHatH`), `Q = r(p_c)`. With `psi_host_forward` and the passage of the object through the host read on the
chart (`GradeZeroRange.passHost_chartHost`):

  `ψ_a (1 ⊗ Q ρ(ŵ) Q) = ∑_{k, w'} c_{X,𝖢}((w', a), (k, w)) Q ρ(ŵ') ψ_k`

(`psi_loopHat_forward`), `c_{X,𝖢} = (1 ⊗ ι^*) c_{L,𝖢} (ι ⊗ 1)` the passage of the object `X` through the doubled wire
`𝖢 = F_R F_L`: acting on `H` by a coordinate of the doubled wire after the lift has passed `H` is letting it pass the
object first and then acting on `H`.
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

section Actions

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The right action is linear**: `∑_a η(a) r(e_a) = r(η)`. -/
theorem adjRight_sum_single (P : F.Carrier Y) (η : F.Tup sort → ℂ) :
    ∑ a, η a • adjRight F sort P (Pi.single a 1) = adjRight F sort P η := by
  ext p r
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, adjRight, rightActM, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem adjRight_sum_single_one (P : F.Carrier Y) :
    ∑ a, adjRight F sort P (Pi.single a 1) = 1 := by
  have h := adjRight_sum_single sort P (F.frameUnit sort)
  simp only [CodeFamily.frameUnit, one_smul] at h
  rw [h, adjRight_unit]

/-- The concatenation sums the right actions of the points of the list algebra. -/
theorem sum_adjRight_single_mulVec (P : F.Carrier Y) (f : F.Tup sort × Y → ℂ) (η : F.Tup sort → ℂ) (k : ℂ)
    (x : F.Tup sort × Y) :
    ∑ a, (adjRight F sort P (Pi.single a 1) *ᵥ fun r => f r * (η a * k)) x = k * (adjRight F sort P η *ᵥ f) x := by
  rw [← adjRight_sum_single sort P η]
  simp only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (fun r => f r * (η a * k)) = (η a * k) • f := by funext r; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem sum_adjRight_single_mulVec_const (P : F.Carrier Y) (f : F.Tup sort × Y → ℂ) (x : F.Tup sort × Y) :
    ∑ a, (adjRight F sort P (Pi.single a 1) *ᵥ f) x = f x := by
  have h := congrFun (congrArg (fun A => A *ᵥ f) (adjRight_sum_single_one sort P)) x
  simp only [Matrix.one_mulVec, Matrix.sum_mulVec, Finset.sum_apply] at h
  exact h

end Actions

section Hat

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {G : Type} [Fintype G] [DecidableEq G]

/-- **The right action of a matrix `A` on the letter `Vᵛ` of `H`**, the identity on the lists:
`ρ(A)((g, j), (g, i)) = A(i, j)`. -/
def vdualAct (A : Matrix (Fin q) (Fin q) ℂ) : Matrix (G × strType q [false]) (G × strType q [false]) ℂ :=
  Matrix.of fun o i => if o.1 = i.1 then A i.2.1 o.2.1 else 0

/-- **The right action `ρ(ŵ)` of a coordinate of the doubled wire on the letter `Vᵛ` of `H`.** -/
abbrev loopHatH (b : Bool) (w : stringWire d (loopWord b)) : Matrix (G × strType q [false]) (G × strType q [false]) ℂ :=
  vdualAct (loopHat d b w)

theorem vdualAct_smul (x : ℂ) (A : Matrix (Fin q) (Fin q) ℂ) :
    vdualAct (G := G) (x • A) = x • vdualAct (G := G) A := by
  ext o i
  simp only [vdualAct, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

end Hat

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {d : FineCodeData M.X S.charts.right S.charts.left}
  {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "Pm" => legMs (q := q) sort pc

/-- The vector `𝟙 ⊗ e_i` of a leg with lists. -/
abbrev legBasis {Tb : List Bool} (i : strType q Tb) : Gs × strType q Tb → ℂ := fun p => if p.2 = i then 1 else 0

theorem legBasis_eq {b : Bool} (i : Fin q) (y : Gs × strType q [b]) :
    legBasis (M := M) (sort := sort) (Tb := [b]) (i, ()) y = if y.2.1 = i then 1 else 0 := by
  simp only [legBasis]
  exact if_congr ⟨fun h => by rw [h], fun h => Prod.ext h rfl⟩ rfl rfl

/-- **A matrix of `V Vᵛ` beside `𝟙` is the concatenation of the matrix on the two legs beside `𝟙`.** -/
theorem hostConc_matrix (A : Fin q × Fin q → ℂ) :
    εE *ᵥ (fun r : Gm × Gh => A (r.1.2.1, r.2.2.1)) = fun p => A (p.2.1, p.2.2.1) := by
  funext ⟨g, t⟩
  show (strConcat (shoreKindCharts M) sort [true] [false] *ᵥ _) (g, t) = _
  rw [strConcat_mulVec_apply]
  refine (sum_adjRight_single_mulVec_const (F := shoreFamily M) (Y := strType q [true]) sort
    ((shoreKindCharts M).strCarrier [true]) (fun r => A (r.2.1, (strAppendEquiv [true] [false] t).2.1)) _).trans ?_
  rfl

/-- **The cap of the leg on `h ⊗ (𝟙 ⊗ e_i)`** is the component of `Q h` at `i`. -/
theorem legCap_legBasis (hQi : Qh * Qh = Qh) (h : Gh → ℂ) (i : Fin q) :
    legCap (shoreKindCharts M) sort pc *ᵥ (fun p : Gh × Gm => h p.1 * legBasis (Tb := [true]) (i, ()) p.2) =
      fun g => (Qh *ᵥ h) (g, (i, ())) := by
  have hP : Pm *ᵥ legBasis (Tb := [true]) (i, ()) = fun p => pc p.1 * if p.2 = (i, ()) then 1 else 0 := by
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
  have e : ∀ t : strType q [false, true], (strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl *ᵥ
      fun p : (Gs × strType q [false]) × (Gs × strType q [true]) =>
        (Qh *ᵥ h) p.1 * (pc p.2.1 * if p.2.2 = (i, ()) then 1 else 0)) (g, t) =
      (if (strAppendEquiv [false] [true] t).2 = (i, ()) then 1 else 0) *
        (Qh *ᵥ (Qh *ᵥ h)) (g, (strAppendEquiv [false] [true] t).1) := by
    intro t
    rw [show strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl =
      strConcat (shoreKindCharts M) sort [false] [true] from rfl, strConcat_mulVec_apply]
    refine (sum_adjRight_single_mulVec (F := shoreFamily M) (Y := strType q [false]) sort
      ((shoreKindCharts M).strCarrier [false]) (Qh *ᵥ h) pc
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

theorem slotAt_mulVec {R A T : Type} [Fintype A] [Fintype T] (X : Matrix R (A × T) ℂ) (z : T → ℂ) (v : A → ℂ) :
    slotAt X z *ᵥ v = X *ᵥ (fun p => v p.1 * z p.2) := by
  funext r
  simp only [slotAt, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The left action of the lists on `𝟙 ⊗ e_j`.** -/
theorem adjLeft_legBasis {Tb : List Bool} (η : Gs → ℂ) (j : strType q Tb) :
    adjLeft (Y := strType q Tb) (shoreFamily M) sort η *ᵥ legBasis (M := M) (sort := sort) j =
      fun p => η p.1 * if p.2 = j then 1 else 0 := by
  funext ⟨g, t⟩
  simp only [adjLeft, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, legBasis]
  split_ifs with h1
  · rw [listLeft_rowSum_eq]
  · simp

/-- **The contraction on `h ⊗ ε(x ⊗ y)` for `x = 𝟙 ⊗ e_i`, `y = 𝟙 ⊗ e_j`**: `c^{-1/2} (Q h)_i ⊗ e_j`. -/
theorem capCon_legBasis (hQi : Qh * Qh = Qh) (h : Gh → ℂ) (i j : Fin q) :
    capCon M sort pc c *ᵥ (fun p => h p.1 * (εE *ᵥ fun r : Gm × Gh =>
        legBasis (M := M) (sort := sort) (Tb := [true]) (i, ()) r.1 *
          legBasis (M := M) (sort := sort) (Tb := [false]) (j, ()) r.2) p.2) =
      fun o => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (Qh *ᵥ h) (o.1, (i, ()))) * if o.2 = (j, ()) then 1 else 0 := by
  rw [capCon_mulVec, adjLeft_legBasis]
  funext o
  congr 2
  have e := congrFun (normCapN_nil (M := M) (sort := sort) (pc := pc) (c := c)
    (fun r : Gh × Gm => h r.1 * legBasis (M := M) (sort := sort) (Tb := [true]) (i, ()) r.2)) o.1
  simp only [Pi.smul_apply, smul_eq_mul] at e
  rw [e, legCap_legBasis hQi h i]

end Shores

section Chart

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {d : FineCodeData M.X S.charts.right S.charts.left}
  {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "Qh" => legHs (shoreKindCharts M) sort pc

/-- The matrix `χ(e_w)` of the chart, as a matrix on `V`. -/
abbrev chartMat (w : stringWire d chartWord) : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => chartLegs M d (i, (j, ())) w

/-- **The vectors of the chart act on `H` through the contraction as the chart on `Vᵛ`, cut by the place**:
`√c B_{F e_w} = Q ρ(χ(e_w)) Q`. -/
theorem hostActH_chartHost (hpc : IsPlace M sort pc) (hc : 0 < c) (w : stringWire d chartWord) :
    ((Real.sqrt c : ℝ) : ℂ) • hostActH M sort pc c (fun t => chartHost M d sort pc t w) =
      Qh * vdualAct (chartMat (M := M) w) * Qh := by
  obtain ⟨hp, -, -, hQi, -, hPi⟩ := isPlace_letterFacts M sort pc hpc
  set A : Fin q → Fin q → ℂ := fun i j => chartLegs M d (i, (j, ())) w with hA
  -- the vector of the chart is the host cut of the concatenation of its matrix
  set vA : Gm × Gh → ℂ := fun r => A r.1.2.1 r.2.2.1 with hvA
  have hz0 : (fun t => chartHost M d sort pc t w) = E *ᵥ (εE *ᵥ vA) := by
    have e := hostConc_matrix (M := M) (sort := sort) (fun ij : Fin q × Fin q => A ij.1 ij.2)
    rw [show (fun r : Gm × Gh => A r.1.2.1 r.2.2.1) = vA from rfl] at e
    rw [e]
    funext t
    rfl
  have hEz : E *ᵥ (fun t => chartHost M d sort pc t w) = fun t => chartHost M d sort pc t w := by
    rw [hz0, Matrix.mulVec_mulVec, returning_idem (shoreKindCharts M) sort pc (padded []) hp]
  -- `vA` as a combination of product vectors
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
  rw [Matrix.smul_mulVec, hostActH, slotAt_mulVec, hEz, hz0]
  have e1 : (fun p : Gh × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) =>
      h p.1 * (E *ᵥ (εE *ᵥ vA)) p.2) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) *ᵥ fun p => h p.1 * (εE *ᵥ vA) p.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [e1, Matrix.mulVec_mulVec, capCon_cut hQi hPi, ← Matrix.mulVec_mulVec]
  have e2 : (fun p : Gh × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) => h p.1 * (εE *ᵥ vA) p.2) =
      ∑ i : Fin q, ∑ j : Fin q, A i j • fun p => h p.1 * (εE *ᵥ fun r : Gm × Gh =>
        legBasis (M := M) (sort := sort) (Tb := [true]) (i, ()) r.1 *
          legBasis (M := M) (sort := sort) (Tb := [false]) (j, ()) r.2) p.2 := by
    rw [hv]
    funext p
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e2]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, capCon_legBasis hQi]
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

theorem chartMat_eq (w : stringWire d chartWord) :
    chartMat (M := M) w = ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) • loopHat d true w := by
  ext i j
  simp only [chartMat, chartLegs, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, loopHat, fineCornerOf,
    Matrix.mul_apply, classDiag_true_eq, classDiag_false_eq, fineHostRoot_eq_sqrt S.charts.right S.charts.left]
  rfl

theorem hostActH_add (z z' : CodeFamily.Tup (shoreFamily M) sort × strType q (padded []) → ℂ) :
    hostActH M sort pc c (z + z') = hostActH M sort pc c z + hostActH M sort pc c z' := by
  ext h' h
  simp only [hostActH, slotAt, Matrix.of_apply, Matrix.add_apply, Matrix.mulVec_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem hostActH_smul (x : ℂ) (z : CodeFamily.Tup (shoreFamily M) sort × strType q (padded []) → ℂ) :
    hostActH M sort pc c (x • z) = x • hostActH M sort pc c z := by
  ext h' h
  simp only [hostActH, slotAt, Matrix.of_apply, Matrix.smul_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem hostActH_sum {ι : Type} (t : Finset ι) (z : ι → CodeFamily.Tup (shoreFamily M) sort × strType q (padded []) → ℂ) :
    hostActH M sort pc c (∑ k ∈ t, z k) = ∑ k ∈ t, hostActH M sort pc c (z k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      ext h' h
      simp [hostActH, slotAt]
  | insert k t hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hostActH_add, ih]

/-- **The loops act on `H` as the host vectors of the chart**: `Q ρ(ŵ) Q = (√c / √f) B_{F e_w}`. -/
theorem loopHatH_hostActH (hpc : IsPlace M sort pc) (hc : 0 < c) (w : stringWire d chartWord) :
    Qh * loopHatH d true w * Qh =
      (((Real.sqrt c : ℝ) : ℂ) * (((Real.sqrt (fnum pair.rightSupport pair.leftSupport)) : ℝ) : ℂ)⁻¹) •
        hostActH M sort pc c (fun t => chartHost M d sort pc t w) := by
  have hf : (((Real.sqrt (fnum pair.rightSupport pair.leftSupport)) : ℝ) : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.mpr (fnum_pos S.charts.right S.charts.left)
    exact_mod_cast this.ne'
  have h := hostActH_chartHost hpc hc w
  rw [chartMat_eq, vdualAct_smul, Matrix.mul_smul, Matrix.smul_mul] at h
  calc Qh * loopHatH d true w * Qh
      = (((Real.sqrt (fnum pair.rightSupport pair.leftSupport)) : ℝ) : ℂ)⁻¹ •
          ((((Real.sqrt (fnum pair.rightSupport pair.leftSupport)) : ℝ) : ℂ) • (Qh * loopHatH d true w * Qh)) := by
        rw [smul_smul, inv_mul_cancel₀ hf, one_smul]
    _ = _ := by rw [← h, smul_smul, mul_comm]

end Chart

section Lift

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
  {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Qh" => legHs (shoreKindCharts M) sort pc

variable {M d} in
/-- **The passage of an object of grade zero through the doubled wire, compressed to the object**:
`c_{X,𝖢} = (1 ⊗ ι^*) c_{L,𝖢} (ι ⊗ 1)`. -/
abbrev GradeZeroRange.loopCross {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (X : GradeZeroRange M d sort pc FP) (b : Bool) :
    Matrix (stringWire d (loopWord b) × X.Xo) (X.Xo × stringWire d (loopWord b)) ℂ :=
  ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ X.inclᴴ) *
    stringCross d X.word (loopWord b) * (X.incl ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ))

include xfer roots conj keep positive in
/-- **The loops act on `H` through `ψ`, letting the loop pass the object** (Lemma 15.68, the right action of the first
loop): for an object `X` of grade zero at the place, its lift `Y` and a coordinate `w` of the doubled wire `𝖢 = F_R F_L`,

  `ψ_a (1 ⊗ Q ρ(ŵ) Q) = ∑_{k, w'} c_{X,𝖢}((w', a), (k, w)) Q ρ(ŵ') Q ψ_k`,

`ρ(ŵ)` the right action of `ŵ = f^{-1/2} χ(e_w)` on the letter `Vᵛ` of `H` (`loopHatH`), `Q = r(p_c)` the cut of `H`. -/
theorem psi_loopHat_forward (lxfer : LocalToFine D period M.X hl hr) (hpc : IsPlace M sort pc)
    (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
    (Y : Lifted X) (H : HostHyps pc c (X.pass [])) (w : stringWire d (loopWord true)) (a : X.Xo) :
    psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Qh * loopHatH d true w * Qh)) =
      ∑ k, ∑ w', passageBlock (X.loopCross true) a k w' w • (Qh * loopHatH d true w' * Qh * psiRow Y k) := by
  set F := chartHost M d sort pc with hF
  set lam := ((Real.sqrt c : ℝ) : ℂ) * (((Real.sqrt (fnum pair.rightSupport pair.leftSupport)) : ℝ) : ℂ)⁻¹ with hlam
  have hB : ∀ w : stringWire d chartWord, Qh * loopHatH d true w * Qh = lam • hostActH M sort pc c (fun t => F t w) :=
    fun w => loopHatH_hostActH hpc H.hc w
  have hK := X.passHost_chartHost xfer roots conj keep positive lxfer hpc
  have hv : ∀ k, passageBlock (X.pass []) a k *ᵥ (fun t => F t w) =
      ∑ w', passageBlock (X.loopCross true) a k w' w • (fun t => F t w') := by
    intro k
    have e := congrArg (fun A => A *ᵥ (Pi.single w (1 : ℂ))) (block_intertwine _ _ F hK a k)
    simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at e
    refine e.trans ?_
    funext t
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]; rfl
  rw [hB, Matrix.kronecker_smul, Matrix.mul_smul, psi_host_forward Y H, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hv k, hostActH_sum]
  rw [Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  simp only [hostActH_smul, Matrix.smul_mul, hB, smul_smul, mul_comm]

end Lift

end SymPlGH.Paper.Section15Steps
