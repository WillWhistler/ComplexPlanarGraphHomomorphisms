module

public import SymPlGH.Paper.Section15StepsLiftsRuleL3OwnPlace
public import SymPlGH.Paper.Section15StepsLiftsLetterGramFinal
public import SymPlGH.Paper.Section15StepsLiftsEncodingMorita
public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsLiftsStringLiftMaps
public import SymPlGH.Paper.Section15StepsLiftsRuleL3Concrete
public import SymPlGH.Paper.Section15StepsBundlesTauRealPassage
public import SymPlGH.Paper.Section15StepsLiftsSecondWayActions
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39HostChart
public import SymPlGH.Paper.Section15StepsBothSidesRows
public import SymPlGH.Paper.Section15StepsLiftsStringReadoutUnit
public import SymPlGH.Paper.Section15StepsDoubledChartLegs
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15StepsLiftsAnchorBraid

/-!
# Lemma 15.61: the chart is passed by the lifts of grade zero

At a place `p = p_c`, for an object `X` with cut passages `c_T` through the strings `T^c` and a lift `X^♮` at the
place, `W = placeIso X^♮ (l(p) w)` is the identification `p 𝒩 ⊗ X → p X^♮` of rule (L3) and `C = c_V (1 ⊗ Q_V)` the
cut passage of `X` through `V^c`.

* `liftEncoding_placeIso`: the encoding `A = (1 ⊗ φ^*)(Ω ⊗ 1)` of the lift reads `W` as `A W = (1_H ⊗ C^*)(ev^* ⊗ 1)`.
* `placeIso_right`: `W` carries the right action of `𝒩`, through the passage of the lists through `X`.
* `placeIso_adjoint_unit`: `W^*` carries the lifted unit to `r(p) ⊗ 𝟙`.
* `Corner.bothSides_ownPlaceIso`: the identification of (L3) for the lift of a nonempty string, in full, at the
  passages of Lemma 15.39.
* `Corner.placeEnc_readout_realisable`: the realisation read on `W` is realisable.
* `Corner.bothSides_liftedChart`: **Lemma 15.61, last clause**: the chart `χ`, read as a map from the part at `c` of
  the product of the lifts of `F_R` and `F_L`, is a realisable unitary onto `(V Vᵛ)^c` that commutes with the two
  actions and with the passages of the lifts of grade zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


section TwistGeneric

variable {Ym Gt Xw : Type} [Fintype Ym] [DecidableEq Ym] [Fintype Gt] [DecidableEq Gt] [Fintype Xw] [DecidableEq Xw]

/-- **The right action through a passage**: `T_j = ∑_g r(e_g) ⊗ B_g`, `B_g(a, k) = ρ((g, a), (k, j))`, for the passage
`ρ` of the list wire through `X`, on `Y ⊗ X`. -/
def twistRight (r : (Gt → ℂ) → Matrix Ym Ym ℂ) (ρ : Matrix (Gt × Xw) (Xw × Gt) ℂ) (j : Gt) :
    Matrix (Ym × Xw) (Ym × Xw) ℂ :=
  ∑ g : Gt, r (Pi.single g 1) ⊗ₖ Matrix.of fun (a k : Xw) => ρ (g, a) (k, j)

/-- **A passage that commutes with the right action, blockwise, is carried by it**: from
`C_{ab} r(e_g) = ∑_{k, g'} ρ_{ak}(g', g) r(e_{g'}) C_{kb}`, `C (1 ⊗ r(e_j)) = T_j C`. -/
theorem cut_mul_twist (r : (Gt → ℂ) → Matrix Ym Ym ℂ) (Cv : Matrix (Ym × Xw) (Xw × Ym) ℂ)
    (ρ : Matrix (Gt × Xw) (Xw × Gt) ℂ)
    (hblk : ∀ (a b : Xw) (g : Gt), passageBlock Cv a b * r (Pi.single g 1) =
      ∑ k, ∑ g', passageBlock ρ a k g' g • (r (Pi.single g' 1) * passageBlock Cv k b)) (j : Gt) :
    Cv * ((1 : Matrix Xw Xw ℂ) ⊗ₖ r (Pi.single j 1)) = twistRight r ρ j * Cv := by
  ext ⟨m₂, a⟩ ⟨b, m⟩
  have h := congrFun (congrFun (hblk a b j) m₂) m
  simp only [passageBlock, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [twistRight, Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_eq_single b (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [hx]) (by simp)]
  simp only [ite_true]
  rw [h]
  simp only [Finset.mul_sum]
  rw [sum_three_last_first]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem twistRight_comm (r : (Gt → ℂ) → Matrix Ym Ym ℂ) (ρ : Matrix (Gt × Xw) (Xw × Gt) ℂ) (Q : Matrix Ym Ym ℂ)
    (hQr : ∀ g, Q * r (Pi.single g 1) = r (Pi.single g 1) * Q) (j : Gt) :
    twistRight r ρ j * (Q ⊗ₖ (1 : Matrix Xw Xw ℂ)) = (Q ⊗ₖ (1 : Matrix Xw Xw ℂ)) * twistRight r ρ j := by
  simp only [twistRight, Finset.sum_mul, Finset.mul_sum, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, hQr]

/-- **The adjoint of a cut passage carried by the right action**: `(1 ⊗ r(e_j)) C^* = C^* T_j`, when
`C^* C = 1 ⊗ Q`, `C C^* = Q ⊗ 1` for a projection `Q` that commutes with the right action. -/
theorem twist_mul_cut_adjoint (r : (Gt → ℂ) → Matrix Ym Ym ℂ) (Cv : Matrix (Ym × Xw) (Xw × Ym) ℂ)
    (ρ : Matrix (Gt × Xw) (Xw × Gt) ℂ)
    (hblk : ∀ (a b : Xw) (g : Gt), passageBlock Cv a b * r (Pi.single g 1) =
      ∑ k, ∑ g', passageBlock ρ a k g' g • (r (Pi.single g' 1) * passageBlock Cv k b))
    (Q : Matrix Ym Ym ℂ) (hg1 : Cvᴴ * Cv = (1 : Matrix Xw Xw ℂ) ⊗ₖ Q) (hg2 : Cv * Cvᴴ = Q ⊗ₖ (1 : Matrix Xw Xw ℂ))
    (hQh : Qᴴ = Q) (hQi : Q * Q = Q) (hQr : ∀ g, Q * r (Pi.single g 1) = r (Pi.single g 1) * Q) (j : Gt) :
    ((1 : Matrix Xw Xw ℂ) ⊗ₖ r (Pi.single j 1)) * Cvᴴ = Cvᴴ * twistRight r ρ j := by
  have hT := cut_mul_twist r Cv ρ hblk j
  have hsi : ((1 : Matrix Xw Xw ℂ) ⊗ₖ Q) * ((1 : Matrix Xw Xw ℂ) ⊗ₖ Q) = (1 : Matrix Xw Xw ℂ) ⊗ₖ Q := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQi]
  have e1 : ((1 : Matrix Xw Xw ℂ) ⊗ₖ Q) * Cvᴴ = Cvᴴ := by
    have k := congrArg Matrix.conjTranspose (mul_balance_of_gram Cv _ hg1 hsi)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQh] at k
  have e2 : Cvᴴ * (Q ⊗ₖ (1 : Matrix Xw Xw ℂ)) = Cvᴴ := by
    rw [← hg2, ← Matrix.mul_assoc, hg1, e1]
  calc ((1 : Matrix Xw Xw ℂ) ⊗ₖ r (Pi.single j 1)) * Cvᴴ
      = ((1 : Matrix Xw Xw ℂ) ⊗ₖ r (Pi.single j 1)) * (((1 : Matrix Xw Xw ℂ) ⊗ₖ Q) * Cvᴴ) := by rw [e1]
    _ = Cvᴴ * Cv * ((1 : Matrix Xw Xw ℂ) ⊗ₖ r (Pi.single j 1)) * Cvᴴ := by
        rw [hg1, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          hQr]
    _ = Cvᴴ * twistRight r ρ j * (Q ⊗ₖ (1 : Matrix Xw Xw ℂ)) := by
        rw [Matrix.mul_assoc Cvᴴ Cv, hT, Matrix.mul_assoc, Matrix.mul_assoc, hg2, ← Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_assoc, twistRight_comm r ρ Q hQr, ← Matrix.mul_assoc, e2]

variable {Hw : Type} [Fintype Hw] [DecidableEq Hw]

/-- **`(1_H ⊗ C')(K ⊗ 1_X)`**, for `K : 𝒩 → H ⊗ Y` and `C' : X ⊗ Y → Y ⊗ X`... read entrywise. -/
def capPassEnc (Cv' : Matrix (Xw × Ym) (Ym × Xw) ℂ) (K : Matrix (Hw × Ym) Gt ℂ) : Matrix (Hw × (Xw × Ym)) (Gt × Xw) ℂ :=
  Matrix.of fun a p => ∑ m : Ym, Cv' a.2 (m, p.2) * K (a.1, m) p.1

/-- `K ⊗ 1_X`, regrouped to `H ⊗ (Y ⊗ X)`. -/
def capInsOf (K : Matrix (Hw × Ym) Gt ℂ) : Matrix (Hw × (Ym × Xw)) (Gt × Xw) ℂ :=
  Matrix.of fun a p => K (a.1, a.2.1) p.1 * if a.2.2 = p.2 then 1 else 0

theorem capPassEnc_eq (Cv' : Matrix (Xw × Ym) (Ym × Xw) ℂ) (K : Matrix (Hw × Ym) Gt ℂ) :
    capPassEnc Cv' K = ((1 : Matrix Hw Hw ℂ) ⊗ₖ Cv') * capInsOf (Xw := Xw) K := by
  ext ⟨h, x', m'⟩ ⟨g, x⟩
  simp only [capPassEnc, capInsOf, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **`K ⊗ 1_X` carries the right action through the passage**: if `(1 ⊗ r(e_g)) K = K r_𝒩(e_g)` with
`r_𝒩(e_g)(g₀, g') = m(g₀, (g', g))`, then `(1 ⊗ T_j)(K ⊗ 1) = (K ⊗ 1) r(e_j)` for the right action
`r(e_j) = rightActM m ρ (e_j)` of `𝒩` on `𝒩 ⊗ X` through `ρ`. -/
theorem capInsOf_twist (r : (Gt → ℂ) → Matrix Ym Ym ℂ) (ρ : Matrix (Gt × Xw) (Xw × Gt) ℂ)
    (m : Matrix Gt (Gt × Gt) ℂ) (K : Matrix (Hw × Ym) Gt ℂ)
    (hK : ∀ g, ((1 : Matrix Hw Hw ℂ) ⊗ₖ r (Pi.single g 1)) * K =
      K * rightMulM m (Pi.single g 1)) (j : Gt) :
    ((1 : Matrix Hw Hw ℂ) ⊗ₖ twistRight r ρ j) * capInsOf (Xw := Xw) K =
      capInsOf (Xw := Xw) K * rightActM m ρ (Pi.single j 1) := by
  ext ⟨h, y, a⟩ ⟨g, x⟩
  have key : ∀ g', ∑ y₂, r (Pi.single g' 1) y y₂ * K (h, y₂) g = ∑ g₀, K (h, y) g₀ * m g₀ (g, g') := by
    intro g'
    have e := congrFun (congrFun (hK g') (h, y)) g
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      rightMulM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    exact e
  simp only [twistRight, capInsOf, Matrix.mul_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, rightActM, Pi.single_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul]
  rw [Finset.sum_eq_single h (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_comm]
  calc (∑ x₃, ∑ x₂, r (Pi.single x₃ 1) y x₂ * ρ (x₃, a) (x, j) * K (h, x₂) g)
      = ∑ x₃, ρ (x₃, a) (x, j) * ∑ x₂, r (Pi.single x₃ 1) y x₂ * K (h, x₂) g := by
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ x₃, ρ (x₃, a) (x, j) * ∑ g₀, K (h, y) g₀ * m g₀ (g, x₃) :=
        Finset.sum_congr rfl fun x₃ _ => by rw [key x₃]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `(K ⊗ 1)^* (K' ⊗ 𝟙_X)`: the inner product over `H ⊗ Y`, at every letter of `X`. -/
theorem capInsOf_adj_mul (K K' : Matrix (Hw × Ym) Gt ℂ) :
    (capInsOf (Xw := Xw) K)ᴴ * (Matrix.of fun (a : Hw × (Ym × Xw)) (g : Gt) => K' (a.1, a.2.1) g) =
      Matrix.of fun (p : Gt × Xw) (g : Gt) => (Kᴴ * K') p.1 g := by
  ext ⟨g₀, x₀⟩ g
  simp only [capInsOf, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    star_mul', apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `(1 ⊗ C)(1 ⊗ (1 ⊗ 𝟙_X)) K = 𝟙_X ⊗ (1 ⊗ Q) K` when `C (𝟙_X ⊗ m) = Q m ⊗ 𝟙_X`. -/
theorem one_kron_cut_ones (Cv : Matrix (Ym × Xw) (Xw × Ym) ℂ) (Q : Matrix Ym Ym ℂ) (K : Matrix (Hw × Ym) Gt ℂ)
    (hCO : Cv * (Matrix.of fun (p : Xw × Ym) (m : Ym) => if p.2 = m then (1 : ℂ) else 0) =
      Matrix.of fun (p : Ym × Xw) (m : Ym) => Q p.1 m) :
    ((1 : Matrix Hw Hw ℂ) ⊗ₖ Cv) * (((1 : Matrix Hw Hw ℂ) ⊗ₖ
        (Matrix.of fun (p : Xw × Ym) (m : Ym) => if p.2 = m then (1 : ℂ) else 0)) * K) =
      Matrix.of fun (a : Hw × (Ym × Xw)) (g : Gt) => (((1 : Matrix Hw Hw ℂ) ⊗ₖ Q) * K) (a.1, a.2.1) g := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hCO]
  ext ⟨h, m, x⟩ g
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The adjoint of an isometry between two cuts carries a map it intertwines**: if `W^* W = P_b`, `W W^* = P_a`,
`X W = W Y`, `X` commutes with `P_a` and `Y` with `P_b`, then `W^* X = Y W^*`. -/
theorem iso_adjoint_comm {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (W : Matrix A B ℂ)
    (Pa : Matrix A A ℂ) (Pb : Matrix B B ℂ) (hg : Wᴴ * W = Pb) (hr : W * Wᴴ = Pa) (hPb : Pb * Pb = Pb)
    (X : Matrix A A ℂ) (Y : Matrix B B ℂ) (hXY : X * W = W * Y) (hX : X * Pa = Pa * X) (hY : Y * Pb = Pb * Y) :
    Wᴴ * X = Y * Wᴴ := by
  have hW : W * Pb = W := mul_balance_of_gram W Pb hg hPb
  have hWb : Pb * Wᴴ = Wᴴ := by
    have k := congrArg Matrix.conjTranspose hW
    rw [Matrix.conjTranspose_mul, ← hg, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at k
    rw [← hg]; exact k
  have hWa : Wᴴ * Pa = Wᴴ := by
    rw [← hr, ← Matrix.mul_assoc, hg, hWb]
  calc Wᴴ * X = Wᴴ * Pa * X := by rw [hWa]
    _ = Wᴴ * X * Pa := by rw [Matrix.mul_assoc, ← hX, Matrix.mul_assoc]
    _ = Wᴴ * (X * W) * Wᴴ := by rw [← hr]; simp only [Matrix.mul_assoc]
    _ = Pb * Y * Wᴴ := by rw [hXY, ← hg]; simp only [Matrix.mul_assoc]
    _ = Y * Wᴴ := by rw [← hY, Matrix.mul_assoc, hWb]

end TwistGeneric

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "QV" => returning (shoreKindCharts M) sort pc [true]
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "lcap" => legCap (shoreKindCharts M) sort pc

variable (M sort pc) in
/-- **The map `(1_H ⊗ C^*)(ev^* ⊗ 1_X) : 𝒩 ⊗ X → H ⊗ X ⊗ M`**, for the passage `C : X ⊗ M → M ⊗ X` of the object
through `M`. -/
def placeEnc (Cv : Matrix (Gm × Xo) (Xo × Gm) ℂ) : Matrix (Gh × (Xo × Gm)) (Gs × Xo) ℂ :=
  capPassEnc Cvᴴ lcapᴴ

/-- `v ⊗ 1` beside a map from the object to the lift: `capColOf_L(Ω) v = (1 ⊗ (1 ⊗ v)) capColOf_X(Ω)`. -/
theorem capColOf_mul (L : Type) [Fintype L] [DecidableEq L] (w : Gh × Gm → ℂ) (v : Matrix L Xo ℂ) :
    capColOf M sort L w * v =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Gm Gm ℂ) ⊗ₖ v)) * capColOf M sort Xo w := by
  ext ⟨h, m, x⟩ x'
  simp only [capColOf, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **`φ^* (1 ⊗ l(p) w) = C^*`** for the corner map `w` of `(Φc)` and the cut passage `C = c_V (1 ⊗ Q_V)`. -/
theorem phi_adjoint_placeVec (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCut M sort pc) =
      (cornerCut M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]))
    (hpad : cX [] = cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ E))
    (hC : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      QV ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (c₀ : ℝ) (hc : 0 < c₀) (hgram : lcap * lcapᴴ = (c₀ : ℂ) • 1) :
    (Y.Λ.φ)ᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]))) =
      (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ := by
  obtain ⟨hP, -, -, -, -⟩ := isPlace_legs hpc
  set φ := Y.Λ.φ with hφ
  have hsrc : φᴴ * φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := Y.Λ.φ_source
  have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have hpi : φᴴ * (φ * φᴴ) = φᴴ := by
    have h1 : φ * (φᴴ * φ) = φ := by rw [hsrc]; exact mul_balance_of_gram _ _ hsrc hsi
    have h2 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h2
    rw [← Matrix.mul_assoc]; exact h2
  have hA := phi_cut_corner hpc Y cp hj hpad hC c₀ hc hgram
  have hr : φ * φᴴ = (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rM Y.Λ.bim.l := Y.Λ.φ_range
  have e1 : φᴴ * (φ * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ) =
      φᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]))) := by
    rw [hA, ← hr, ← Matrix.mul_assoc, hpi]
  rw [← e1, ← Matrix.mul_assoc, hsrc, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (returning_place_facts hpc [true]).2.1,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, (returning_place_facts hpc [true]).2.2.1]

/-- **The encoding reads the identification of (L3)**: `A W = (1_H ⊗ C^*)(ev^* ⊗ 1_X)`, for `W = placeIso X^♮ (l(p) w)`
and the cut passage `C = c_V (1 ⊗ Q_V)`. -/
theorem liftEncoding_placeIso (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCut M sort pc) =
      (cornerCut M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]))
    (hpad : cX [] = cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ E))
    (hC : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      QV ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (c₀ : ℝ) (hc : 0 < c₀) (hgram : lcap * lcapᴴ = (c₀ : ℂ) • 1) :
    liftEncoding Y * placeIso Y (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])) =
      placeEnc M sort pc (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) := by
  obtain ⟨hP, -, -, -, -⟩ := isPlace_legs hpc
  obtain ⟨-, -, -, -, -, -, -, hPh, -⟩ := place_data hpc
  set v := Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]) with hv
  set Cv := cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) with hCv
  have hAB : liftEncodingR Y = liftEncoding Y := liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita
  have hφv := phi_adjoint_placeVec hpc Y cp hj hpad hC c₀ hc hgram
  -- `A v = (1 ⊗ C^*) (Ω ⊗ 1_X)`
  have hAv : liftEncoding Y * v = ((1 : Matrix Gh Gh ℂ) ⊗ₖ Cvᴴ) * capColOf M sort Xo (capVec M sort pc) := by
    rw [liftEncoding_eq_capCol, Matrix.mul_assoc, capColOf_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hφv]
  have key : ∀ g : Gs, liftEncoding Y * Y.Λ.bim.l (Pi.single g 1) * v =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ Cvᴴ) * capColOf M sort Xo (lcapᴴ *ᵥ Pi.single g 1) := by
    intro g
    have hl := liftEncodingR_adjLeft Y (Pi.single g 1)
    rw [hAB] at hl
    rw [hl, Matrix.mul_assoc, hAv, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      show lH (Pi.single g 1) ⊗ₖ Cvᴴ = ((1 : Matrix Gh Gh ℂ) ⊗ₖ Cvᴴ) *
        (lH (Pi.single g 1) ⊗ₖ (1 : Matrix (Gm × Xo) (Gm × Xo) ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      Matrix.mul_assoc, kronH_capColOf]
    congr 2
    exact kappa_left (Pi.single g 1)
  ext a ⟨g, x⟩
  have k := congrFun (congrFun (key g) a) x
  have e1 : (liftEncoding Y * placeIso Y v) a (g, x) = (liftEncoding Y * Y.Λ.bim.l (Pi.single g 1) * v) a x := by
    simp only [placeIso, Matrix.mul_apply, Matrix.of_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, k]
  obtain ⟨h, x', m'⟩ := a
  simp only [placeEnc, capPassEnc, capColOf, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **`A W` carries the right action through the passage**: `(1 ⊗ 1 ⊗ r_M(e_j)) (1 ⊗ C^*)(ev^* ⊗ 1) =
(1 ⊗ C^*)(ev^* ⊗ 1) r(e_j)`, `r` the right action of `𝒩` on `𝒩 ⊗ X` through the passage of the lists through `X`, when
`C` commutes blockwise with the right action through that passage. -/
theorem placeEnc_right (hpc : IsPlace M sort pc) (Cv : Matrix (Gm × Xo) (Xo × Gm) ℂ)
    (Pc : (shoreFamily M).Carrier Xo)
    (hblk : ∀ (a b : Xo) (g : Gs), passageBlock Cv a b * rM (Pi.single g 1) =
      ∑ k, ∑ g', passageBlock (listRhoPass (shoreFamily M) sort Pc) a k g' g •
        (rM (Pi.single g' 1) * passageBlock Cv k b))
    (hg1 : Cvᴴ * Cv = (1 : Matrix Xo Xo ℂ) ⊗ₖ QV) (hg2 : Cv * Cvᴴ = QV ⊗ₖ (1 : Matrix Xo Xo ℂ)) (j : Gs) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM (Pi.single j 1))) * placeEnc M sort pc Cv =
      placeEnc M sort pc Cv * adjRight (shoreFamily M) sort Pc (Pi.single j 1) := by
  obtain ⟨hQi, hQh, -, -⟩ := returning_place_facts hpc [true]
  have hcen := (isPlace_facts hpc).2.2
  have hQr : ∀ g, QV * rM (Pi.single g 1) = rM (Pi.single g 1) * QV := fun g =>
    (returning_comm (shoreKindCharts M) sort pc [true] hcen (Pi.single g 1)).2
  have ht := twist_mul_cut_adjoint rM Cv (listRhoPass (shoreFamily M) sort Pc) hblk QV hg1 hg2 hQh hQi hQr j
  have hK : ∀ g, ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM (Pi.single g 1)) * lcapᴴ =
      lcapᴴ * rightMulM ((shoreFamily M).frameMul sort) (Pi.single g 1) := fun g => legCap_adj_right (Pi.single g 1)
  have hc := capInsOf_twist (Xw := Xo) rM (listRhoPass (shoreFamily M) sort Pc) ((shoreFamily M).frameMul sort)
    lcapᴴ hK j
  unfold placeEnc
  rw [capPassEnc_eq, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ht,
    show (1 : Matrix Gh Gh ℂ) ⊗ₖ (Cvᴴ * twistRight rM (listRhoPass (shoreFamily M) sort Pc) j) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ Cvᴴ) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ twistRight rM (listRhoPass (shoreFamily M) sort Pc) j) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    Matrix.mul_assoc, hc, ← Matrix.mul_assoc]

/-- **The identification of (L3) carries the right action**: `r(η) W = W r(η)`, for `W = placeIso X^♮ (l(p) w)` and the
right action `r` of `𝒩` on `𝒩 ⊗ X` through the passage of the lists through `X`, when the cut passage `C` of the object
through `V^c` commutes blockwise with the right action through that passage. -/
theorem placeIso_right (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCut M sort pc) =
      (cornerCut M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]))
    (hpad : cX [] = cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ E))
    (hC : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      QV ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hC' : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ QV)
    (c₀ : ℝ) (hc : 0 < c₀) (hgram : lcap * lcapᴴ = (c₀ : ℂ) • 1) (Pc : (shoreFamily M).Carrier Xo)
    (hblk : ∀ (a b : Xo) (g : Gs), passageBlock (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) a b * rM (Pi.single g 1) =
      ∑ k, ∑ g', passageBlock (listRhoPass (shoreFamily M) sort Pc) a k g' g •
        (rM (Pi.single g' 1) * passageBlock (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) k b)) (η : Gs → ℂ) :
    Y.Λ.bim.r η * placeIso Y (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])) =
      placeIso Y (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])) * adjRight (shoreFamily M) sort Pc η := by
  obtain ⟨hP, -, -, -, -⟩ := isPlace_legs hpc
  set W := placeIso Y (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])) with hW
  have hA := liftEncoding_placeIso hpc Y cp hj hpad hC c₀ hc hgram
  have hgA := liftEncoding_gram Y (c₀ : ℂ) hgram hP
  have hc0 : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have basis : ∀ j : Gs, Y.Λ.bim.r (Pi.single j 1) * W = W * adjRight (shoreFamily M) sort Pc (Pi.single j 1) := by
    intro j
    have e : liftEncoding Y * (Y.Λ.bim.r (Pi.single j 1) * W) =
        liftEncoding Y * (W * adjRight (shoreFamily M) sort Pc (Pi.single j 1)) := by
      rw [← Matrix.mul_assoc, liftEncoding_adjRight Y hP, Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hA]
      exact placeEnc_right hpc _ Pc hblk hC' hC j
    have e2 := congrArg (fun Z => (liftEncoding Y)ᴴ * Z) e
    simp only [← Matrix.mul_assoc, hgA, Matrix.smul_mul, Matrix.one_mul] at e2
    exact smul_right_injective _ hc0 e2
  rw [(Y.Λ.bim.isRightActionOf).expand η, (isRightActionOf_adjRight (sort := sort) Pc).expand η, Matrix.sum_mul,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, basis j]

/-- Two maps from `𝒩` that carry the left action in the same way and agree at `𝟙` are equal. -/
theorem eq_of_listLeft_unit {Z : Type} [Fintype Z] [DecidableEq Z] (Lz : (Gs → ℂ) → Matrix Z Z ℂ)
    (F₁ F₂ : Matrix Z Gs ℂ) (h₁ : ∀ η, F₁ * listLeft (shoreFamily M) sort η = Lz η * F₁)
    (h₂ : ∀ η, F₂ * listLeft (shoreFamily M) sort η = Lz η * F₂)
    (h : F₁ *ᵥ (shoreFamily M).frameUnit sort = F₂ *ᵥ (shoreFamily M).frameUnit sort) : F₁ = F₂ := by
  have hv : ∀ η, F₁ *ᵥ η = F₂ *ᵥ η := by
    intro η
    rw [← listLeft_unit_vec (M := M) (sort := sort) η, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h₁, h₂,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
  ext a g
  have e := congrFun (hv (Pi.single g 1)) a
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using e

/-- **The identification of (L3) carries the lifted unit**: `W^* u = r(p) ⊗ 𝟙_X`, `W^* u (g₀ ⊗ x) = r_𝒩(p)(g₀, ·)`,
for the lift `u` of the vector `𝟙` of the object, when the cut passage carries `𝟙_X ⊗ m` to `Q_V m ⊗ 𝟙_X`. -/
theorem placeIso_adjoint_unit (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCut M sort pc) =
      (cornerCut M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]))
    (hpad : cX [] = cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ E))
    (hC : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      QV ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (c₀ : ℝ) (hc : 0 < c₀) (hgram : lcap * lcapᴴ = (c₀ : ℂ) • 1)
    (hCO : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) *
        (Matrix.of fun (p : Xo × Gm) (m : Gm) => if p.2 = m then (1 : ℂ) else 0) =
      Matrix.of fun (p : Gm × Xo) (m : Gm) => QV p.1 m)
    (u : Matrix Y.Λ.L Gs ℂ) (hu : IsLiftedVector Y (fun _ => 1) u) :
    (placeIso Y (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])))ᴴ * u =
      Matrix.of fun (p : Gs × Xo) (g : Gs) => listRight (shoreFamily M) sort pc p.1 g := by
  obtain ⟨hP, -, -, -, -⟩ := isPlace_legs hpc
  obtain ⟨-, -, -, -, -, -, -, hPh, -⟩ := place_data hpc
  set W := placeIso Y (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])) with hW
  set Cv := cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) with hCv
  set O : Matrix (Xo × Gm) Gm ℂ := Matrix.of fun p m => if p.2 = m then (1 : ℂ) else 0 with hO
  have hA := liftEncoding_placeIso hpc Y cp hj hpad hC c₀ hc hgram
  have hgA := liftEncoding_gram Y (c₀ : ℂ) hgram hP
  have hc0 : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have hAB : liftEncodingR Y = liftEncoding Y := liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita
  -- `A u = (1 ⊗ (𝟙_X ⊗ 1)) ev^*`
  have hAu : liftEncoding Y * u = ((1 : Matrix Gh Gh ℂ) ⊗ₖ O) * lcapᴴ := by
    refine eq_of_listLeft_unit (M := M) (sort := sort)
      (fun η => lH η ⊗ₖ (1 : Matrix (Xo × Gm) (Xo × Gm) ℂ)) _ _ (fun η => ?_) (fun η => ?_) ?_
    · have hl := liftEncodingR_adjLeft Y η
      rw [hAB] at hl
      rw [Matrix.mul_assoc, (hu.1 η).1, ← Matrix.mul_assoc, hl, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, ← legCap_adj_left η, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
    · rw [← Matrix.mulVec_mulVec, liftEncoding_liftedVector Y hP hPh _ u hu, ← Matrix.mulVec_mulVec]
      funext ⟨h, x, m⟩
      simp only [hO, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
        Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, mul_ite, mul_one, mul_zero]
      rfl
  -- `ev (1 ⊗ Q_V) ev^* = c₀ r(p)`
  obtain ⟨hQi, -, -, -⟩ := returning_place_facts hpc [true]
  have hHi := (isPlace_legs hpc).2.1
  have hcapP : lcap * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = lcap := by
    conv_lhs => rw [← legCap_cut M sort pc hHi hP]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hP, legCap_cut M sort pc hHi hP]
  have hQcap : lcap * ((1 : Matrix Gh Gh ℂ) ⊗ₖ QV) * lcapᴴ = (c₀ : ℂ) • listRight (shoreFamily M) sort pc := by
    have e : (1 : Matrix Gh Gh ℂ) ⊗ₖ QV = ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM pc) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; rfl
    rw [e, ← Matrix.mul_assoc, hcapP, Matrix.mul_assoc, legCap_adj_right pc, ← Matrix.mul_assoc, hgram,
      Matrix.smul_mul, Matrix.one_mul]
  have e1 : (c₀ : ℂ) • (Wᴴ * u) = (liftEncoding Y * W)ᴴ * (liftEncoding Y * u) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (liftEncoding Y)ᴴ, hgA, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
  have e2 : (liftEncoding Y * W)ᴴ * (liftEncoding Y * u) = (c₀ : ℂ) •
      Matrix.of fun (p : Gs × Xo) (g : Gs) => listRight (shoreFamily M) sort pc p.1 g := by
    rw [hA, hAu]
    unfold placeEnc
    rw [capPassEnc_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, one_kron_cut_ones Cv QV lcapᴴ hCO, capInsOf_adj_mul,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, hQcap]
    ext p g
    simp only [Matrix.of_apply, Matrix.smul_apply]
  rw [e2] at e1
  exact smul_right_injective _ hc0 e1


section Concrete

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  WordChart

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

/-- **The identification of rule (L3) for the lift of a nonempty string**, for passages with the properties of
Lemma 15.39 at a place: see `Corner.bothSides_ownPlaceIso`. -/
theorem ownPlaceIso_of {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (hJn : PassesJunctionsAtPlace M sort pc FPc)
    (hprod : ∀ b, HostProduct M sort pc (finePassOf (FPc (padded [])) b))
    (hunitT : ∀ b, Transparent (finePassOf (FPc (padded [])) b) (hostUnit M sort pc))
    (hhat : ∀ b, Transparent (finePassOf (FPc (padded [])) b) (hostHat M sort pc pc))
    (hmem : returning (shoreKindCharts M) sort pc (padded []) *ᵥ hostHat M sort pc pc = hostHat M sort pc pc)
    (hρ : ∀ b, finePassRhoOf (FPc [true]) b = listRhoPass (shoreFamily M) sort (fineCarrier M d b))
    (l : FineLetter) (L : List FineLetter)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) (l :: L)) :
    ∃ W : Matrix Y.Λ.L ((shoreFamily M).Tup sort × stringWire d (l :: L)) ℂ,
      Wᴴ * W = listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix (stringWire d (l :: L)) _ ℂ) ∧
      W * Wᴴ = Y.Λ.bim.l pc ∧
      (∀ η, W * (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix (stringWire d (l :: L)) _ ℂ)) = Y.Λ.bim.l η * W) ∧
      (∀ η, Y.Λ.bim.r η * W = W * adjRight (shoreFamily M) sort (wordCarrier M d (l :: L)) η) ∧
      (∀ T : List Bool,
        Y.R T * (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) *
            ((W * Matrix.of fun (p : (shoreFamily M).Tup sort × stringWire d (l :: L)) (x : stringWire d (l :: L)) =>
              pc p.1 * if p.2 = x then (1 : ℂ) else 0) ⊗ₖ
              (1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ))) *
          ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ
            returning (shoreKindCharts M) sort pc T) =
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
            ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ
              (W * Matrix.of fun (p : (shoreFamily M).Tup sort × stringWire d (l :: L)) (x : stringWire d (l :: L)) =>
                pc p.1 * if p.2 = x then (1 : ℂ) else 0)) *
          SymPlGH.Paper.Section15Steps.stringPass d
            (finePassOf (FPc T)) (l :: L) *
          ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ
            returning (shoreKindCharts M) sort pc T)) ∧
      liftEncoding Y * W = capPassEnc
        (SymPlGH.Paper.Section15Steps.stringPass d
            (finePassOf (FPc [true])) (l :: L) *
          ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ
            returning (shoreKindCharts M) sort pc [true]))ᴴ (legCap (shoreKindCharts M) sort pc)ᴴ ∧
      ∀ u : Matrix Y.Λ.L ((shoreFamily M).Tup sort) ℂ, IsLiftedVector Y (fun _ => 1) u →
        Wᴴ * u = Matrix.of fun (p : (shoreFamily M).Tup sort × stringWire d (l :: L)) (g : (shoreFamily M).Tup sort) =>
          listRight (shoreFamily M) sort pc p.1 g := by
  have hι : (1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ)ᴴ * 1 = 1 := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  have hk : ∀ T, CutKeeps d (l :: L) (1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) (finePassOf (FPc T))
      (returning (shoreKindCharts M) sort pc T) := fun T => cutKeeps_one d (l :: L) _ _
  set cp : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sort × strType q T) × stringWire d (l :: L))
      (stringWire d (l :: L) × ((shoreFamily M).Tup sort × strType q T)) ℂ :=
    fun T => cutComp d (l :: L) 1 (finePassOf (FPc T)) (returning (shoreKindCharts M) sort pc T) with hcp
  have hcp' : ∀ T, cp T = SymPlGH.Paper.Section15Steps.stringPass d (finePassOf (FPc T)) (l :: L) *
      ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) :=
    fun T => cutComp_one d (l :: L) _ _
  have hcut : ∀ T, cp T * ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ
      returning (shoreKindCharts M) sort pc T) = cp T := by
    intro T
    rw [hcp' T, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (returning_place_facts hpc T).1]
  have hU : ∀ T, (cp T)ᴴ * cp T =
        (1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T ∧
      cp T * (cp T)ᴴ = returning (shoreKindCharts M) sort pc T ⊗ₖ (1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) :=
    fun T => cutComp_unitary_at hι (FPc T) (hk T)
  have hpadT : ∀ T, cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) T (l :: L) = cp (padded T) := fun T => (hcp' (padded T)).symm
  have hJ : ∀ T T' : List Bool, cp (T ++ T') *
      ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ junctionCut M sort pc T T') =
      (junctionCut M sort pc T T' ⊗ₖ (1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ)) *
        successiveCarrierPassage (cp T) (cp T') :=
    fun T T' => cutComp_junction hpc hJn
      hι T T' (hk T)
  have hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (finePassOf (FPc (padded [])) b) a a')ᴴ =
      passageBlock (finePassOf (FPc (padded [])) b) a a' :=
    fun b => (finePassOf_onRange (FPc (padded [])) b).hostSupply_herm
  have hP0 : HostProduct M sort pc (cp (padded [])) :=
    cutComp_hostProduct hι (FPc (padded [])) (hk (padded []))
      hprod
  have hu0 : HostUnit M sort pc (cp (padded [])) :=
    hostUnit_of_transparent (cutComp_transparent d hι hh
      hunitT (returning_hostUnit hpc))
  have ht : Transparent (cp (padded [])) (hostHat M sort pc pc) :=
    cutComp_transparent d hι hh hhat
      hmem
  rw [← hpadT] at hP0 hu0 ht
  have hU0 := hU (padded [])
  rw [← hpadT] at hU0
  obtain ⟨-, hlr⟩ := own_place_actions hpc Y hU0 hP0 hu0 ht
  obtain ⟨c₀, hc, hgram, hpp, -, -, -, -, -⟩ := place_data hpc
  have hj : cp (padded []) * ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ cornerCut M sort pc) =
      (cornerCut M sort pc ⊗ₖ (1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ)) *
        successiveCarrierPassage (cp [true]) (cp [false]) := hJ [true] [false]
  have hpad : cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [] (l :: L) =
      cp (padded []) * ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ
        returning (shoreKindCharts M) sort pc (padded [])) := by rw [hpadT, hcut]
  have hC : (cp [true] * ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ
        returning (shoreKindCharts M) sort pc [true])) *
      (cp [true] * ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ
        returning (shoreKindCharts M) sort pc [true]))ᴴ =
      returning (shoreKindCharts M) sort pc [true] ⊗ₖ (1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) := by
    rw [hcut]; exact (hU [true]).2
  have hC' : (cp [true] * ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ
        returning (shoreKindCharts M) sort pc [true]))ᴴ *
      (cp [true] * ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ
        returning (shoreKindCharts M) sort pc [true])) =
      (1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc [true] := by
    rw [hcut]; exact (hU [true]).1
  obtain ⟨w1, w2, w3, w4⟩ := placeIso_corner hpc Y cp hj hpad hC hC' c₀ hc hgram hlr
  set v := Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]) with hvdef
  have hv : Y.Λ.bim.l pc * v = v := by
    rw [hvdef, ← Matrix.mul_assoc, ← (Y.Λ.bim.isLeftActionOf).mul, hpp]
  have hphi := phi_cut_corner hpc Y cp hj hpad hC c₀ hc hgram
  rw [hcut] at hphi
  have hpsi := psi_corner hpc Y cp hj hpad hC c₀ hc hgram
  have hpassage : ∀ T : List Bool,
      Y.R T * (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) *
          ((placeIso Y v * Matrix.of fun (p : (shoreFamily M).Tup sort × stringWire d (l :: L)) (x : stringWire d (l :: L)) =>
            pc p.1 * if p.2 = x then (1 : ℂ) else 0) ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ))) *
        ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
          ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ
            (placeIso Y v * Matrix.of fun (p : (shoreFamily M).Tup sort × stringWire d (l :: L)) (x : stringWire d (l :: L)) =>
              pc p.1 * if p.2 = x then (1 : ℂ) else 0)) *
        SymPlGH.Paper.Section15Steps.stringPass d (finePassOf (FPc T)) (l :: L) *
        ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) := by
    intro T
    have hR := Y.isPass T
    have hRB : Y.R T * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) = Y.R T := by
      have k := fixed_of_partialIsometry (Y.R T) (by
        rw [hR.1]; exact balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := sort)))
      rw [← hR.1, ← Matrix.mul_assoc, k]
    rw [w4, ← Matrix.mul_assoc, hRB, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      cut_passage_rule hpc Y cp hcut (fun T => (hU T).2) hpadT hJ hlr v hv hphi hpsi T, hcp' T,
      Matrix.mul_assoc _ (SymPlGH.Paper.Section15Steps.stringPass d (finePassOf (FPc T)) (l :: L))]
  -- the cut passage through `V^c` commutes blockwise with the right action through the passage of the lists
  have hcen := (isPlace_facts hpc).2.2
  have hbase : returning (shoreKindCharts M) sort pc [true] *
        rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) =
      rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) *
        (returning (shoreKindCharts M) sort pc [true] ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ)) :=
    rightActMap_comm sort _ _ (fun η => (returning_comm (shoreKindCharts M) sort pc [true] hcen η).2)
  have hletter : ∀ b : Bool, PassesHostMap (finePassOf (FPc [true]) b)
      (listRhoPass (shoreFamily M) sort (fineCarrier M d b)) (finePassOf (FPc [true]) b)
      (rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) := by
    intro b
    rw [passesHostMap_iff_commutesPass, ← hρ b]
    exact (finePass_actions_of (FPc [true]) b).2
  have hpassC := cutComp_passes d hι (finePassOf (FPc [true]))
    (fun b => listRhoPass (shoreFamily M) sort (fineCarrier M d b)) (finePassOf (FPc [true]))
    (Q₁ := returning (shoreKindCharts M) sort pc [true]) (Q₂ := (1 : Matrix ((shoreFamily M).Tup sort) _ ℂ))
    (Q₃ := returning (shoreKindCharts M) sort pc [true])
    (rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
    (finePassOf_blocks_herm M d sort pc (FPc [true])) (fun b a a' => rhoFine_block_herm M d sort b a a')
    (finePassOf_blocks_herm M d sort pc (FPc [true])) (hk [true]) hletter hbase
  rw [cutComp_one, cutComp_one, Matrix.one_kronecker_one, Matrix.mul_one, ← rhoWord_eq_stringPass M d sort (l :: L),
    ← hcp' [true], ← hcut [true]] at hpassC
  have hblk := (commutesPass_rightAct_iff_blocks _ _ _).1 ((passesHostMap_iff_commutesPass _ _ _ _).1 hpassC)
  have hright := fun η => placeIso_right hpc Y cp hj hpad hC hC' c₀ hc hgram (wordCarrier M d (l :: L)) hblk η
  -- the encoding
  have henc := liftEncoding_placeIso hpc Y cp hj hpad hC c₀ hc hgram
  rw [hcut, hcp' [true]] at henc
  -- the unit
  have hrow : ∀ (b : Bool) (a : fineWire d b), ∑ x, passageBlock (finePassOf (FPc [true]) b) a x =
      returning (shoreKindCharts M) sort pc [true] := by
    intro b a
    cases b
    · exact (FPc [true]).onRangeL.2.2.2.2.1 a
    · exact (FPc [true]).onRangeR.2.2.2.2.1 a
  obtain ⟨hQi, hQh, -, -⟩ := returning_place_facts hpc [true]
  have hCO : (cp [true] * ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ
        returning (shoreKindCharts M) sort pc [true])) *
      (Matrix.of fun (p : stringWire d (l :: L) × ((shoreFamily M).Tup sort × strType q [true]))
        (m : (shoreFamily M).Tup sort × strType q [true]) => if p.2 = m then (1 : ℂ) else 0) =
      Matrix.of fun (p : ((shoreFamily M).Tup sort × strType q [true]) × stringWire d (l :: L))
        (m : (shoreFamily M).Tup sort × strType q [true]) => returning (shoreKindCharts M) sort pc [true] p.1 m := by
    have hO : ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc [true]) *
        (Matrix.of fun (p : stringWire d (l :: L) × ((shoreFamily M).Tup sort × strType q [true]))
          (m : (shoreFamily M).Tup sort × strType q [true]) => if p.2 = m then (1 : ℂ) else 0) =
        Matrix.of fun (p : stringWire d (l :: L) × ((shoreFamily M).Tup sort × strType q [true]))
          (m : (shoreFamily M).Tup sort × strType q [true]) => returning (shoreKindCharts M) sort pc [true] p.2 m := by
      ext ⟨x, z⟩ m
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hcut, hcp', Matrix.mul_assoc, hO]
    ext ⟨y, a⟩ m
    have k := stringPass_ones d (finePassOf (FPc [true])) hrow hQh hQi l L
      (fun z => returning (shoreKindCharts M) sort pc [true] z m)
      (by funext z; exact congrFun (congrFun hQi z) m) y a
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply]
    exact k
  exact ⟨placeIso Y v, w1, w2, w3, hright, hpassage, henc,
    fun u hu => placeIso_adjoint_unit hpc Y cp hj hpad hC c₀ hc hgram hCO u hu⟩


namespace Corner

variable {N : ℕ} {sort : Fin (N + 1) → Bool}

/-- **The identification of rule (L3) for the lift of a nonempty string, in full**, at the passages of
Lemma 15.39: at a place `c`, the identification `W : p 𝒩 ⊗ X → p X^♮` of (L3) (`W^* W = L_p ⊗ 1`, `W W^* = l(p)`,
`W (L_η ⊗ 1) = l(η) W`, and `R_T` cut by `p` at both ends is the cut passage of `X`) carries the right action of `𝒩`
on `𝒩 ⊗ X`, through the passage of the lists through `X`, to that on the lift; the encoding of the lift reads it as
`A W = (1_H ⊗ C^*)(ev^* ⊗ 1_X)` with `C = c_V (1 ⊗ Q_V)` the cut passage of `X` through `V^c`; and it carries the lift
`u` of the vector `𝟙` back to `r(p) ⊗ 𝟙_X`. -/
theorem bothSides_ownPlaceIso {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (l : FineLetter)
    (L : List FineLetter)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) (l :: L)) :
    ∃ W : Matrix Y.Λ.L ((shoreFamily M).Tup sort × stringWire d (l :: L)) ℂ,
      Wᴴ * W = listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix (stringWire d (l :: L)) _ ℂ) ∧
      W * Wᴴ = Y.Λ.bim.l pc ∧
      (∀ η, W * (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix (stringWire d (l :: L)) _ ℂ)) = Y.Λ.bim.l η * W) ∧
      (∀ η, Y.Λ.bim.r η * W = W * adjRight (shoreFamily M) sort (wordCarrier M d (l :: L)) η) ∧
      (∀ T : List Bool,
        Y.R T * (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) *
            ((W * Matrix.of fun (p : (shoreFamily M).Tup sort × stringWire d (l :: L)) (x : stringWire d (l :: L)) =>
              pc p.1 * if p.2 = x then (1 : ℂ) else 0) ⊗ₖ
              (1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ))) *
          ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ
            returning (shoreKindCharts M) sort pc T) =
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
            ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ
              (W * Matrix.of fun (p : (shoreFamily M).Tup sort × stringWire d (l :: L)) (x : stringWire d (l :: L)) =>
                pc p.1 * if p.2 = x then (1 : ℂ) else 0)) *
          SymPlGH.Paper.Section15Steps.stringPass d
            (finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc T)) (l :: L) *
          ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ
            returning (shoreKindCharts M) sort pc T)) ∧
      liftEncoding Y * W = capPassEnc
        (SymPlGH.Paper.Section15Steps.stringPass d
            (finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc [true])) (l :: L) *
          ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ
            returning (shoreKindCharts M) sort pc [true]))ᴴ (legCap (shoreKindCharts M) sort pc)ᴴ ∧
      ∀ u : Matrix Y.Λ.L ((shoreFamily M).Tup sort) ℂ, IsLiftedVector Y (fun _ => 1) u →
        Wᴴ * u = Matrix.of fun (p : (shoreFamily M).Tup sort × stringWire d (l :: L)) (g : (shoreFamily M).Tup sort) =>
          listRight (shoreFamily M) sort pc p.1 g := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, rnum, hsl, hsr, -⟩ := hpc
    have hne : lnum ≠ rnum := fun e => by rw [e, hsr] at hsl; exact Bool.noConfusion hsl
    refine ⟨N - 1, ?_⟩
    have h1 := lnum.isLt
    have h2 := rnum.isLt
    have : (lnum : ℕ) ≠ rnum := fun e => hne (Fin.ext e)
    omega
  have hseed := bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc
  refine ownPlaceIso_of M d hpc (bothSides_passesJunctionsAtPlace M xfer roots conj keep positive d sort hpc)
    (bothSides_letter_hostProduct M xfer roots conj keep positive d hpc)
    (fun b => bothSides_host_transparent M xfer roots conj keep positive d hpc b)
    (fun b => bothSides_hostHat_transparent M xfer roots conj keep positive d hpc b)
    (bothSides_hostHat_mem M hpc) (fun b => ?_) l L Y
  cases b
  · exact (hseed.2.1 [true]).1
  · exact (hseed.2.1 [true]).2

include xfer roots conj keep positive in
/-- **The adjoint of the cap of the leg at a place is realisable**, from `𝒩` to `H ⊗ M`. -/
theorem lcap_adjoint_realisable {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    ((shoreKindCharts M).listChart sort).Realisable
      ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [false])).tensor
        (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [true])))
      (legCap (shoreKindCharts M) sort pc)ᴴ := by
  have hper : 0 < period := Nat.pos_of_ne_zero (NeZero.ne period)
  have hLC := listChart_wire (M := M) xfer positive sort
  have ur := hLC.unitRight C conj keep
  have capA := ((capRealisable (M := M) sort hl hr xfer positive hper conj keep).1).adjoint C conj keep
  have εA := (concatsRealisable_kinds M xfer roots conj keep sort positive [false] [true]).adjoint C conj keep
  have cut := ((legHs_realisable M xfer roots conj keep sort positive hpc).tensor
    (legMs_realisable M xfer roots conj keep sort positive hpc)).adjoint C conj keep
  refine (((ur.comp capA).comp εA).comp cut).of_eq ?_
  simp only [legCap, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  unfold cap
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose]
  erw [mul_coordRelabel]
  rw [Matrix.submatrix_submatrix]
  rfl

include xfer roots conj keep positive in
/-- **The realisation read on the identification of (L3) is realisable**: `J_L (1_H ⊗ C^*)(ev^* ⊗ 1_L)`, from
`𝒩 ⊗ L` to `𝒩 ⊗ (Vᵛ V Vᵛ V)^n`, for the readout `J_L` at the place and the cut passage `C` of `L` through `V^c`. -/
theorem placeEnc_readout_realisable {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (L : List FineLetter) :
    (((shoreKindCharts M).listChart sort).tensor (stringWC M (d := d) L)).Realisable
      (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (realPow (wordLen L))))
      (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc) L *
        capPassEnc (SymPlGH.Paper.Section15Steps.stringPass d
            (finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc [true])) L *
          ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc [true]))ᴴ
          (legCap (shoreKindCharts M) sort pc)ᴴ) := by
  have hLC := listChart_wire (M := M) xfer positive sort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hMw := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have hX := stringWC_wire M xfer d L
  -- the readout
  obtain ⟨-, hlam0⟩ := place_legCap_gram hpc
  have hl0 : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hlam0.ne'
  have hl0K : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t =
      ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) :=
    ⟨(pair.rightSupport.card : D.presentation.field.K) * pair.leftSupport.card * (q : D.presentation.field.K)⁻¹, by
      rw [map_mul, map_mul, map_inv₀, map_natCast, map_natCast, map_natCast]; push_cast; rfl⟩
  have hJ := stringJ_realisable M xfer roots conj keep d sort positive hpc
    (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) _ hl0 hl0K L
  -- the cut passage through `V^c`
  have hSP := stringPass_realisable_of M xfer conj keep d hMw
    (finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc [true]))
    (finePassOf_blocks_herm M d sort pc _) (finePassOf_realisable M conj keep d sort _) L
  have hQ := hX.tensor (kindList_returning_realisable M xfer roots conj keep sort positive hpc [true])
  have hCa := (hQ.comp hSP).adjoint C conj keep
  have h1C := hH.tensor hCa
  -- the cap beside the string
  have hcap := ((lcap_adjoint_realisable M xfer roots conj keep positive hpc).tensor hX).comp
    (Realisable.assocR hH hMw hX)
  refine ((hcap.comp h1C).comp hJ).of_eq ?_
  rw [capPassEnc_eq]
  have e : capInsOf (Xw := stringWire d L) (legCap (shoreKindCharts M) sort pc)ᴴ =
      coordRelabel (Equiv.prodAssoc _ _ (stringWire d L)).symm *
        ((legCap (shoreKindCharts M) sort pc)ᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) := by
    rw [coordRelabel_mul]
    ext ⟨h, m, x⟩ ⟨g, x'⟩
    simp [capInsOf, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [e]

/-- **The chart read from the product of the lifts of `F_R` and `F_L`**: `T = (1 ⊗ χ) W^* U^*`, from
`P_R ⊗_𝒩 P_L` (identified with the lift of `F_R F_L` by `U`, and its part at the place with `p 𝒩 ⊗ F_R F_L` by `W`) to
`𝒩 ⊗ V Vᵛ`. -/
def liftedChart {Lz L₁ L₂ : Type} [Fintype Lz] [DecidableEq Lz] [Fintype L₁] [DecidableEq L₁] [Fintype L₂]
    [DecidableEq L₂] (W : Matrix Lz ((shoreFamily M).Tup sort × stringWire d chartWord) ℂ)
    (U : Matrix (L₁ × L₂) Lz ℂ) : Matrix ((shoreFamily M).Tup sort × strType q [true, false]) (L₁ × L₂) ℂ :=
  ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ chartLegs M d) * Wᴴ * Uᴴ

set_option maxHeartbeats 1600000 in
include lxfer in
/-- **Lemma 15.61, the chart is passed by the lifts of grade zero**, at the passages of Lemma 15.39: at a place `c`,
for the lifts `P_R`, `P_L` of `F_R`, `F_L` and the lift `Z` of `F_R F_L` with the identification `U` of `Z` with
`P_R ⊗_𝒩 P_L` (L2), there is the identification `W : p 𝒩 ⊗ F_R F_L → p Z` of rule (L3) (carrying both actions, the
right one through the passage of the lists through `F_R F_L`), and the chart `T = (1 ⊗ χ) W^* U^*`, read as a map from
the part at `c` of `P_R ⊗_𝒩 P_L`, is a unitary onto `(V Vᵛ)^c` that commutes with the two actions; it is realisable,
read through the realisation `ρ_Z U^*` of the product; and it commutes with the passages of the lift of every object
of grade zero, at every place `c'`: with the passage of that lift through the product (read through `U`) and with
its passage through `V Vᵛ`. -/
theorem bothSides_liftedChart {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (hpc' : IsPlace M sort pc')
    (PR : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(true, false)])
    (PL : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(false, false)])
    (Z : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) chartWord)
    (U : Matrix (PR.Λ.L × PL.Λ.L) Z.Λ.L ℂ)
    (hU : IsProductLift PR PL Z (stringJuxt d [(true, false)] [(false, false)]) U) :
    ∃ W : Matrix Z.Λ.L ((shoreFamily M).Tup sort × stringWire d chartWord) ℂ,
      (Wᴴ * W = listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix (stringWire d chartWord) _ ℂ) ∧
        W * Wᴴ = Z.Λ.bim.l pc ∧
        (∀ η, W * (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix (stringWire d chartWord) _ ℂ)) =
          Z.Λ.bim.l η * W) ∧
        (∀ η, Z.Λ.bim.r η * W = W * adjRight (shoreFamily M) sort (wordCarrier M d chartWord) η) ∧
        ∀ T : List Bool,
          Z.R T * (balanceWith sort Z.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) *
              ((W * Matrix.of fun (p : (shoreFamily M).Tup sort × stringWire d chartWord) (x : stringWire d chartWord) =>
                pc p.1 * if p.2 = x then (1 : ℂ) else 0) ⊗ₖ
                (1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ))) *
            ((1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ) ⊗ₖ
              returning (shoreKindCharts M) sort pc T) =
          balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Z.Λ.bim.l *
              ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ
                (W * Matrix.of fun (p : (shoreFamily M).Tup sort × stringWire d chartWord)
                  (x : stringWire d chartWord) => pc p.1 * if p.2 = x then (1 : ℂ) else 0)) *
            SymPlGH.Paper.Section15Steps.stringPass d
              (finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc T)) chartWord *
            ((1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ) ⊗ₖ
              returning (shoreKindCharts M) sort pc T)) ∧
      (liftedChart M d W U)ᴴ * liftedChart M d W U =
        (PR.Λ.bim.l pc ⊗ₖ (1 : Matrix PL.Λ.L PL.Λ.L ℂ)) * balanceWith sort PR.Λ.bim.r PL.Λ.bim.l ∧
      liftedChart M d W U * (liftedChart M d W U)ᴴ = returning (shoreKindCharts M) sort pc [true, false] ∧
      (∀ η, liftedChart M d W U * (PR.Λ.bim.l η ⊗ₖ (1 : Matrix PL.Λ.L PL.Λ.L ℂ)) =
          adjLeft (shoreFamily M) sort η * liftedChart M d W U ∧
        liftedChart M d W U * ((1 : Matrix PR.Λ.L PR.Λ.L ℂ) ⊗ₖ PL.Λ.bim.r η) =
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true, false]) η * liftedChart M d W U) ∧
      (shoreKindCharts M).Realisable sort (realPow (wordLen chartWord)) [true, false]
        (((placeScale pair chartWord : ℝ) : ℂ)⁻¹ • (liftedChart M d W U * U *
          (realOfString (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Z)ᴴ)) ∧
      ∀ (X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)))
        (Y' : Lifted X'),
        Y'.R [true, false] * ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ liftedChart M d W U) =
          (liftedChart M d W U ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) *
            ((U ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) *
              liftCross Y' Z (wordLen chartWord)
                (realOfString (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Z)
                (placeScale pair chartWord) *
              ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ Uᴴ)) := by
  obtain ⟨W, w1, w2, w3, w4, w5, wenc, wunit⟩ :=
    bothSides_ownPlaceIso M xfer roots conj keep positive d hpc (true, false) [(false, false)] Z
  refine ⟨W, ⟨w1, w2, w3, w4, w5⟩, ?_⟩
  obtain ⟨hU1, hU2, hUl, hUr, -⟩ := hU
  have hcen := (isPlace_facts hpc).2.2
  have hcp := realisableCentralProjection_place M xfer roots conj keep positive hpc
  have hpp := hcp.2.1
  set Dm : Matrix ((shoreFamily M).Tup sort × strType q [true, false])
      ((shoreFamily M).Tup sort × stringWire d chartWord) ℂ :=
    (1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ chartLegs M d with hDm
  have hTdef : liftedChart M d W U = Dm * Wᴴ * Uᴴ := rfl
  have hD : Dmᴴ * Dm = 1 := by
    rw [hDm, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      chartLegs_isometry, Matrix.one_kronecker_one]
  -- the adjoints of the identifications carry the actions
  have hLp : listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ) *
      (listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ)) =
      listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← listLeft_mul, hpp]
  have hWl : ∀ η, Wᴴ * Z.Λ.bim.l η =
      (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ)) * Wᴴ := by
    intro η
    refine iso_adjoint_comm W _ _ w1 w2 hLp _ _ (w3 η).symm ?_ ?_
    · rw [← (Z.Λ.bim.isLeftActionOf).mul, ← (Z.Λ.bim.isLeftActionOf).mul, hcen]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← listLeft_mul, ← listLeft_mul,
        hcen]
  have hWr : ∀ η, Wᴴ * Z.Λ.bim.r η = adjRight (shoreFamily M) sort (wordCarrier M d chartWord) η * Wᴴ := by
    intro η
    refine iso_adjoint_comm W _ _ w1 w2 hLp _ _ (w4 η) (Z.Λ.bim.comm pc η).symm ?_
    exact (adjLeft_adjRight_comm (shoreFamily M) sort _ pc η).symm
  have hbl : ∀ η, (PR.Λ.bim.l η ⊗ₖ (1 : Matrix PL.Λ.L PL.Λ.L ℂ)) * balanceWith sort PR.Λ.bim.r PL.Λ.bim.l =
      balanceWith sort PR.Λ.bim.r PL.Λ.bim.l * (PR.Λ.bim.l η ⊗ₖ (1 : Matrix PL.Λ.L PL.Λ.L ℂ)) := by
    intro η
    rw [balanceWith, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, PR.Λ.bim.comm]
  have hbr : ∀ η, ((1 : Matrix PR.Λ.L PR.Λ.L ℂ) ⊗ₖ PL.Λ.bim.r η) * balanceWith sort PR.Λ.bim.r PL.Λ.bim.l =
      balanceWith sort PR.Λ.bim.r PL.Λ.bim.l * ((1 : Matrix PR.Λ.L PR.Λ.L ℂ) ⊗ₖ PL.Λ.bim.r η) := by
    intro η
    rw [balanceWith, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, PL.Λ.bim.comm]
  have h11 : (1 : Matrix Z.Λ.L Z.Λ.L ℂ) * 1 = 1 := Matrix.one_mul 1
  have hUl' : ∀ η, Uᴴ * (PR.Λ.bim.l η ⊗ₖ (1 : Matrix PL.Λ.L PL.Λ.L ℂ)) = Z.Λ.bim.l η * Uᴴ := fun η =>
    iso_adjoint_comm U _ _ hU1 hU2 h11 _ _ (hUl η).symm (hbl η) (by rw [Matrix.mul_one, Matrix.one_mul])
  have hUr' : ∀ η, Uᴴ * ((1 : Matrix PR.Λ.L PR.Λ.L ℂ) ⊗ₖ PL.Λ.bim.r η) = Z.Λ.bim.r η * Uᴴ := fun η =>
    iso_adjoint_comm U _ _ hU1 hU2 h11 _ _ (hUr η).symm (hbr η) (by rw [Matrix.mul_one, Matrix.one_mul])
  have hTU : liftedChart M d W U * U = Dm * Wᴴ := by
    rw [hTdef, Matrix.mul_assoc, hU1, Matrix.mul_one]
  have hTl : ∀ η, liftedChart M d W U * (PR.Λ.bim.l η ⊗ₖ (1 : Matrix PL.Λ.L PL.Λ.L ℂ)) =
      adjLeft (shoreFamily M) sort η * liftedChart M d W U := by
    intro η
    rw [hTdef, Matrix.mul_assoc, hUl', ← Matrix.mul_assoc, Matrix.mul_assoc Dm, hWl, ← Matrix.mul_assoc,
      hDm, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      show adjLeft (Y := strType q [true, false]) (shoreFamily M) sort η =
        listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix (strType q [true, false]) _ ℂ) from rfl,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hTr : ∀ η, liftedChart M d W U * ((1 : Matrix PR.Λ.L PR.Λ.L ℂ) ⊗ₖ PL.Λ.bim.r η) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true, false]) η * liftedChart M d W U := by
    intro η
    rw [hTdef, Matrix.mul_assoc, hUr', ← Matrix.mul_assoc, Matrix.mul_assoc Dm, hWr, ← Matrix.mul_assoc,
      hDm, adjRight_carrierHom sort _ _ _ (chartLegs_hom M d) η]
    simp only [Matrix.mul_assoc]
  have hFreal : (shoreKindCharts M).Realisable sort (realPow (wordLen chartWord)) [true, false]
      (((placeScale pair chartWord : ℝ) : ℂ)⁻¹ • (liftedChart M d W U * U *
        (realOfString (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Z)ᴴ)) := by
    obtain ⟨hν0, t, ht⟩ := placeScale_field M chartWord
    have hBm := placeEnc_readout_realisable M xfer roots conj keep positive d hpc chartWord
    have hDr := (listChart_wire (M := M) xfer positive sort).tensor
      (chartLegs_realisable M d xfer roots conj keep positive)
    have hF := ((hBm.adjoint C conj keep).comp hDr).smul (inv_ne_zero (fun h0 : t = 0 => hν0 (by
      have := ht; rw [h0, map_zero] at this; exact_mod_cast this.symm)))
    rw [map_inv₀, ht] at hF
    refine hF.of_eq ?_
    rw [hTU, realOfString, ← wenc]
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rfl
  refine ⟨?_, ?_, fun η => ⟨hTl η, hTr η⟩, hFreal, ?_⟩
  · -- the part at the place
    rw [hTdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    have e : U * (W * Dmᴴ) * (Dm * Wᴴ * Uᴴ) = U * (W * Wᴴ) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Dmᴴ Dm, hD, Matrix.one_mul]
    rw [e, w2, hUl, Matrix.mul_assoc, hU2]
  · -- onto `(V Vᵛ)^c`
    rw [returning_chart M d hpc, hTdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have e : Dm * Wᴴ * Uᴴ * (U * (W * Dmᴴ)) = Dm * (Wᴴ * W) * Dmᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
    rw [e, w1, hDm, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  · -- the passages of the lifts of grade zero
    intro X' Y'
    set ρ := realOfString (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Z
      with hρdef
    set ν := placeScale pair chartWord with hνdef
    have hR := bothSides_capConcat_rows M xfer roots conj keep positive
    have hC := bothSides_capConcat_cols M xfer roots conj keep positive
    have hex := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc
    have h39 := finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc
    have hJZ := bothSides_stringReadout M xfer roots conj keep positive d hpc hex.2
    obtain ⟨hρ, hρunit⟩ := hJZ.1.1 chartWord Z
    have hν0 : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.1)
    obtain ⟨-, -, -, hL4, hL5⟩ := bothSides_rules M lxfer xfer roots conj keep positive d hpc' Y' Y'
    -- `R (1 ⊗ ρ) = (ρ ⊗ 1) c`
    have hE := relRule_realisation hL4 hρ
    have hEρ : ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) * ρ = ρ := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, hρ.2.1, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        inv_mul_cancel₀ hν0, one_smul]
    have hRρ : Y'.R (realPow (wordLen chartWord)) * ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ ρ) =
        (ρ ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * liftCross Y' Z (wordLen chartWord) ρ ν := by
      unfold liftCross
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        ← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.smul_kronecker]
      have k : Y'.R (realPow (wordLen chartWord)) * ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ ((ν : ℂ)⁻¹ • (ρ * ρᴴ))) =
          (((ν : ℂ)⁻¹ • (ρ * ρᴴ)) ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * Y'.R (realPow (wordLen chartWord)) := hE
      rw [← k, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEρ]
    -- the chart read through the realisation
    set F := ((ν : ℝ) : ℂ)⁻¹ • (liftedChart M d W U * U * ρᴴ) with hFdef
    have hFρ : F * ρ = liftedChart M d W U * U := by
      rw [hFdef, Matrix.smul_mul, Matrix.mul_assoc _ ρᴴ, hρ.2.1, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        inv_mul_cancel₀ hν0, one_smul]
    have hFact : ActsCommute M sort (realPow (wordLen chartWord)) [true, false] F := by
      intro η
      have hc := realisation_comm hρ η
      constructor
      · rw [hFdef, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hc.2.1, ← Matrix.mul_assoc,
          Matrix.mul_assoc _ U, hUl, ← Matrix.mul_assoc, hTl]
        simp only [Matrix.mul_assoc]
        rfl
      · rw [hFdef, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hc.2.2.2, ← Matrix.mul_assoc,
          Matrix.mul_assoc _ U, hUr, ← Matrix.mul_assoc, hTr]
        simp only [Matrix.mul_assoc]
        rfl
    -- the products of the realised units at `c`
    have hgl : ∀ η, realUnitPow M sort pc (wordLen chartWord) * listLeft (shoreFamily M) sort η =
        adjLeft (shoreFamily M) sort η * realUnitPow M sort pc (wordLen chartWord) :=
      fun η => realUnitPow_listLeft pc _ η
    have hgr : ∀ η, realUnitPow M sort pc (wordLen chartWord) * listRight (shoreFamily M) sort η =
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen chartWord))) η *
          realUnitPow M sort pc (wordLen chartWord) :=
      fun η => realUnitPow_listRight pc hcen _ η
    have hgp := realUnitPow_passed_holds M xfer roots conj keep positive d lxfer hR hC hpc hpc' Y' (wordLen chartWord)
    obtain ⟨u, hu⟩ := liftedString_unit_exists hpc h39 Z
    obtain ⟨c, hc0, hρu⟩ := hρunit u hu
    have hc0' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc0)
    have hLR := listLeft_eq_listRight_of_central sort pc hcen
    -- the chart of the unit is `√f` times the cup, cut by the place
    have hDcup : Dm * (Matrix.of fun (p : (shoreFamily M).Tup sort × stringWire d chartWord)
          (g : (shoreFamily M).Tup sort) => listRight (shoreFamily M) sort pc p.1 g) =
        ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) •
          (cupMap' (shoreFamily M) sort * listRight (shoreFamily M) sort pc) := by
      ext ⟨g0, w⟩ g
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.mul_apply]
      simp only [hDm, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, cupMap', insertVec, legCupVec, smul_eq_mul]
      rw [Finset.sum_eq_single g0 (fun x _ hx => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hx)) (by simp)]
      simp only [if_true]
      rw [← Finset.sum_mul, chartLegs_rowSum]
      split_ifs <;> ring
    have hFg : F * realUnitPow M sort pc (wordLen chartWord) =
        (((c : ℂ)⁻¹ * ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ))) •
          (adjLeft (Y := strType q [true, false]) (shoreFamily M) sort pc * cupMap' (shoreFamily M) sort) := by
      have e : realUnitPow M sort pc (wordLen chartWord) = (c : ℂ)⁻¹ • (ρ * u) := by
        rw [hρu, smul_smul, inv_mul_cancel₀ hc0', one_smul]
      rw [e, Matrix.mul_smul, ← Matrix.mul_assoc, hFρ, hTU, Matrix.mul_assoc, wunit u hu, hDcup, smul_smul,
        ← cupMap'_adjLeft, hLR]
    -- it is not zero
    have hpc0 : pc ≠ 0 := by
      intro h0
      apply (bothSidesFP M xfer roots conj keep positive d sort hpc []).seed_ne
      rw [(bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc).1 []]
      funext z
      simp [Corner.stringSeedAt, h0]
    have hcupne : adjLeft (Y := strType q [true, false]) (shoreFamily M) sort pc * cupMap' (shoreFamily M) sort ≠ 0 := by
      intro h0
      rw [← cupMap'_adjLeft] at h0
      apply hpc0
      have hi : ∃ i : Fin q, True := ⟨⟨0, positive⟩, trivial⟩
      obtain ⟨i, -⟩ := hi
      funext g0
      have k := congrFun (congrFun h0 (g0, (⟨i, ⟨i, PUnit.unit⟩⟩ : strType q [true, false])))
      refine (listLeft_rowSum sort pc g0).symm.trans (Finset.sum_eq_zero fun g _ => ?_)
      have k' := k g
      simp only [Matrix.mul_apply, cupMap', insertVec, legCupVec, Matrix.of_apply, Matrix.zero_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, if_true, one_mul] at k'
      exact k'
    have hFg0 : F * realUnitPow M sort pc (wordLen chartWord) ≠ 0 := by
      rw [hFg]
      refine smul_ne_zero (mul_ne_zero (inv_ne_zero hc0') ?_) hcupne
      have hf := fnum_pos S.charts.right S.charts.left
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hf).ne'
    -- and it is passed unchanged
    have hLrel : relRule Y' [true, false] (adjLeft (Y := strType q [true, false]) (shoreFamily M) sort pc) := by
      refine hL4 [true, false] _ ?_ ((isPlace_facts hpc).1 _).1 ?_
      · exact (kindList_place_actions_realisable M xfer roots sort conj keep hpc
          ((shoreKindCharts M).strCarrier [true, false]) ((shoreKindCharts M).legString [true, false])
          (legString_wire (M := M) C positive [true, false])
          (fun s => strCarrier_pass_mem_side M xfer C positive s [true, false])).1
      · intro η
        refine ⟨?_, adjLeft_adjRight_comm (shoreFamily M) sort _ pc η⟩
        rw [← adjLeft_mul, ← adjLeft_mul, hcen]
    have hcup := (bothSides_placesCups M lxfer xfer roots conj keep positive d hpc' Y').2.2.2.1
    have hFgp : LiftPassesUnchanged Y' [true, false] (F * realUnitPow M sort pc (wordLen chartWord)) := by
      rw [hFg]
      exact passes_smul Y' (passes_of_relRule Y' hLrel hcup) _
    have hanch := (hL5 (realPow (wordLen chartWord)) [true, false] F (realUnitPow M sort pc (wordLen chartWord))
      hFreal hFact hgl hgr hFg0 hgp hFgp).1
    have hanch' : Y'.R [true, false] * ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ F) =
        (F ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * Y'.R (realPow (wordLen chartWord)) := hanch
    have hT : liftedChart M d W U = F * ρ * Uᴴ := by
      rw [hFρ, hTdef]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
    calc Y'.R [true, false] * ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ liftedChart M d W U)
        = Y'.R [true, false] * ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ F) * ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ ρ) *
            ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ Uᴴ) := by
          rw [hT, show (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ (F * ρ * Uᴴ) = ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ F) *
              ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ ρ) * ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ Uᴴ) by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]]
          simp only [Matrix.mul_assoc]
      _ = (F ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * (ρ ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) *
            liftCross Y' Z (wordLen chartWord) ρ ν * ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ Uᴴ) := by
          rw [hanch', Matrix.mul_assoc (F ⊗ₖ _), hRρ]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hFρ,
            show (liftedChart M d W U * U) ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) =
              (liftedChart M d W U ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * (U ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) by
              rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
          simp only [Matrix.mul_assoc]

end Corner

end Concrete

end SymPlGH.Paper.Section15Steps
