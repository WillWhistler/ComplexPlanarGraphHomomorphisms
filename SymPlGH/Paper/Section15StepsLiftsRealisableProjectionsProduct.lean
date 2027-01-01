module

public import SymPlGH.Paper.Section15StepsLiftsStringReadoutLifts
public import SymPlGH.Paper.Section15StepsLiftsOfMaps
public import SymPlGH.Paper.Section15StepsLiftsCrossSingle
public import SymPlGH.Paper.Section15StepsLiftsPaddingsRealisable

/-!
# Section 15.11, Lemma 15.47: the lifted product read through the realisations

For the lift `P` of the string of one letter `l = (b, false)` at a place, read out by `ρ = J A`
(`J = J_{[l]}` the readout of the letter, `A` the encoding of the lift), the lifted product
`μ^♮ : P ⊗_𝒩 P → P` read through the realisations, `f = ρ μ^♮ ρ_{PP}^*` with `ρ_{PP} = ε (ρ ⊗ ρ) U`, is an
explicit composite of maps of strings of wires:

`f = λ₀⁻¹ J S_host^* S_host (1 ⊗ μ ⊗ 1) J'^*`,

where `S_host` is the host sandwich of the lift, `μ` the product of the fine wire, and
`J' = ε (J ⊗ J) j(F')` the readout of the juxtaposition with the splitter `F' = (D_host ⊗ 1)(1 ⊗ Ω)` of the
passage of the letter through the host.

* `juxtSplit_mul_cut`, `liftEncoding_cut_leg`: the splitter cut by the leg `M`, and the encoding cut by it.
* `juxtMat_encoding_cut`: `ε (J₁ ⊗ J₂)(1 ⊗ F_W) A = ε (J₁ ⊗ J₂) j(F') A`.
* `letterProduct_eq`: the formula for `f`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Hh Mm W W₁ W₂ : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm] [Fintype W]
  [DecidableEq W] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]

/-- **The splitter cut by the leg**: `j(F₂) (1 ⊗ 1 ⊗ P) = j(F₂ (1 ⊗ P))`. -/
theorem juxtSplit_mul_cut (F₂ : Matrix (Mm × (Hh × (W₂ × Mm))) (W₂ × Mm) ℂ) (e : W ≃ W₁ × W₂)
    (Pm : Matrix Mm Mm ℂ) :
    juxtSplit F₂ e * ((1 : Matrix Hh Hh ℂ) ⊗ₖ ((1 : Matrix W W ℂ) ⊗ₖ Pm)) =
      juxtSplit (F₂ * ((1 : Matrix W₂ W₂ ℂ) ⊗ₖ Pm)) e := by
  ext b ⟨h, w, m⟩
  simp only [juxtSplit, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

end Generic

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The encoding is cut by the leg `M`**: `(1 ⊗ 1 ⊗ l(p_c)) A = A`. -/
theorem liftEncoding_cut_leg {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc)) * liftEncoding Y = liftEncoding Y := by
  have hc := phi_adjoint_cut Y hP
  ext ⟨h, x, m⟩ y
  have k : ∀ m' : Gm, ∑ m'' : Gm, legMs (q := q) sort pc m m'' * (Y.Λ.φ)ᴴ (x, m'') (m', y) = (Y.Λ.φ)ᴴ (x, m) (m', y) := by
    intro m'
    have k := congrFun (congrFun hc (x, m)) (m', y)
    erw [WordOpening.one_kronecker_mul_apply] at k
    exact k
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single h (fun h' _ hh => by
      refine Finset.sum_eq_zero fun _ _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hh]) (by simp)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x (fun x' _ hx => by
      refine Finset.sum_eq_zero fun _ _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hx]) (by simp)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, liftEncoding, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [← k m', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [legMs, adjLeft, Matrix.kroneckerMap_apply]; ring

/-- **The readout of a juxtaposition on the encoding, with the splitter cut by the leg**:
`ε (J₁ ⊗ J₂)(1 ⊗ F_{W₂}) A = ε (J₁ ⊗ J₂) j(F') A`, `F' = (D_host ⊗ 1)(1 ⊗ Ω)` the splitting of the passage of `W₂`
through the host. -/
theorem juxtMat_encoding_cut (hpc : IsPlace M sort pc) (L₁ L₂ : List FineLetter)
    (J₁ : Matrix (G × strType q (realPow (wordLen L₁))) (Gh × (stringWire d L₁ × Gm)) ℂ)
    (J₂ : Matrix (G × strType q (realPow (wordLen L₂))) (Gh × (stringWire d L₂ × Gm)) ℂ)
    (Y₁₂ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) (L₁ ++ L₂)) :
    juxtMat M d sort pc FP L₁ L₂ J₁ J₂ * liftEncoding Y₁₂ =
      strConcatTo (shoreKindCharts M) sort (realPow (wordLen L₁)) (realPow (wordLen L₂)) (realPow (wordLen (L₁ ++ L₂)))
          (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]) *
        ((J₁ ⊗ₖ J₂) * juxtSplit (hostSplit (capVec M sort pc) (liftHostPass (M := M) (sort := sort)
          (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L₂)))
          (stringAppendEquiv d L₁ L₂)) * liftEncoding Y₁₂ := by
  obtain ⟨hP, -, -, -⟩ := place_leg_facts M sort hpc
  rw [readout_juxt_eq (juxtMat M d sort pc FP L₁ L₂ J₁ J₂)
    (strConcatTo (shoreKindCharts M) sort (realPow (wordLen L₁)) (realPow (wordLen L₂)) (realPow (wordLen (L₁ ++ L₂)))
      (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]))
    J₁ J₂ (hostSplitter FP L₂) (stringAppendEquiv d L₁ L₂) (fun z h w m => rfl)]
  conv_lhs => rw [← liftEncoding_cut_leg Y₁₂ hP]
  rw [hostSplit_string hpc L₂, ← juxtSplit_mul_cut]
  simp only [Matrix.mul_assoc]

variable (M d sort pc) in
/-- **The readout of the juxtaposition of two letters `l l`**, with the splitter cut by the leg:
`J' = ε (J_{[l]} ⊗ J_{[l]}) j(F')`. -/
def letterPairReadout (b : Bool) :
    Matrix (G × strType q (realPow 1 ++ realPow 1)) (Gh × (stringWire d [(b, false), (b, false)] × Gm)) ℂ :=
  strConcat (shoreKindCharts M) sort (realPow (wordLen [(b, false)])) (realPow (wordLen [(b, false)])) *
    ((letterString M d sort pc (b, false) ⊗ₖ letterString M d sort pc (b, false)) *
      juxtSplit (hostSplit (capVec M sort pc) (liftHostPass (M := M) (sort := sort)
        (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [(b, false)])))
        (stringAppendEquiv d [(b, false)] [(b, false)]))

/-- **Lemma 15.47, proof: the lifted product read through the realisations.** For the lift `P` of the string of
one letter `(b, false)` with `ρ = J A`, the lifted product `μ^♮` of `μ` read through `U`:
`ρ μ^♮ ρ_{PP}^* = λ₀⁻¹ J S_host^* S_host (1 ⊗ μ ⊗ 1) J'^*`. -/
theorem letterProduct_eq (hpc : IsPlace M sort pc) (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U) (hμ : IsLiftOf P2 Pw (strMul d b) μl)
    (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) :
    letterString M d sort pc (b, false) * liftEncoding Pw * μl *
        (realProd (Pw := Pw) (P2 := P2) (letterString M d sort pc (b, false) * liftEncoding Pw) U)ᴴ =
      lam⁻¹ • (letterString M d sort pc (b, false) *
        ((hostSandwich (M := M) (pc := pc) (liftHostPass (M := M) (sort := sort)
            (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [(b, false)])))ᴴ *
          hostSandwich (M := M) (pc := pc) (liftHostPass (M := M) (sort := sort)
            (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [(b, false)]))) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ (strMul d b ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
        (letterPairReadout M d sort pc (FP := FP) b)ᴴ) := by
  obtain ⟨hP, -, hQ, -⟩ := place_leg_facts M sort hpc
  set J := letterString M d sort pc (b, false) with hJ
  have e1 : realProd (Pw := Pw) (P2 := P2) (J * liftEncoding Pw) U =
      letterPairReadout M d sort pc (FP := FP) b * liftEncoding P2 := by
    have h1 := juxtMat_encoding hpc J J Pw Pw P2 U hprod
    have h2 := juxtMat_encoding_cut hpc [(b, false)] [(b, false)] J J P2
    rw [h2] at h1
    unfold realProd letterPairReadout
    simp only [Matrix.mul_assoc] at h1 ⊢
    exact h1.symm
  have hnat := liftEncoding_adj_natural hμ.2.1
  have hS := hostSandwich_gram Pw lam hlam hgram hP hQ
  rw [e1, Matrix.conjTranspose_mul]
  calc J * liftEncoding Pw * μl * ((liftEncoding P2)ᴴ * (letterPairReadout M d sort pc (FP := FP) b)ᴴ)
      = J * liftEncoding Pw * (μl * (liftEncoding P2)ᴴ) * (letterPairReadout M d sort pc (FP := FP) b)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = J * (liftEncoding Pw * (liftEncoding Pw)ᴴ) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (strMul d b ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
          (letterPairReadout M d sort pc (FP := FP) b)ᴴ := by
        rw [← hnat]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← hS]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end Shores

end SymPlGH.Paper.Section15Steps
