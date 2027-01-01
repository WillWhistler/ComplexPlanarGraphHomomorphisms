module

public import SymPlGH.Paper.Section15StepsLiftsJunctionPadding
public import SymPlGH.Paper.Section15StepsLiftsConcatMiddle
public import SymPlGH.Paper.Section15StepsLiftsRulesPadding
public import SymPlGH.Paper.Section15StepsLiftsOfMaps
public import SymPlGH.Paper.Section15StepsLiftsCrossJuxt
public import SymPlGH.Paper.Section15StepsLiftsPassingRealisable
public import SymPlGH.Paper.Section15StepsLiftsStringLiftMaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.43 (8b), rule (L1): letter by letter

At a place of the distinguished classes, for an object whose passages through the padded strings pass the
junctions `ev_{T,T'} : T⁺ ⊗ T'⁺ → (T T')⁺` (15.padproduct), the passage of the lift through a concatenation is made
letter by letter: `R_{X,T T'} = (ε ⊗ 1)(1 ⊗ R_{X,T'})(R_{X,T} ⊗ 1)(1 ⊗ ε^*)` (`liftR_append_of_junction`), hence (L1)
(`rule_L1_of_junction`).

The padding of the right side is computed through the junction: the paddings of `T` and `T'` glued by `ev_{T,T'}`
are the padding of `T T'` (`junction_padConc`), the vector `ev^*(𝟙)` inserted between the two strings is cancelled
by the cap (`ev ev^* = λ₀`), and in the middle the Morita clause of the lift turns the cap into the coproduct of the
unit, which the two actions on the strings close up (`capMid_succPass_insertMid`). The padding is faithful
(`liftMap_eq_of_padGen`).

* `coUnit_leftAction_sum`: `∑_p t_p l(e_{p₁}) l(e_{p₂}) = 1`.
* `junctionKev_eq`, `capMid_insertMid_shore`, `lift_middle`: the three ingredients at the shores.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Frame

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

/-- **The product over `𝒩` closes on a left action**: `∑_p t_p l(e_{p₁}) l(e_{p₂}) = 1`, `t = m^*(1)`. -/
theorem coUnit_leftAction_sum {X : Type} [Fintype X] [DecidableEq X] (lX : (F.Tup sort → ℂ) → Matrix X X ℂ)
    (hl : IsLeftActionOf sort lX) :
    ∑ g, ∑ y, coUnit (F.frameMul sort) (F.frameUnit sort) (g, y) •
      (lX (Pi.single g 1) * lX (Pi.single y 1)) = 1 := by
  have hfp : ∀ (a b z : F.Tup sort), F.frameProd sort (Pi.single a 1) (Pi.single b 1) z = F.frameMul sort z (a, b) := by
    intro a b z
    simp only [CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have e : ∀ a b : F.Tup sort, lX (Pi.single a 1) * lX (Pi.single b 1) =
      ∑ z, F.frameMul sort z (a, b) • lX (Pi.single z 1) := by
    intro a b
    rw [← hl.mul, hl.expand]
    exact Finset.sum_congr rfl fun z _ => by rw [hfp]
  simp only [e, Finset.smul_sum, smul_smul]
  have h1 : ∀ z : F.Tup sort, ∑ g, ∑ y,
      (coUnit (F.frameMul sort) (F.frameUnit sort) (g, y) * F.frameMul sort z (g, y)) • lX (Pi.single z 1) =
      F.frameUnit sort z • lX (Pi.single z 1) := by
    intro z
    rw [← Fintype.sum_prod_type' (fun g y => (coUnit (F.frameMul sort) (F.frameUnit sort) (g, y) *
      F.frameMul sort z (g, y)) • lX (Pi.single z 1)), ← Finset.sum_smul, coUnit_prod]
    rfl
  calc _ = ∑ z, ∑ g, ∑ y, (coUnit (F.frameMul sort) (F.frameUnit sort) (g, y) * F.frameMul sort z (g, y)) •
        lX (Pi.single z 1) := by
        conv_lhs => enter [2, g]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = _ := by simp only [h1]; rw [← hl.expand, hl.unit]

end Frame

theorem mul_one_kron_one {A X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (B : Matrix A (X × Z) ℂ) : B * ((1 : Matrix X X ℂ) ⊗ₖ (1 : Matrix Z Z ℂ)) = B := by
  rw [Matrix.one_kronecker_one, Matrix.mul_one]

theorem kron_one_of_mul {A B Cc X : Type} [Fintype B] [Fintype X] [DecidableEq X] (P : Matrix A B ℂ)
    (Q : Matrix B Cc ℂ) : (P * Q) ⊗ₖ (1 : Matrix X X ℂ) = (P ⊗ₖ (1 : Matrix X X ℂ)) * (Q ⊗ₖ (1 : Matrix X X ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}

section Fixed

variable {N : ℕ} {sort : Fin (N + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Ks" => shoreKindCharts M

/-- **The junction read on the paddings is the cut of the legs after the cap of the middle.** -/
theorem junctionKev_eq (T T' : List Bool) :
    junctionKev M sort pc T T' =
      ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q (T ++ T')) (G × strType q (T ++ T')) ℂ)) ⊗ₖ
          legHs Ks sort pc) *
        capMid (strConcat Ks sort T T') (legCap Ks sort pc)
          (fun g => adjLeft (Y := strType q T') (shoreFamily M) sort (Pi.single g 1)) := by
  ext ⟨⟨a₀, w⟩, d₀⟩ ⟨⟨⟨a, u⟩, b⟩, ⟨⟨c, u'⟩, d⟩⟩
  simp only [junctionKev, capMid, evLeft, kevEquiv, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.coe_fn_mk, id, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> ring

/-- **The cap cancels the inserted vector** `Ω = ev^*(𝟙)`: `capMid insertMid = λ₀ ε_{T,T'}`. -/
theorem capMid_insertMid_shore (lam : ℂ)
    (hgram : legCap Ks sort pc * (legCap Ks sort pc)ᴴ = lam • 1) (T T' : List Bool) :
    capMid (strConcat Ks sort T T') (legCap Ks sort pc)
        (fun g => adjLeft (Y := strType q T') (shoreFamily M) sort (Pi.single g 1)) *
      insertMid (Ut := G × strType q T) (Vt := G × strType q T')
        ((legCap Ks sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) =
      lam • (((1 : Matrix Gm Gm ℂ) ⊗ₖ strConcat Ks sort T T') ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
  refine capMid_insertMid _ _ _ _ lam fun v u' => ?_
  have hev : ∀ g, ∑ h, ∑ m, legCap Ks sort pc g (h, m) * ((legCap Ks sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (h, m) =
      lam := by
    intro g
    have k := congrFun (Matrix.mulVec_mulVec ((shoreFamily M).frameUnit sort) (legCap Ks sort pc)
      (legCap Ks sort pc)ᴴ) g
    rw [hgram, Matrix.smul_mulVec, Matrix.one_mulVec] at k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul,
      CodeFamily.frameUnit, mul_one] at k ⊢
    exact k
  have hu := (isLeftActionOf_adjLeft (Y := strType q T') (F := shoreFamily M) (sort := sort)).expand
    ((shoreFamily M).frameUnit sort)
  rw [adjLeft_unit] at hu
  have k := congrFun (congrFun hu v) u'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, CodeFamily.frameUnit, one_mul] at k
  simp only [hev, ← Finset.mul_sum, ← k, Matrix.one_apply]

end Fixed

section Lift

variable {N : ℕ} {sort : Fin (N + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo : Type} [Fintype Xo] [instDecXo : DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

include instDecXo

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Ks" => shoreKindCharts M

/-- **The middle of a lift contracts to the coproduct of the unit** (the Morita clause): the vector `ev^*(𝟙)`
inserted, `ψ` and `φ` applied and the cap taken is `λ₀ ∑ t_{(g, y)} l(e_y)`. -/
theorem lift_middle (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (g : G)
    (l₄ l₁ : Y.Λ.L) :
    ∑ h₁, ∑ m₂, legCap Ks sort pc g (h₁, m₂) *
        midMor Y.Λ.φ Y.Λ.ψ ((legCap Ks sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) h₁ m₂ l₄ l₁ =
      legSize M * ∑ y, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) (g, y) *
        Y.Λ.bim.l (Pi.single y 1) l₄ l₁ := by
  obtain ⟨hP, hQ, -, -, hgram⟩ := isPlace_legs hpc
  have hm : ∀ h₁ m₂, midMor Y.Λ.φ Y.Λ.ψ ((legCap Ks sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) h₁ m₂ l₄ l₁ =
      ∑ m', (Y.Λ.φ * Y.Λ.φᴴ) (m₂, l₄) (m', l₁) * ((legCap Ks sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (h₁, m') := by
    intro h₁ m₂
    have k := congrFun (Y.Λ.morita (Pi.single l₁ 1)) (h₁, (m₂, l₄))
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, Pi.single_apply, mul_ite, ite_mul,
      mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at k
    unfold midMor
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Eq.trans ?_ (k.trans ?_)
    · simp only [Finset.sum_mul]
      conv_lhs => rw [Finset.sum_comm]
      conv_lhs => enter [2, a]; rw [Finset.sum_comm]
      conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
      conv_lhs => enter [2, a, 2, b, 2, c]; rw [Finset.sum_comm]
    · simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  have hE : ∀ m₂ m', (Y.Λ.φ * Y.Λ.φᴴ) (m₂, l₄) (m', l₁) = ∑ p : G × G,
      coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
        (legMs (q := q) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1)) m₂ m' *
        Y.Λ.bim.l (Pi.single p.2 1) l₄ l₁ := by
    intro m₂ m'
    rw [Y.Λ.φ_range, balanceWith, Matrix.mul_sum]
    simp only [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.kroneckerMap_apply, mul_assoc]
  have hB : ∀ p : G × G, ∑ h₁, ∑ m₂, legCap Ks sort pc g (h₁, m₂) *
      ∑ m', (legMs (q := q) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1)) m₂ m' *
        ((legCap Ks sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (h₁, m') =
      legSize M * (if g = p.1 then 1 else 0) := by
    intro p
    have e1 : legCap Ks sort pc * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (legMs (q := q) sort pc *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1))) =
        listRight (shoreFamily M) sort (Pi.single p.1 1) * legCap Ks sort pc := by
      rw [← Matrix.one_mul (1 : Matrix Gh Gh ℂ), Matrix.mul_kronecker_mul, ← Matrix.mul_assoc,
        legCap_mul_one_legMs hP, legCap_right]
    have e2 : (legCap Ks sort pc * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (legMs (q := q) sort pc *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1)))) *ᵥ
          ((legCap Ks sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) = legSize M • Pi.single p.1 1 := by
      rw [e1, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (legCap Ks sort pc), hgram, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_smul]
      congr 1
      funext z
      simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
      exact listRight_rowSum sort _ z
    have hgen : ∀ (X : Matrix Gm Gm ℂ) (v : Gh × Gm → ℂ), ((legCap Ks sort pc * ((1 : Matrix Gh Gh ℂ) ⊗ₖ X)) *ᵥ v) g =
        ∑ h₁, ∑ m₂, legCap Ks sort pc g (h₁, m₂) * ∑ m', X m₂ m' * v (h₁, m') := by
      intro X v
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_mul, Finset.mul_sum]
      simp only [Fintype.sum_prod_type (α₁ := Gh) (α₂ := Gm), mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      conv_lhs => enter [2, h]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← hgen, e2]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp only [hm, hE]
  calc _ = ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
        Y.Λ.bim.l (Pi.single p.2 1) l₄ l₁ * (∑ h₁, ∑ m₂, legCap Ks sort pc g (h₁, m₂) *
          ∑ m', (legMs (q := q) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])
            (Pi.single p.1 1)) m₂ m' * ((legCap Ks sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (h₁, m')) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, h1, 2, m2]; rw [Finset.sum_comm]
        conv_lhs => enter [2, h1]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
        Y.Λ.bim.l (Pi.single p.2 1) l₄ l₁ * (legSize M * (if g = p.1 then 1 else 0)) := by simp only [hB]
    _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- The padding of a passage through a string, entrywise. -/
theorem liftStringPass_eq_rawPadG (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool) :
    liftStringPass cX T = rawPadG Y.Λ.ψ (Y.R T) Y.Λ.φ := by
  rw [liftStringPass_eq Y hP T, padA_eq_rawPadG]

/-- `c_{X,T⁺} (1 ⊗ C_T) = (C_T ⊗ 1) D_T`, `D_T` the passage read on `M ⊗ (𝒩 ⊗ T) ⊗ H`. -/
theorem pass_padConc (T : List Bool) :
    cX T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc Ks sort T) =
      (padConc Ks sort T ⊗ₖ (1 : Matrix Xo Xo ℂ)) * liftStringPass (M := M) (sort := sort) cX T := by
  unfold liftStringPass
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, padConc_coisometry, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]

/-- **The padding of the passage through a concatenation** (15.padproduct): for an object that passes the junction
`ev_{T,T'}`, `c_{X,(T T')⁺} (1 ⊗ C_{T T'} (1 ⊗ ε ⊗ 1))` is the padding of `ε (1 ⊗ R_{X,T'})(R_{X,T} ⊗ 1)`. -/
theorem pass_concat_padding (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (T T' : List Bool) (h₁ : (true :: T) ++ (T' ++ [false]) = padded (T ++ T'))
    (h₂ : padded T ++ padded T' = (true :: T) ++ (false :: true :: (T' ++ [false])))
    (hJ : PassesHostMap (cX T) (cX T') (cX (T ++ T'))
      (returning Ks sort pc (padded (T ++ T')) * capJunction M sort (true :: T) (T' ++ [false]) (padded (T ++ T')) h₁ *
        strConcatTo Ks sort (padded T) (padded T') ((true :: T) ++ (false :: true :: (T' ++ [false]))) h₂ *
        (returning Ks sort pc (padded T) ⊗ₖ returning Ks sort pc (padded T')))) :
    cX (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (padConc Ks sort (T ++ T') *
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ strConcat Ks sort T T') ⊗ₖ (1 : Matrix Gh Gh ℂ)))) =
      (padConc Ks sort (T ++ T') ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        rawPadG Y.Λ.ψ (concatPass (strConcat Ks sort T T') (Y.R T) (Y.R T')) Y.Λ.φ := by
  obtain ⟨hP, hQ, -, -, hgram⟩ := isPlace_legs hpc
  obtain ⟨hφP, -, hPψ, hψQ⟩ := lift_legs Y.Λ hP hQ
  have hφP' := (lift_legs Y.Λ hP hQ).2.1
  set lam := legSize M with hlam
  set Ω := (legCap Ks sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort with hΩ
  set S := strConcat Ks sort T T' with hS
  set J := returning Ks sort pc (padded (T ++ T')) * capJunction M sort (true :: T) (T' ++ [false]) (padded (T ++ T')) h₁ *
    strConcatTo Ks sort (padded T) (padded T') ((true :: T) ++ (false :: true :: (T' ++ [false]))) h₂ *
    (returning Ks sort pc (padded T) ⊗ₖ returning Ks sort pc (padded T')) with hJdef
  set C := padConc Ks sort (T ++ T') with hC
  set PQ := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q (T ++ T')) (G × strType q (T ++ T')) ℂ)) ⊗ₖ
    legHs Ks sort pc with hPQ
  set adj : G → Matrix (G × strType q T') (G × strType q T') ℂ :=
    fun g => adjLeft (Y := strType q T') (shoreFamily M) sort (Pi.single g 1) with hadj
  set Km := capMid (Mt := Gm) (Ht := Gh) S (legCap Ks sort pc) adj with hKm
  set Ins := insertMid (Mt := Gm) (Ht := Gh) (Ut := G × strType q T) (Vt := G × strType q T') Ω with hIns
  set Sx := ((1 : Matrix Gm Gm ℂ) ⊗ₖ S) ⊗ₖ (1 : Matrix Gh Gh ℂ) with hSx
  have hJm : J * (padConc Ks sort T ⊗ₖ padConc Ks sort T') = C * (PQ * Km) := by
    rw [junction_padConc M sort pc hP hQ T T' h₁ h₂, junctionKev_eq]
  have hcap : Km * Ins = lam • Sx := capMid_insertMid_shore lam hgram T T'
  have hsucc := (passesHostMap_iff_succPass (cX T) (cX T') (cX (T ++ T')) J).1 hJ
  have hconj := succPass_conj (cX T) (cX T') (padConc Ks sort T) (padConc Ks sort T')
    (liftStringPass (M := M) (sort := sort) cX T) (liftStringPass (M := M) (sort := sort) cX T')
    (pass_padConc T) (pass_padConc T')
  rw [liftStringPass_eq_rawPadG hP Y T, liftStringPass_eq_rawPadG hP Y T'] at hconj
  have hmid := capMid_succPass_insertMid Y.Λ.φ Y.Λ.ψ (Y.R T) (Y.R T') S (legCap Ks sort pc) adj Ω lam
    (fun y => Y.Λ.bim.l (Pi.single y 1)) (fun p => coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p)
    (fun g l₄ l₁ => lift_middle hpc Y g l₄ l₁) (fun y => (Y.isPass T').2.2.1 (Pi.single y 1))
    (coUnit_leftAction_sum sort _ (isLeftActionOf_adjLeft (Y := strType q T') (F := shoreFamily M) (sort := sort)))
  rw [← hKm, ← hIns] at hmid
  -- the two ways of computing `c (1 ⊗ C PQ Km Ins)`
  have hA : cX (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (C * (PQ * (Km * Ins)))) =
      lam • ((padConc Ks sort (T ++ T') ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        rawPadG Y.Λ.ψ (concatPass S (Y.R T) (Y.R T')) Y.Λ.φ) := by
    calc _ = cX (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (J * (padConc Ks sort T ⊗ₖ padConc Ks sort T') * Ins)) := by
          rw [hJm]; simp only [Matrix.mul_assoc]
      _ = cX (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ J) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ
            (padConc Ks sort T ⊗ₖ padConc Ks sort T')) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Ins) := by
          rw [← oneKron_mul_oneKron_pad, ← oneKron_mul_oneKron_pad]; simp only [Matrix.mul_assoc]
      _ = (J ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (((padConc Ks sort T ⊗ₖ padConc Ks sort T') ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
            succPass (rawPadG Y.Λ.ψ (Y.R T) Y.Λ.φ) (rawPadG Y.Λ.ψ (Y.R T') Y.Λ.φ)) *
            ((1 : Matrix Xo Xo ℂ) ⊗ₖ Ins) := by
          rw [hsucc, Matrix.mul_assoc (J ⊗ₖ (1 : Matrix Xo Xo ℂ)), hconj]
      _ = ((C ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (PQ ⊗ₖ (1 : Matrix Xo Xo ℂ))) * ((Km ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
            succPass (rawPadG Y.Λ.ψ (Y.R T) Y.Λ.φ) (rawPadG Y.Λ.ψ (Y.R T') Y.Λ.φ) *
            ((1 : Matrix Xo Xo ℂ) ⊗ₖ Ins)) := by
          rw [← Matrix.mul_assoc (J ⊗ₖ (1 : Matrix Xo Xo ℂ)), ← kron_one_of_mul, hJm, kron_one_of_mul,
            kron_one_of_mul]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hmid, Matrix.mul_smul, Matrix.mul_assoc, legs_mul_rawPadG, hPψ, hφP]
  have hB : cX (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (C * (PQ * (Km * Ins)))) =
      lam • (cX (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (C * Sx))) := by
    have hR : padGen C Y.Λ.ψ Y.Λ.φ (Y.R (T ++ T')) = cX (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ C) :=
      (Y.isPass (T ++ T')).2.2.2.2
    have hsrc := padGen_src_legs C Y.Λ.ψ Y.Λ.φ (Y.R (T ++ T')) (legMs (q := q) sort pc) (legHs Ks sort pc) hφP' hψQ
    rw [hcap, Matrix.mul_smul, Matrix.mul_smul, Matrix.kronecker_smul, Matrix.mul_smul]
    refine congrArg (fun A => lam • A) ?_
    rw [← oneKron_mul_oneKron_pad, ← oneKron_mul_oneKron_pad, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hR, hsrc,
      hR, Matrix.mul_assoc, oneKron_mul_oneKron_pad]
  rw [hA] at hB
  exact (smul_right_injective _ (shore_size_ne_zero M) hB).symm

/-- **The passage of the lift through a concatenation, letter by letter**: for an object that passes the junction
`ev_{T,T'}`, `R_{X,T T'} = ε (1 ⊗ R_{X,T'})(R_{X,T} ⊗ 1)(1 ⊗ ε^*)`. -/
theorem liftR_append_of_junction (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (T T' : List Bool) (h₁ : (true :: T) ++ (T' ++ [false]) = padded (T ++ T'))
    (h₂ : padded T ++ padded T' = (true :: T) ++ (false :: true :: (T' ++ [false])))
    (hJ : PassesHostMap (cX T) (cX T') (cX (T ++ T'))
      (returning Ks sort pc (padded (T ++ T')) * capJunction M sort (true :: T) (T' ++ [false]) (padded (T ++ T')) h₁ *
        strConcatTo Ks sort (padded T) (padded T') ((true :: T) ++ (false :: true :: (T' ++ [false]))) h₂ *
        (returning Ks sort pc (padded T) ⊗ₖ returning Ks sort pc (padded T')))) :
    Y.R (T ++ T') = concatPass (strConcat Ks sort T T') (Y.R T) (Y.R T') *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (strConcat Ks sort T T')ᴴ) := by
  obtain ⟨hP, hQ, hM, hH, hgram⟩ := isPlace_legs hpc
  obtain ⟨-, hφP', -, hψQ⟩ := lift_legs Y.Λ hP hQ
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  set S := strConcat Ks sort T T' with hS
  set Z := concatPass S (Y.R T) (Y.R T') with hZ
  set C := padConc Ks sort (T ++ T') with hC
  set Sx := ((1 : Matrix Gm Gm ℂ) ⊗ₖ S) ⊗ₖ (1 : Matrix Gh Gh ℂ) with hSx
  set Sx' := ((1 : Matrix Gm Gm ℂ) ⊗ₖ Sᴴ) ⊗ₖ (1 : Matrix Gh Gh ℂ) with hSx'
  have hSS : S * Sᴴ = 1 := strConcatTo_coisometry Ks sort T T' (T ++ T') rfl
  have hSxx : Sx * Sx' = 1 := by
    rw [hSx, hSx', ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hSS, Matrix.one_mul, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hcore := pass_concat_padding hpc Y T T' h₁ h₂ hJ
  have hR : padGen C Y.Λ.ψ Y.Λ.φ (Y.R (T ++ T')) = cX (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ C) :=
    (Y.isPass (T ++ T')).2.2.2.2
  have hraw : ∀ W : Matrix ((G × strType q (T ++ T')) × Y.Λ.L) (Y.Λ.L × (G × strType q (T ++ T'))) ℂ,
      padGen C Y.Λ.ψ Y.Λ.φ W = (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) * rawPadG Y.Λ.ψ W Y.Λ.φ := by
    intro W
    rw [padGen, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (padA2 _), padA_eq_rawPadG]
  have hkey : padGen C Y.Λ.ψ Y.Λ.φ (Z * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Sᴴ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Sx) =
      padGen C Y.Λ.ψ Y.Λ.φ (Y.R (T ++ T')) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Sx) := by
    have e1 : Z * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Sᴴ) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ S) =
        Z * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Sᴴ * S)) := by
      rw [Matrix.mul_assoc, oneKron_mul_oneKron_pad]
    have e2 : Sx * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (Sᴴ * S)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) = Sx := by
      rw [hSx, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
        ← Matrix.mul_assoc, hSS, Matrix.one_mul]
    rw [hraw, Matrix.mul_assoc, rawPadG_mul_src, e1, ← rawPadG_mul_src, ← Matrix.mul_assoc, ← hcore, Matrix.mul_assoc,
      oneKron_mul_oneKron_pad, Matrix.mul_assoc, e2, hR, Matrix.mul_assoc, oneKron_mul_oneKron_pad]
  have hpad : padGen C Y.Λ.ψ Y.Λ.φ (Z * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Sᴴ)) =
      padGen C Y.Λ.ψ Y.Λ.φ (Y.R (T ++ T')) := by
    have k := congrArg (fun A => A * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Sx')) hkey
    simp only [Matrix.mul_assoc, oneKron_mul_oneKron_pad, hSxx, mul_one_kron_one] at k
    exact k
  -- the two conditions of uniqueness
  have hl : ∀ η, Z * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Sᴴ) * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q (T ++ T')) _ ℂ)) =
      (adjLeft (Y := strType q (T ++ T')) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        (Z * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Sᴴ)) := by
    intro η
    have e : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Sᴴ) * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q (T ++ T')) _ ℂ)) =
        (Y.Λ.bim.l η ⊗ₖ (1 : Matrix ((G × strType q T) × (G × strType q T')) _ ℂ)) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Sᴴ) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
        Matrix.one_mul]
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc,
      concatPass_left S (Y.R T) (Y.R T') (Y.Λ.bim.l η) (adjLeft (Y := strType q T) (shoreFamily M) sort η)
        (adjLeft (Y := strType q (T ++ T')) (shoreFamily M) sort η) ((Y.isPass T).2.2.1 η)
        (strConcat_adjLeft (K := Ks) (sort := sort) T T' η), Matrix.mul_assoc]
  have ht : balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (T ++ T'))) Y.Λ.bim.l *
      (Z * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Sᴴ)) = Z * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Sᴴ) := by
    rw [← Matrix.mul_assoc]
    congr 1
    exact concatPass_target S (Y.R T) (Y.R T')
      (fun p : G × G => coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p)
      (fun p => adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (T ++ T')) (Pi.single p.1 1))
      (fun p => adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') (Pi.single p.1 1))
      (fun p => Y.Λ.bim.l (Pi.single p.2 1))
      (fun p => strConcat_adjRight Ks sort T T' (Pi.single p.1 1))
      (isLiftPassage_target_succ Y.Λ (Y.isPass T'))
  exact liftMap_eq_of_padGen Y.Λ (legSize M) (legSize M) (mul_ne_zero hm hm) hM hH (T ++ T') hl
    (Y.isPass (T ++ T')).2.2.1 ht (isLiftPassage_target_succ Y.Λ (Y.isPass (T ++ T'))) hpad |>.symm

/-- The composite of the passages letter by letter, read entrywise. -/
theorem rule_L1_lhs_eq (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T T' : List Bool) :
    (strConcat Ks sort T T' ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id
        (Equiv.prodAssoc (G × strType q T) (G × strType q T') Y.Λ.L).symm *
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.R T').submatrix id
        (Equiv.prodAssoc (G × strType q T) Y.Λ.L (G × strType q T')) *
      (Y.R T ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix id
        (Equiv.prodAssoc Y.Λ.L (G × strType q T) (G × strType q T')).symm =
    concatPass (strConcat Ks sort T T') (Y.R T) (Y.R T') := by
  ext ⟨w, l₃⟩ ⟨l₂, ⟨u, u'⟩⟩
  simp only [concatPass, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, mul_ite, ite_mul,
    mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, b, 2, c]; rw [Finset.sum_comm]

/-- **(L1), letter by letter** (Lemma 15.43): at a place of the distinguished classes, for an object whose passages
through the padded strings pass the junctions `ev_{T,T'}` (15.padproduct), the passage of the lift through a
concatenation is made letter by letter. -/
theorem rule_L1_of_junction (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (h₁ : ∀ T T' : List Bool, (true :: T) ++ (T' ++ [false]) = padded (T ++ T'))
    (h₂ : ∀ T T' : List Bool, padded T ++ padded T' = (true :: T) ++ (false :: true :: (T' ++ [false])))
    (hJ : ∀ T T' : List Bool, PassesHostMap (cX T) (cX T') (cX (T ++ T'))
      (returning Ks sort pc (padded (T ++ T')) *
        capJunction M sort (true :: T) (T' ++ [false]) (padded (T ++ T')) (h₁ T T') *
        strConcatTo Ks sort (padded T) (padded T') ((true :: T) ++ (false :: true :: (T' ++ [false]))) (h₂ T T') *
        (returning Ks sort pc (padded T) ⊗ₖ returning Ks sort pc (padded T')))) :
    rule_L1 Y := by
  intro T T'
  have hsrc : concatPass (strConcat Ks sort T T') (Y.R T) (Y.R T') * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
        (adjLeft (Y := strType q T') (shoreFamily M) sort)) =
      concatPass (strConcat Ks sort T T') (Y.R T) (Y.R T') :=
    concatPass_src (strConcat Ks sort T T') (Y.R T) (Y.R T')
      (fun p : G × G => coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p)
      (fun p => adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (Pi.single p.1 1))
      (fun p => Y.Λ.bim.r (Pi.single p.1 1))
      (fun p => adjLeft (Y := strType q T') (shoreFamily M) sort (Pi.single p.2 1))
      (fun p => ((Y.isPass T).2.2.2.1 (Pi.single p.1 1)))
      (liftR_mul_balance Y T')
  rw [rule_L1_lhs_eq, liftR_append_of_junction hpc Y T T' (h₁ T T') (h₂ T T') (hJ T T'),
    Matrix.mul_assoc (concatPass _ _ _), oneKron_mul_oneKron_pad, strConcat_adjoint_mul_succ, hsrc]

end Lift

end SymPlGH.Paper.Section15Steps
