module

public import SymPlGH.Paper.Section15StepsLiftsStringReadout
public import SymPlGH.Paper.Section15StepsLiftsRealisationJuxt
public import SymPlGH.Paper.Section15StepsStringsMaps

/-!
# Section 15.11, Lemma 15.46: the readouts of juxtapositions on the encodings of the lifts

For lifts `Y₁`, `Y₂`, `Y₁₂` of strings `W₁`, `W₂`, `W₁ W₂` at the place, and the identification `U` of the lift of
the juxtaposition with the product of the lifts, the product of two readouts after the splitter, applied to the
encoding of `Y₁₂`, is the product of the two readouts applied to the encodings: `ε (J₁ ⊗ J₂)(1 ⊗ F_{W₂}) A_{W₁ W₂} =
ε (J₁ A_{W₁} ⊗ J₂ A_{W₂}) U`.

* `juxtMat_encoding`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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

/-- **The product of two readouts after the splitter, on the encoding of a product lift**:
`ε (J₁ ⊗ J₂)(1 ⊗ F_{W₂}) A_{W₁ W₂} = ε (J₁ A_{W₁} ⊗ J₂ A_{W₂}) U`. -/
theorem juxtMat_encoding (hpc : IsPlace M sort pc) {L₁ L₂ : List FineLetter}
    (J₁ : Matrix (G × strType q (realPow (wordLen L₁))) (Gh × (stringWire d L₁ × Gm)) ℂ)
    (J₂ : Matrix (G × strType q (realPow (wordLen L₂))) (Gh × (stringWire d L₂ × Gm)) ℂ)
    (Y₁ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L₁)
    (Y₂ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L₂)
    (Y₁₂ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) (L₁ ++ L₂))
    (U : Matrix (Y₁.Λ.L × Y₂.Λ.L) Y₁₂.Λ.L ℂ) (hU : IsProductLift Y₁ Y₂ Y₁₂ (stringJuxt d L₁ L₂) U) :
    juxtMat M d sort pc FP L₁ L₂ J₁ J₂ * liftEncoding Y₁₂ =
      strConcatTo (shoreKindCharts M) sort (realPow (wordLen L₁)) (realPow (wordLen L₂)) (realPow (wordLen (L₁ ++ L₂)))
          (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]) *
        (((J₁ * liftEncoding Y₁) ⊗ₖ (J₂ * liftEncoding Y₂)) * U) := by
  obtain ⟨hUU, hUb, -, -, -, hφ, -⟩ := hU
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hP := (hl (strType q [true])).1
  set e := stringAppendEquiv d L₁ L₂ with he
  have hJe := readout_juxt_eq (juxtMat M d sort pc FP L₁ L₂ J₁ J₂)
    (strConcatTo (shoreKindCharts M) sort (realPow (wordLen L₁)) (realPow (wordLen L₂)) (realPow (wordLen (L₁ ++ L₂)))
      (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]))
    J₁ J₂ (hostSplitter FP L₂) e (fun z h w m => rfl)
  have hφe : ∀ (m₁ : Gm) (p : Y₁.Λ.L × Y₂.Λ.L) (w : stringWire d (L₁ ++ L₂)) (m : Gm),
      ∑ l, U p l * Y₁₂.Λ.φ (m₁, l) (w, m) =
        ∑ m₂, Y₁.Λ.φ (m₁, p.1) ((e w).1, m₂) * Y₂.Λ.φ (m₂, p.2) ((e w).2, m) := by
    intro m₁ p w m
    have k := congrFun (congrFun hφ (m₁, p)) (e w, m)
    rw [prodPad_entry e (stringJuxt d L₁ L₂) (fun r x => rfl) U Y₁₂.Λ.φ m₁ p w m, prodPad_rhs_entry] at k
    exact k
  have hA : ∀ h w m x, liftEncoding Y₁₂ (h, (w, m)) x =
      ∑ p : Y₁.Λ.L × Y₂.Λ.L, U p x * ∑ m₂, liftEncoding Y₁ (h, ((e w).1, m₂)) p.1 *
        star (Y₂.Λ.φ (m₂, p.2) ((e w).2, m)) := by
    intro h w m x
    simp only [liftEncoding, Matrix.of_apply, Matrix.conjTranspose_apply]
    exact encoding_product_apply (capVec M sort pc) Y₁₂.Λ.φ Y₁.Λ.φ Y₂.Λ.φ U e hUU hφe h w m x
  have habs : ∀ h w₁ m₀ p₃ x, ∑ m₂, ∑ p₂, (Y₂.Λ.φ * (Y₂.Λ.φ)ᴴ) (m₀, p₃) (m₂, p₂) *
      ∑ p₁, liftEncoding Y₁ (h, (w₁, m₂)) p₁ * U (p₁, p₂) x = ∑ p₁, liftEncoding Y₁ (h, (w₁, m₀)) p₁ * U (p₁, p₃) x := by
    intro h w₁ m₀ p₃ x
    obtain ⟨hr, hc⟩ := liftEncoding_row Y₁ hP h w₁
    exact absorb_entry _ (Matrix.of fun m p => liftEncoding Y₁ (h, (w₁, m)) p) U
      (phi_range_absorb Y₁ Y₂ U hUU hUb _ hr hc) m₀ p₃ x
  have hK := juxtSplit_encoding (hostSplitter FP L₂) e (liftEncoding Y₁₂) (liftEncoding Y₁) (liftEncoding Y₂) U
    Y₂.Λ.φ hA (hostSplitter_phi_adjoint hpc Y₂) habs
  rw [hJe, Matrix.mul_assoc, Matrix.mul_assoc, hK, ← Matrix.mul_assoc (J₁ ⊗ₖ J₂), ← Matrix.mul_kronecker_mul]

/-- `(E (1 ⊗ R)) v`, entry by entry. -/
theorem kron_one_mulVec_sum {Hh Mm Z : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] (E : Matrix Z (Hh × Mm) ℂ)
    (R : Matrix Mm Mm ℂ) (v : Hh × Mm → ℂ) (g : Z) :
    ((E * ((1 : Matrix Hh Hh ℂ) ⊗ₖ R)) *ᵥ v) g = ∑ h, ∑ m₀, E g (h, m₀) * ∑ m'', v (h, m'') * R m₀ m'' := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m₀ _ => Finset.sum_congr rfl fun m'' _ => by ring

/-- **The product over `𝒩` closes on a left action**: `∑_p t_p l(e_{p₁}) l(e_{p₂}) = 1`, `t = m^*(1)`. -/
theorem coUnit_left_sum {X : Type} [Fintype X] [DecidableEq X] (lX : (G → ℂ) → Matrix X X ℂ)
    (hl : IsLeftActionOf sort lX) :
    ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      (lX (Pi.single p.1 1) * lX (Pi.single p.2 1)) = 1 := by
  have e : ∀ p : G × G, lX (Pi.single p.1 1) * lX (Pi.single p.2 1) =
      ∑ z, (shoreFamily M).frameMul sort z p • lX (Pi.single z 1) := by
    intro p
    rw [← hl.mul, frameProd_single, hl.expand]
  simp only [e, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, coUnit_prod, one_smul]
  rw [← hl.unit, hl.expand ((shoreFamily M).frameUnit sort)]
  simp [CodeFamily.frameUnit]

/-- **The splitter on the encoding**, entry by entry: from `F φ^* = (1 ⊗ A) φ φ^*`,
`∑_{w,m} F(o; w, m) A(h, w, m; x) = ∑_{x'} A(o₂; x') ∑_{m''} Ω(h, m'') (φ φ^*)((o₁, x'), (m'', x))`. -/
theorem splitter_encoding_apply {Hh Mm W L : Type} [Fintype Hh] [Fintype Mm] [DecidableEq Mm] [Fintype W]
    [Fintype L] [DecidableEq L]
    (F : Matrix (Mm × (Hh × (W × Mm))) (W × Mm) ℂ) (Ω : Hh × Mm → ℂ) (φ : Matrix (Mm × L) (W × Mm) ℂ)
    (A : Matrix (Hh × (W × Mm)) L ℂ)
    (hAd : ∀ h w m x, A (h, (w, m)) x = ∑ m'', Ω (h, m'') * star (φ (m'', x) (w, m)))
    (hF : F * φᴴ = ((1 : Matrix Mm Mm ℂ) ⊗ₖ A) * (φ * φᴴ)) (o : Mm × (Hh × (W × Mm))) (h : Hh) (x : L) :
    ∑ w, ∑ m, F o (w, m) * A (h, (w, m)) x =
      ∑ x', A o.2 x' * ∑ m'', Ω (h, m'') * (φ * φᴴ) (o.1, x') (m'', x) := by
  have k : ∀ m'', (F * φᴴ) o (m'', x) = ∑ x', A o.2 x' * (φ * φᴴ) (o.1, x') (m'', x) := by
    intro m''
    rw [hF, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have k2 : ∀ m'', (F * φᴴ) o (m'', x) = ∑ w, ∑ m, F o (w, m) * star (φ (m'', x) (w, m)) := by
    intro m''
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  calc ∑ w, ∑ m, F o (w, m) * A (h, (w, m)) x
      = ∑ m'', Ω (h, m'') * ∑ w, ∑ m, F o (w, m) * star (φ (m'', x) (w, m)) := by
        simp only [hAd, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m'' _ => by ring
    _ = ∑ m'', Ω (h, m'') * ∑ x', A o.2 x' * (φ * φᴴ) (o.1, x') (m'', x) := by
        simp only [← k2, k]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun m'' _ => by ring

/-- **The cap after `Ω` and the range of `φ`**: `∑_{h,m₀,m''} ev_g(h, m₀) Ω(h, m'') (φ φ^*)((m₀, x'), (m'', x)) =
λ ∑_p t_p [g = p₁] l(e_{p₂})(x', x)`. -/
theorem cap_phiRange_apply (hpc : IsPlace M sort pc) {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1)
    {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (g : G) (x' x : Y.Λ.L) :
    ∑ h : Gh, ∑ m₀ : Gm, legCap (shoreKindCharts M) sort pc g (h, m₀) *
        ∑ m'' : Gm, capVec M sort pc (h, m'') * (Y.Λ.φ * Y.Λ.φᴴ) (m₀, x') (m'', x) =
      lam * ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
        (if g = p.1 then 1 else 0) * Y.Λ.bim.l (Pi.single p.2 1) x' x := by
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hP := (hl (strType q [true])).1
  set c := coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) with hc
  have hrange : Y.Λ.φ * Y.Λ.φᴴ = ∑ p : G × G, c p •
      ((legMs (q := q) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1)) ⊗ₖ
        Y.Λ.bim.l (Pi.single p.2 1)) := by
    rw [Y.Λ.φ_range, balanceWith, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  -- the cap of `r(e_a) Ω` is `λ e_a`
  have hcap : ∀ a : G, ∑ h : Gh, ∑ m₀ : Gm, legCap (shoreKindCharts M) sort pc g (h, m₀) *
      ∑ m'' : Gm, capVec M sort pc (h, m'') *
        (legMs (q := q) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single a 1)) m₀ m'' =
      lam * (if g = a then 1 else 0) := by
    intro a
    set R := legMs (q := q) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single a 1)
    have hm : legCap (shoreKindCharts M) sort pc * ((1 : Matrix Gh Gh ℂ) ⊗ₖ R) =
        listRight (shoreFamily M) sort (Pi.single a 1) * legCap (shoreKindCharts M) sort pc := by
      rw [show ((1 : Matrix Gh Gh ℂ) ⊗ₖ R) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ legMs (q := q) sort pc) *
          ((1 : Matrix Gh Gh ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single a 1)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], ← Matrix.mul_assoc, legCap_mul_one_legMs hP, legCap_right]
    have e1 : (listRight (shoreFamily M) sort (Pi.single a 1) *ᵥ (shoreFamily M).frameUnit sort) g =
        if g = a then 1 else 0 := by
      simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
      rw [listRight_rowSum]
      simp [Pi.single_apply]
    have hshape : ∑ h : Gh, ∑ m₀ : Gm, legCap (shoreKindCharts M) sort pc g (h, m₀) *
        ∑ m'' : Gm, capVec M sort pc (h, m'') * R m₀ m'' =
        ((legCap (shoreKindCharts M) sort pc * ((1 : Matrix Gh Gh ℂ) ⊗ₖ R)) *ᵥ capVec M sort pc) g := by
      exact (kron_one_mulVec_sum _ R _ g).symm
    rw [hshape, hm, ← Matrix.mulVec_mulVec, capVec, Matrix.mulVec_mulVec ((shoreFamily M).frameUnit sort), hgram,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, Pi.smul_apply, e1, smul_eq_mul]
  have hent : ∀ m₀ m'', (Y.Λ.φ * Y.Λ.φᴴ) (m₀, x') (m'', x) = ∑ p : G × G, c p *
      ((legMs (q := q) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1))
        m₀ m'' * Y.Λ.bim.l (Pi.single p.2 1) x' x) := by
    intro m₀ m''
    rw [hrange]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  calc _ = ∑ p : G × G, (c p * Y.Λ.bim.l (Pi.single p.2 1) x' x) *
        ∑ h : Gh, ∑ m₀ : Gm, legCap (shoreKindCharts M) sort pc g (h, m₀) *
          ∑ m'' : Gm, capVec M sort pc (h, m'') *
            (legMs (q := q) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])
              (Pi.single p.1 1)) m₀ m'' := by
        simp only [hent, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₀ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m'' _ => Finset.sum_congr rfl fun p _ => by ring
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [hcap p.1]; ring

/-- **The splitting of a juxtaposition with an empty first string**, on an encoding: if the splitter on `A` is
`∑_{x'} A(o₂; x') T((h, u, o₁), x')`, then `juxtSplit F e A = (1 ⊗ A) T`. -/
theorem juxtSplit_unit_mul {Hh Mm W₁ W₂ L : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂] [Fintype L] [DecidableEq L]
    (F₂ : Matrix (Mm × (Hh × (W₂ × Mm))) (W₂ × Mm) ℂ) (e : W₂ ≃ W₁ × W₂) (he : ∀ w, (e w).2 = w)
    (hu : ∀ u w, (e w).1 = u) (A : Matrix (Hh × (W₂ × Mm)) L ℂ) (T : Matrix ((Hh × (W₁ × Mm)) × L) L ℂ)
    (h : ∀ (o : Mm × (Hh × (W₂ × Mm))) (h : Hh) (u : W₁) (x : L),
      ∑ w₂, ∑ m, F₂ o (w₂, m) * A (h, (w₂, m)) x = ∑ x', A o.2 x' * T ((h, (u, o.1)), x') x) :
    juxtSplit F₂ e * A = ((1 : Matrix (Hh × (W₁ × Mm)) (Hh × (W₁ × Mm)) ℂ) ⊗ₖ A) * T := by
  ext ⟨⟨h₁, u, m₀⟩, ⟨h₀, w₂, m'⟩⟩ x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [juxtSplit, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, he, hu, if_true]
  have hu' : ∀ w, (u = (e w).1) = True := fun w => by rw [hu u w]; simp
  simp only [hu', if_true]
  exact h (m₀, (h₀, (w₂, m'))) h₁ u x

/-- `((C ⊗ Z) T)(r, x) = ∑_{x'} Z(r₂, x') ∑_{h, u, m₀} C(r₁; h, u, m₀) T((h, u, m₀), x'; x)`. -/
theorem kron_mul_unit_apply {Hh Mm W₁ R₁ R₂ L : Type} [Fintype Hh] [Fintype Mm] [Fintype W₁] [Fintype L]
    [DecidableEq L] (Cr : Matrix R₁ (Hh × (W₁ × Mm)) ℂ) (Z : Matrix R₂ L ℂ) (T : Matrix ((Hh × (W₁ × Mm)) × L) L ℂ)
    (r : R₁ × R₂) (x : L) :
    ((Cr ⊗ₖ Z) * T) r x = ∑ x', Z r.2 x' * ∑ h, ∑ u, ∑ m₀, Cr r.1 (h, (u, m₀)) * T ((h, (u, m₀)), x') x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp only [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun m₀ _ => by ring

/-- **The readout of a juxtaposition with the empty string in front**, on the encoding of a lift:
`ε (λ⁻¹ ev ⊗ X)(1 ⊗ F_W) A_W = X A_W` for a readout `X` that carries the left action. -/
theorem juxtMat_capRow_left (hpc : IsPlace M sort pc) {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    {L₂ : List FineLetter} (X : Matrix (G × strType q (realPow (wordLen L₂))) (Gh × (stringWire d L₂ × Gm)) ℂ)
    (hX : ∀ η, X * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ
        (1 : Matrix (stringWire d L₂ × Gm) (stringWire d L₂ × Gm) ℂ)) =
      adjLeft (Y := strType q (realPow (wordLen L₂))) (shoreFamily M) sort η * X)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L₂) :
    let J0 : Matrix (G × strType q (realPow (wordLen L₂))) (Gh × (stringWire d L₂ × Gm)) ℂ :=
      juxtMat M d sort pc FP [] L₂ (capRow M d sort pc lam) X
    J0 * liftEncoding Y = X * liftEncoding Y := by
  intro J0
  obtain ⟨-, -, -, -, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  set A := liftEncoding Y with hAdef
  set c := coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) with hc
  have hAl : ∀ η, A * Y.Λ.bim.l η =
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ
        (1 : Matrix (stringWire d L₂ × Gm) (stringWire d L₂ × Gm) ℂ)) * A := by
    intro η
    rw [hAdef, ← liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita]
    exact liftEncodingR_adjLeft Y η
  have hXA : ∀ η, adjLeft (Y := strType q (realPow (wordLen L₂))) (shoreFamily M) sort η * (X * A) =
      X * A * Y.Λ.bim.l η := by
    intro η
    rw [Matrix.mul_assoc X A, hAl, ← Matrix.mul_assoc X, hX, Matrix.mul_assoc]
  let ε : Matrix (G × strType q (realPow (wordLen L₂)))
      ((G × strType q (realPow (wordLen ([] : List FineLetter)))) × (G × strType q (realPow (wordLen L₂)))) ℂ :=
    strConcat (shoreKindCharts M) sort [] (realPow (wordLen L₂))
  let e : stringWire d L₂ ≃ stringWire d [] × stringWire d L₂ := stringAppendEquiv d [] L₂
  have hJe : J0 = ε * ((capRow M d sort pc lam ⊗ₖ X) * juxtSplit (hostSplitter FP L₂) e) :=
    readout_juxt_eq J0 ε (capRow M d sort pc lam) X (hostSplitter FP L₂) e (fun z h w m => rfl)
  let T : Matrix ((Gh × (stringWire d [] × Gm)) × Y.Λ.L) Y.Λ.L ℂ :=
    Matrix.of fun a x => ∑ m'', capVec M sort pc (a.1.1, m'') * (Y.Λ.φ * Y.Λ.φᴴ) (a.1.2.2, a.2) (m'', x)
  have hJS : juxtSplit (hostSplitter FP L₂) e * A =
      ((1 : Matrix (Gh × (stringWire d [] × Gm)) (Gh × (stringWire d [] × Gm)) ℂ) ⊗ₖ A) * T :=
    juxtSplit_unit_mul _ e (fun w => rfl) (fun u w => Subsingleton.elim (α := Unit) _ _) A T fun o h u x =>
      splitter_encoding_apply (hostSplitter FP L₂) (capVec M sort pc) Y.Λ.φ A
        (fun h w m x => by simp only [hAdef, liftEncoding, Matrix.of_apply, Matrix.conjTranspose_apply])
        (hostSplitter_phi_adjoint hpc Y) o h x
  rw [hJe, Matrix.mul_assoc, Matrix.mul_assoc, hJS, ← Matrix.mul_assoc (capRow M d sort pc lam ⊗ₖ X),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  ext z x
  haveI : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  set N : G × G → Matrix (G × strType q (realPow (wordLen L₂))) Y.Λ.L ℂ :=
    fun p => X * A * Y.Λ.bim.l (Pi.single p.2 1) with hN
  have hS : ∀ r, ((capRow M d sort pc lam ⊗ₖ (X * A)) * T) r x =
      ∑ p : G × G, c p * ((Pi.single p.1 (1 : ℂ) : G → ℂ) r.1.1 * N p r.2 x) := by
    intro r
    have hin : ∀ x', ∑ h, ∑ u, ∑ m₀, capRow M d sort pc lam r.1 (h, (u, m₀)) * T ((h, (u, m₀)), x') x =
        ∑ p : G × G, c p * ((Pi.single p.1 (1 : ℂ) : G → ℂ) r.1.1 * Y.Λ.bim.l (Pi.single p.2 1) x' x) := by
      intro x'
      simp only [capRow, Matrix.of_apply, T, Fintype.sum_unique]
      have e1 : ∑ h : Gh, ∑ m₀ : Gm, lam⁻¹ * legCap (shoreKindCharts M) sort pc r.1.1 (h, m₀) *
          ∑ m'' : Gm, capVec M sort pc (h, m'') * (Y.Λ.φ * Y.Λ.φᴴ) (m₀, x') (m'', x) =
          lam⁻¹ * ∑ h : Gh, ∑ m₀ : Gm, legCap (shoreKindCharts M) sort pc r.1.1 (h, m₀) *
            ∑ m'' : Gm, capVec M sort pc (h, m'') * (Y.Λ.φ * Y.Λ.φᴴ) (m₀, x') (m'', x) := by
        simp only [Finset.mul_sum, mul_assoc]
      rw [e1, cap_phiRange_apply hpc hgram Y, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.single_apply, eq_comm (a := r.1.1)]
      ring
    rw [kron_mul_unit_apply]
    simp only [hin, hN, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_apply (M := X * A), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x' _ => by ring
  have hstep : (ε * ((capRow M d sort pc lam ⊗ₖ (X * A)) * T)) z x =
      ∑ p : G × G, c p * (adjLeft (Y := strType q (realPow (wordLen L₂))) (shoreFamily M) sort (Pi.single p.1 1) *
        N p) z x := by
    rw [Matrix.mul_apply]
    simp only [hS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have k := congrFun (strConcat_nil_mulVec (shoreKindCharts M) sort (realPow (wordLen L₂)) (Pi.single p.1 1)
      (fun r => N p r x)) z
    simp only [Matrix.mulVec, dotProduct] at k
    rw [Matrix.mul_apply, ← k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hsum := coUnit_left_sum (M := M) (sort := sort) Y.Λ.bim.l (BimoduleWire.isLeftActionOf Y.Λ.bim)
  rw [hstep]
  calc ∑ p : G × G, c p * (adjLeft (Y := strType q (realPow (wordLen L₂))) (shoreFamily M) sort (Pi.single p.1 1) *
        N p) z x
      = ∑ p : G × G, c p * (X * A * (Y.Λ.bim.l (Pi.single p.1 1) * Y.Λ.bim.l (Pi.single p.2 1))) z x := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hN, ← Matrix.mul_assoc, hXA, Matrix.mul_assoc]
    _ = (X * A * ∑ p : G × G, c p • (Y.Λ.bim.l (Pi.single p.1 1) * Y.Λ.bim.l (Pi.single p.2 1))) z x := by
        rw [Matrix.mul_sum, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    _ = (X * A) z x := by rw [hsum, Matrix.mul_one]

/-- `(E (R ⊗ 1)) v`, entry by entry. -/
theorem kron_mulVec_one_sum {Hh Mm Z : Type} [Fintype Hh] [Fintype Mm] [DecidableEq Mm] (E : Matrix Z (Hh × Mm) ℂ)
    (R : Matrix Hh Hh ℂ) (v : Hh × Mm → ℂ) (g : Z) :
    ((E * (R ⊗ₖ (1 : Matrix Mm Mm ℂ))) *ᵥ v) g = ∑ h₀, ∑ m', E g (h₀, m') * ∑ h, R h₀ h * v (h, m') := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h₀ _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [kron_one_mulVec_apply]
  rfl

/-- **The concatenation with the empty string on the right**, on a vector: `ε (v ⊗ e_{g₀}) = r(e_{g₀}) v`. -/
theorem strConcat_nilRight_single (S : List Bool) (v : G × strType q S → ℂ) (g₀ : G) (g : G)
    (t : strType q (S ++ [])) :
    (strConcat (shoreKindCharts M) sort S [] *ᵥ fun r => v r.1 * (Pi.single g₀ (1 : ℂ) : G → ℂ) r.2.1) (g, t) =
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S) (Pi.single g₀ 1) *ᵥ v)
        (g, (strAppendEquiv S [] t).1) := by
  rw [strConcat_mulVec_apply]
  dsimp only
  rw [Finset.sum_eq_single g₀ (fun b _ hb => by simp [hb, Matrix.mulVec, dotProduct])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- **The cap of the empty readout after the splitter of the empty string**:
`∑_{h₀, m'} λ⁻¹ ev_g(h₀, m') F_∅(m₀, h₀, (), m'; (), m) = ∑_p t_p r(e_{p₁})(m₀, m) [g = p₂]`. -/
theorem capRow_splitter_nil (hpc : IsPlace M sort pc) {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (r₂ : G × strType q (realPow (wordLen ([] : List FineLetter)))) (m₀ m : Gm) (u : stringWire d []) :
    ∑ h₀ : Gh, ∑ w₂ : stringWire d [], ∑ m' : Gm, capRow M d sort pc lam r₂ (h₀, (w₂, m')) *
        hostSplitter FP [] (m₀, (h₀, (w₂, m'))) (u, m) =
      ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) m₀ m *
          (Pi.single p.2 (1 : ℂ) : G → ℂ) r₂.1) := by
  letI : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  set c := coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) with hc
  have hF : ∀ h₀ w₂ m', hostSplitter FP [] (m₀, (h₀, (w₂, m'))) (u, m) = ∑ h : Gh, capVec M sort pc (h, m') *
      ∑ p : G × G, c p * (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) m₀ m *
        adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) h₀ h) := by
    intro h₀ w₂ m'
    simp only [hostSplitter, Matrix.of_apply, stringHostPass_nil_apply, balanceWith, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    rfl
  -- the cap of `l(e_b) Ω`
  have hcap : ∀ b : G, ∑ h₀ : Gh, ∑ m' : Gm, legCap (shoreKindCharts M) sort pc r₂.1 (h₀, m') *
      ∑ h : Gh, adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1) h₀ h * capVec M sort pc (h, m') =
      lam * (Pi.single b (1 : ℂ) : G → ℂ) r₂.1 := by
    intro b
    rw [← kron_mulVec_one_sum, legCap_left, capVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec ((shoreFamily M).frameUnit sort), hgram,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
    exact listLeft_rowSum sort _ _
  simp only [hF, capRow, Matrix.of_apply, Fintype.sum_unique]
  calc _ = ∑ p : G × G, (c p * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) m₀ m
        * lam⁻¹) * ∑ h₀ : Gh, ∑ m' : Gm, legCap (shoreKindCharts M) sort pc r₂.1 (h₀, m') *
          ∑ h : Gh, adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) h₀ h * capVec M sort pc (h, m') := by
        simp only [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₀ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m' _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun h _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hcap p.2]
        field_simp

/-- `(J (1 ⊗ (1 ⊗ R)))(r, (h, w, m)) = ∑_{m₀} J(r, (h, w, m₀)) R(m₀, m)`. -/
theorem mul_one_kron_one_apply {Hh W Mm Z : Type} [Fintype Hh] [DecidableEq Hh] [Fintype W] [DecidableEq W]
    [Fintype Mm] (J : Matrix Z (Hh × (W × Mm)) ℂ) (R : Matrix Mm Mm ℂ) (r : Z) (h : Hh) (w : W) (m : Mm) :
    (J * ((1 : Matrix Hh Hh ℂ) ⊗ₖ ((1 : Matrix W W ℂ) ⊗ₖ R))) r (h, (w, m)) = ∑ m₀, J r (h, (w, m₀)) * R m₀ m := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single h (fun b _ hb => by simp [hb]) (fun hh => absurd (Finset.mem_univ _) hh)]
  rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (fun hh => absurd (Finset.mem_univ _) hh)]
  simp

/-- **The readout of a letter beside the empty string**: `ε (J ⊗ λ⁻¹ ev)(1 ⊗ F_∅) = J` for a readout `J` of `[l]`
that carries the right action. -/
theorem juxtMat_capRow_right (hpc : IsPlace M sort pc) {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (l : FineLetter) (J₁ : Matrix (G × strType q (realPow (wordLen [l]))) (Gh × (stringWire d [l] × Gm)) ℂ)
    (hJ : ∀ η, J₁ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix (stringWire d [l]) (stringWire d [l]) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η)) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen [l]))) η * J₁) :
    juxtMat M d sort pc FP [l] [] J₁ (capRow M d sort pc lam) = J₁ := by
  have hsum := coUnit_right_sum sort
    (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen [l])))) (isRightActionOf_adjRight _)
  ext ⟨g, t⟩ ⟨h, w, m⟩
  have ht : (strAppendEquiv (realPow (wordLen [l])) [] t).1 = t := by
    obtain ⟨x₁, x₂, x₃, x₄, u⟩ := t
    rfl
  have hA : juxtMat M d sort pc FP [l] [] J₁ (capRow M d sort pc lam) (g, t) (h, (w, m)) =
      ∑ r : (G × strType q (realPow (wordLen [l]))) × (G × strType q (realPow (wordLen ([] : List FineLetter)))),
        strConcat (shoreKindCharts M) sort (realPow (wordLen [l])) [] (g, t) r *
          ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
            ((Pi.single p.2 (1 : ℂ) : G → ℂ) r.2.1 *
              (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen [l])))
                (Pi.single p.1 1) * J₁) r.1 (h, (w, m))) := by
    have hw : stringAppendEquiv d [l] [] w = (w, ()) := rfl
    simp only [juxtMat, Matrix.of_apply, hw]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    congr 1
    have e1 : ∀ m₀, ∑ h₀, ∑ w₂, ∑ m', J₁ r₁ (h, (w, m₀)) * capRow M d sort pc lam r₂ (h₀, (w₂, m')) *
        hostSplitter FP [] (m₀, (h₀, (w₂, m'))) ((), m) =
        J₁ r₁ (h, (w, m₀)) * ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
          (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) m₀ m *
            (Pi.single p.2 (1 : ℂ) : G → ℂ) r₂.1) := by
      intro m₀
      rw [← capRow_splitter_nil (d := d) (FP := FP) hpc hgram hlam r₂ m₀ m ()]
      simp only [Finset.mul_sum, mul_assoc]
    simp only [e1]
    have e2 : ∀ p : G × G, (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen [l])))
        (Pi.single p.1 1) * J₁) r₁ (h, (w, m)) = ∑ m₀, J₁ r₁ (h, (w, m₀)) *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) m₀ m := by
      intro p
      rw [← hJ, mul_one_kron_one_apply]
    simp only [e2, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m₀ _ => by ring
  have hB : ∀ p : G × G, ∑ r : (G × strType q (realPow (wordLen [l]))) ×
        (G × strType q (realPow (wordLen ([] : List FineLetter)))),
      strConcat (shoreKindCharts M) sort (realPow (wordLen [l])) [] (g, t) r *
        ((adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen [l])))
          (Pi.single p.1 1) * J₁) r.1 (h, (w, m)) * (Pi.single p.2 (1 : ℂ) : G → ℂ) r.2.1) =
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen [l]))) (Pi.single p.2 1) *
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen [l])))
          (Pi.single p.1 1) * J₁)) (g, t) (h, (w, m)) := by
    intro p
    have k := strConcat_nilRight_single (realPow (wordLen [l]))
      (fun r => (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen [l])))
          (Pi.single p.1 1) * J₁) r (h, (w, m))) p.2 g t
    rw [ht] at k
    simp only [Matrix.mulVec, dotProduct] at k
    rw [Matrix.mul_apply]
    exact k
  rw [hA]
  calc _ = ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen [l]))) (Pi.single p.2 1) *
          (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen [l])))
            (Pi.single p.1 1) * J₁)) (g, t) (h, (w, m)) := by
        simp only [← hB, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
    _ = ((∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen [l]))) (Pi.single p.2 1) *
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen [l]))) (Pi.single p.1 1))) *
          J₁) (g, t) (h, (w, m)) := by
        rw [Matrix.sum_mul, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
    _ = _ := by rw [hsum, Matrix.one_mul]

/-- **The splitting carries the left action of `H`**: `juxtSplit F e (L ⊗ 1) = ((L ⊗ 1) ⊗ 1) juxtSplit F e`. -/
theorem juxtSplit_left {Hh Mm W W₁ W₂ : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]
    [Fintype W] [DecidableEq W] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    (F₂ : Matrix (Mm × (Hh × (W₂ × Mm))) (W₂ × Mm) ℂ) (e : W ≃ W₁ × W₂) (Lh : Matrix Hh Hh ℂ) :
    juxtSplit F₂ e * (Lh ⊗ₖ (1 : Matrix (W × Mm) (W × Mm) ℂ)) =
      ((Lh ⊗ₖ (1 : Matrix (W₁ × Mm) (W₁ × Mm) ℂ)) ⊗ₖ (1 : Matrix (Hh × (W₂ × Mm)) (Hh × (W₂ × Mm)) ℂ)) *
        juxtSplit F₂ e := by
  ext ⟨⟨h₁, w₁, m₀⟩, b₂⟩ ⟨h, w, m⟩
  simp only [juxtSplit, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, ite_and]
  split_ifs <;> ring

/-- **The product of two readouts after the splitter carries the left action** when the first readout does. -/
theorem juxtMat_adjLeft {L₁ L₂ : List FineLetter}
    (J₁ : Matrix (G × strType q (realPow (wordLen L₁))) (Gh × (stringWire d L₁ × Gm)) ℂ)
    (J₂ : Matrix (G × strType q (realPow (wordLen L₂))) (Gh × (stringWire d L₂ × Gm)) ℂ) (η : G → ℂ)
    (h₁ : J₁ * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ
        (1 : Matrix (stringWire d L₁ × Gm) (stringWire d L₁ × Gm) ℂ)) =
      adjLeft (Y := strType q (realPow (wordLen L₁))) (shoreFamily M) sort η * J₁) :
    juxtMat M d sort pc FP L₁ L₂ J₁ J₂ * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ
        (1 : Matrix (stringWire d (L₁ ++ L₂) × Gm) (stringWire d (L₁ ++ L₂) × Gm) ℂ)) =
      adjLeft (Y := strType q (realPow (wordLen (L₁ ++ L₂)))) (shoreFamily M) sort η *
        juxtMat M d sort pc FP L₁ L₂ J₁ J₂ := by
  have hJe := readout_juxt_eq (juxtMat M d sort pc FP L₁ L₂ J₁ J₂)
    (strConcatTo (shoreKindCharts M) sort (realPow (wordLen L₁)) (realPow (wordLen L₂)) (realPow (wordLen (L₁ ++ L₂)))
      (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]))
    J₁ J₂ (hostSplitter FP L₂) (stringAppendEquiv d L₁ L₂) (fun z h w m => rfl)
  rw [hJe, Matrix.mul_assoc, Matrix.mul_assoc, juxtSplit_left, ← Matrix.mul_assoc (J₁ ⊗ₖ J₂),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, h₁,
    show (adjLeft (Y := strType q (realPow (wordLen L₁))) (shoreFamily M) sort η * J₁) ⊗ₖ J₂ =
      (adjLeft (Y := strType q (realPow (wordLen L₁))) (shoreFamily M) sort η ⊗ₖ
        (1 : Matrix (G × strType q (realPow (wordLen L₂))) (G × strType q (realPow (wordLen L₂))) ℂ)) * (J₁ ⊗ₖ J₂) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    Matrix.mul_assoc (adjLeft _ _ _ ⊗ₖ _), ← Matrix.mul_assoc (strConcatTo _ _ _ _ _ _), strConcatTo_adjLeft,
    Matrix.mul_assoc]

/-- A matrix on `H ⊗ M` read on `H ⊗ (U ⊗ M)`, `U` a point, carries the actions on `H` and on the rows as before. -/
theorem unitSlot_left {Hh Mm Z U : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm] [Fintype Z]
    [Unique U] [Fintype U] [DecidableEq U] (E : Matrix Z (Hh × Mm) ℂ) (Lh : Matrix Hh Hh ℂ) (Lz : Matrix Z Z ℂ)
    (hE : E * (Lh ⊗ₖ (1 : Matrix Mm Mm ℂ)) = Lz * E) :
    (Matrix.of fun (z : Z × U) (p : Hh × (U × Mm)) => E z.1 (p.1, p.2.2)) * (Lh ⊗ₖ (1 : Matrix (U × Mm) (U × Mm) ℂ)) =
      (Lz ⊗ₖ (1 : Matrix U U ℂ)) * Matrix.of fun (z : Z × U) (p : Hh × (U × Mm)) => E z.1 (p.1, p.2.2) := by
  ext ⟨z, u⟩ ⟨h, u', m⟩
  have k := congrFun (congrFun hE z) (h, m)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Fintype.sum_unique, Subsingleton.elim u' default, Subsingleton.elim u default, if_true]
  exact k

/-- The cap of the leg carries the left action: `λ⁻¹ ev (l(η) ⊗ 1) = l(η) λ⁻¹ ev`. -/
theorem capRow_adjLeft (lam : ℂ) (η : G → ℂ) :
    capRow M d sort pc lam * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ
        (1 : Matrix (stringWire d [] × Gm) (stringWire d [] × Gm) ℂ)) =
      adjLeft (Y := strType q (realPow (wordLen ([] : List FineLetter)))) (shoreFamily M) sort η *
        capRow M d sort pc lam := by
  letI : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  letI : Unique (strType q (realPow (wordLen ([] : List FineLetter)))) := inferInstanceAs (Unique Unit)
  set E : Matrix G (Gh × Gm) ℂ := lam⁻¹ • legCap (shoreKindCharts M) sort pc with hE
  have hl : E * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      listLeft (shoreFamily M) sort η * E := by
    rw [hE, Matrix.smul_mul, legCap_left, Matrix.mul_smul]
  have e : capRow M d sort pc lam = Matrix.of fun (z : G × strType q (realPow (wordLen ([] : List FineLetter))))
      (p : Gh × (stringWire d [] × Gm)) => E z.1 (p.1, p.2.2) := by
    ext z p
    simp only [capRow, Matrix.of_apply, hE, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact unitSlot_left (U := stringWire d []) E _ _ hl

/-- **The readouts of the strings carry the left action.** -/
theorem stringJ_adjLeft (lam : ℂ) (η : G → ℂ) : ∀ L : List FineLetter,
    stringJ M d sort pc FP lam L * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ
        (1 : Matrix (stringWire d L × Gm) (stringWire d L × Gm) ℂ)) =
      adjLeft (Y := strType q (realPow (wordLen L))) (shoreFamily M) sort η * stringJ M d sort pc FP lam L
  | [] => capRow_adjLeft lam η
  | [l] => letterReadoutAt_adjLeft M d sort pc l _ η
  | l :: l' :: L => by
    rw [stringJ_cons_cons]
    exact juxtMat_adjLeft _ _ η (letterReadoutAt_adjLeft M d sort pc l _ η)

end SymPlGH.Paper.Section15Steps
