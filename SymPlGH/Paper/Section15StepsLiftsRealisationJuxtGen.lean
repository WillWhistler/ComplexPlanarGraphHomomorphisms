module

public import SymPlGH.Paper.Section15StepsLiftsRealisationJuxt
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsHostSandwichGen
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRangeGen
public import SymPlGH.Paper.Section15StepsLiftsEncodingMoritaGen
public import SymPlGH.Paper.Section15StepsLiftsMoritaGen

/-!
# Section 15.11, Lemma 15.46 ((10b)): the realisation of a juxtaposition is the product of the realisations

For strings `W₁`, `W₂` of fine classes with lifts at the place, and the lift of the juxtaposition `W₁ W₂`
identified with `W₁^♮ ⊗_𝒩 W₂^♮` by `U` (with the paddings of the product, (8b)), the realisation read out by a
family of readouts (`J_{W₁ W₂} = ε (J_{W₁} ⊗ J_{W₂}) (1 ⊗ F_{W₂})`) is the product of the realisations:
`ρ_{W₁ W₂} = ε (ρ_{W₁} ⊗ ρ_{W₂}) U`.

* `encoding_product_apply`: the encoding `A = (1_H ⊗ φ^*)(Ω ⊗ 1)` of the product lift, from the padding `φ` of the
  product.
* `capVec_cut_HGen`: `Ω` is cut by the leg `H`.
* `liftHostPass_stringGen`: the host of a string, cut to the place.
* `hostSplit`, `hostSplit_mul_cut`, `encodingR_phi_hostGen`, `hostSplit_stringGen`, `phi_adjoint_cutGen`, `hostSplitter_phi_adjointGen`: the splitter after `φ^*` is `(1_M ⊗ A) φ φ^*`.
* `prodPad_entry`, `prodPad_rhs_entry`, `juxtSplit`, `readout_juxt_eq`, `juxtSplit_encoding`, `absorb_entry`, `row_intertwine`, `row_cut`, `phi_range_absorbGen`, `liftEncoding_rowGen`: the steps.
* `realOfString_appendGen`: `ρ_{W₁ W₂} = ε (ρ_{W₁} ⊗ ρ_{W₂}) U`.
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

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **`Ω` is cut by the leg `H`**: `∑_h Q(h', h) Ω(h, m) = Ω(h', m)`. -/
theorem capVec_cut_HGen
    (hQ : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (hQh : (legHs K sort pc)ᴴ = legHs K sort pc) (h : Gh) (m : Gm) :
    ∑ h' : Gh, legHs K sort pc h h' * capVecGen M K sort pc (h', m) = capVecGen M K sort pc (h, m) := by
  set Q := legHs K sort pc with hQd
  set ev := legCap K sort pc with hev
  have e := legCap_mul_legHs_oneGen (M := M) (K := K) (pc := pc) hQ
  rw [← hQd, ← hev] at e
  have hentry : ∀ g : G, ∑ h' : Gh, ev g (h', m) * Q h' h = ev g (h, m) := by
    intro g
    have := congrFun (congrFun e g) (h, m)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at this
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      mul_one, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact this
  have hstar : ∀ h' : Gh, star (Q h' h) = Q h h' := by
    intro h'
    have := congrFun (congrFun hQh h) h'
    rw [Matrix.conjTranspose_apply] at this
    exact this
  simp only [capVecGen, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, CodeFamily.frameUnit, mul_one,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← hev]
  have h2 := congrArg star (hentry g)
  rw [star_sum] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [star_mul', hstar, mul_comm]

/-- **The passage of a string through the host, cut to the place**: for the passages `T ↦ C_T (1 ⊗ Q_T)` of a
string through the padded strings, `D_host = D_{host,W} (1 ⊗ (M ⊗ H))`. -/
theorem liftHostPass_stringGen (L : List FineLetter) :
    liftHostPassGen (M := M) (K := K) (sort := sort)
        (fun T => cutStringThroughGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) T L) =
      stringHostPassGen (K := K) FP L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
        (legMs (q := q) sort pc ⊗ₖ legHs K sort pc)) := by
  simp only [liftHostPassGen, stringHostPassGen, cutStringThroughGen, Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, returning_host_concatGen, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- **The second encoding after `φ` is the splitting of the passage through the host**:
`(1_M ⊗ B) φ = (D_host ⊗ 1_M)(1 ⊗ Ω)`. -/
theorem encodingR_phi_hostGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ liftEncodingRGen (K := K) Y) * Y.Λ.φ =
      hostSplit (capVecGen M K sort pc) (liftHostPassGen (M := M) (K := K) (sort := sort) cX) := by
  rw [liftHostPass_eqGen Y hP]
  ext ⟨m', h', ξ', m''⟩ ⟨ξ, m⟩
  simp only [hostSplit, liftEncodingRGen, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, Prod.mk.injEq, ite_and,
    ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [sum_three_last_first]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The splitting of the host of a string**, cut to the place, is the splitter cut by the leg `M`. -/
theorem hostSplit_stringGen (hpc : IsPlace M sort pc) (L : List FineLetter) :
    hostSplit (capVecGen M K sort pc) (liftHostPassGen (M := M) (K := K) (sort := sort)
        (fun T => cutStringThroughGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) T L)) =
      hostSplitterGen (K := K) FP L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ legMs (q := q) sort pc) := by
  obtain ⟨-, hr, -⟩ := isPlace_facts hpc
  rw [liftHostPass_stringGen]
  exact hostSplit_mul_cut _ _ _ _ (capVec_cut_HGen (M := M) (K := K) (pc := pc) (hr _ _).1 (hr _ _).2)

/-- `φ^*` is cut by the leg `M`: `(1 ⊗ l(p_c)) φ^* = φ^*`. -/
theorem phi_adjoint_cutGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) * (Y.Λ.φ)ᴴ = (Y.Λ.φ)ᴴ := by
  have hsrc : (Y.Λ.φ)ᴴ * Y.Λ.φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := Y.Λ.φ_source
  have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have h1 : Y.Λ.φ * ((Y.Λ.φ)ᴴ * Y.Λ.φ) = Y.Λ.φ := by rw [hsrc]; exact mul_balance_of_gram _ _ hsrc hsi
  have h2 : (Y.Λ.φ * ((Y.Λ.φ)ᴴ * Y.Λ.φ))ᴴ = (Y.Λ.φ)ᴴ := by rw [h1]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h2
  rw [← hsrc]
  exact h2

/-- **The splitter after `φ^*`**: `F_W φ^* = (1_M ⊗ A) φ φ^*` for the lift of a string at the place. -/
theorem hostSplitter_phi_adjointGen (hpc : IsPlace M sort pc) {L : List FineLetter}
    (Y : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) L) :
    hostSplitterGen (K := K) FP L * (Y.Λ.φ)ᴴ = ((1 : Matrix Gm Gm ℂ) ⊗ₖ liftEncodingGen (K := K) Y) * (Y.Λ.φ * (Y.Λ.φ)ᴴ) := by
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hP := (hl (strType q [true])).1
  have hPh := (hl (strType q [true])).2
  rw [← liftEncodingR_eq_liftEncodingGen Y hP hPh Y.Λ.morita, ← Matrix.mul_assoc, encodingR_phi_hostGen Y hP,
    hostSplit_stringGen (K := K) hpc, Matrix.mul_assoc, phi_adjoint_cutGen (K := K) Y hP]

/-- **The encoding of the first lift after `U` lands in `M ⊗_𝒩 W₂^♮`, cut by the leg**: `φ₂ φ₂^*` fixes
`(A ⊗ 1) U` for a row `A : X^♮ → M` of the encoding that carries the right action. -/
theorem phi_range_absorbGen {Xo₁ Xo₂ L : Type} [Fintype Xo₁] [DecidableEq Xo₁] [Fintype Xo₂] [DecidableEq Xo₂]
    [Fintype L] [DecidableEq L]
    {cX₁ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₁) (Xo₁ × (G × strType q (padded T))) ℂ}
    {cX₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₂) (Xo₂ × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo₁ cX₁) (Y₂ : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo₂ cX₂)
    (U : Matrix (Y₁.Λ.L × Y₂.Λ.L) L ℂ) (hUU : Uᴴ * U = 1)
    (hUb : U * Uᴴ = balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l) (Ar : Matrix Gm Y₁.Λ.L ℂ)
    (hA : ∀ η, Ar * Y₁.Λ.bim.r η = adjRight (shoreFamily M) sort (K.strCarrier [true]) η * Ar)
    (hAP : legMs (q := q) sort pc * Ar = Ar) :
    (Y₂.Λ.φ * (Y₂.Λ.φ)ᴴ) * ((Ar ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * U) = (Ar ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * U := by
  have hbal : balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true])) Y₂.Λ.bim.l *
      (Ar ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) =
      (Ar ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l := by
    simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hA]
  have hbU : balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l * U = U := by
    rw [← hUb, Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [Y₂.Λ.φ_range, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Ar ⊗ₖ _), hbal, Matrix.mul_assoc, hbU,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hAP]

/-- A row of the encoding carries the right action and is cut by the leg `M`. -/
theorem liftEncoding_rowGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (h : Gh) (w : Xo) :
    (∀ η, (Matrix.of fun m p => liftEncodingGen (K := K) Y (h, (w, m)) p) * Y.Λ.bim.r η =
      adjRight (shoreFamily M) sort (K.strCarrier [true]) η *
        Matrix.of fun m p => liftEncodingGen (K := K) Y (h, (w, m)) p) ∧
    legMs (q := q) sort pc * (Matrix.of fun m p => liftEncodingGen (K := K) Y (h, (w, m)) p) =
      Matrix.of fun m p => liftEncodingGen (K := K) Y (h, (w, m)) p := by
  refine ⟨fun η => row_intertwine _ _ _ (liftEncoding_adjRightGen (K := K) Y hP η) h w, ?_⟩
  exact row_cut (capVecGen M K sort pc) (Y.Λ.φ)ᴴ _ (phi_adjoint_cutGen (K := K) Y hP) h w

/-- **Lemma 15.46, a juxtaposition**: for readouts `J` of the strings and the lift of `W₁ W₂` identified with
`W₁^♮ ⊗_𝒩 W₂^♮` by `U` (with the paddings of the product), `ρ_{W₁ W₂} = ε (ρ_{W₁} ⊗ ρ_{W₂}) U`. -/
theorem realOfString_appendGen (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc T}
    {J : Readout M d sort} {ν : List FineLetter → ℝ} (hJ : StringReadoutGen (K := K) FPc J ν) {L₁ L₂ : List FineLetter}
    (Y₁ : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L₁)
    (Y₂ : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L₂)
    (Y₁₂ : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) (L₁ ++ L₂))
    (U : Matrix (Y₁.Λ.L × Y₂.Λ.L) Y₁₂.Λ.L ℂ) (hU : IsProductLiftGen (K := K) Y₁ Y₂ Y₁₂ (stringJuxt d L₁ L₂) U) :
    realOfStringGen (K := K) J Y₁₂ =
      strConcatTo K sort (realPow (wordLen L₁)) (realPow (wordLen L₂)) (realPow (wordLen (L₁ ++ L₂)))
          (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]) *
        ((realOfStringGen (K := K) J Y₁ ⊗ₖ realOfStringGen (K := K) J Y₂) * U) := by
  obtain ⟨hUU, hUb, -, -, -, hφ, -⟩ := hU
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hP := (hl (strType q [true])).1
  set e := stringAppendEquiv d L₁ L₂ with he
  have hJe := readout_juxt_eq (juxtJGen (K := K) (fun T => FPc (padded T)) J L₁ L₂)
    (strConcatTo K sort (realPow (wordLen L₁)) (realPow (wordLen L₂)) (realPow (wordLen (L₁ ++ L₂)))
      (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]))
    (J L₁) (J L₂) (hostSplitterGen (K := K) (fun T => FPc (padded T)) L₂) e (fun z h w m => rfl)
  have hJA : J (L₁ ++ L₂) * liftEncodingGen (K := K) Y₁₂ = juxtJGen (K := K) (fun T => FPc (padded T)) J L₁ L₂ * liftEncodingGen (K := K) Y₁₂ :=
    (hJ.1.2 L₁ L₂).2 Y₁₂
  have hφe : ∀ (m₁ : Gm) (p : Y₁.Λ.L × Y₂.Λ.L) (w : stringWire d (L₁ ++ L₂)) (m : Gm),
      ∑ l, U p l * Y₁₂.Λ.φ (m₁, l) (w, m) =
        ∑ m₂, Y₁.Λ.φ (m₁, p.1) ((e w).1, m₂) * Y₂.Λ.φ (m₂, p.2) ((e w).2, m) := by
    intro m₁ p w m
    have k := congrFun (congrFun hφ (m₁, p)) (e w, m)
    rw [prodPad_entry e (stringJuxt d L₁ L₂) (fun r x => rfl) U Y₁₂.Λ.φ m₁ p w m, prodPad_rhs_entry] at k
    exact k
  have hA : ∀ h w m x, liftEncodingGen (K := K) Y₁₂ (h, (w, m)) x =
      ∑ p : Y₁.Λ.L × Y₂.Λ.L, U p x * ∑ m₂, liftEncodingGen (K := K) Y₁ (h, ((e w).1, m₂)) p.1 *
        star (Y₂.Λ.φ (m₂, p.2) ((e w).2, m)) := by
    intro h w m x
    simp only [liftEncodingGen, Matrix.of_apply, Matrix.conjTranspose_apply]
    exact encoding_product_apply (capVecGen M K sort pc) Y₁₂.Λ.φ Y₁.Λ.φ Y₂.Λ.φ U e hUU hφe h w m x
  have habs : ∀ h w₁ m₀ p₃ x, ∑ m₂, ∑ p₂, (Y₂.Λ.φ * (Y₂.Λ.φ)ᴴ) (m₀, p₃) (m₂, p₂) *
      ∑ p₁, liftEncodingGen (K := K) Y₁ (h, (w₁, m₂)) p₁ * U (p₁, p₂) x = ∑ p₁, liftEncodingGen (K := K) Y₁ (h, (w₁, m₀)) p₁ * U (p₁, p₃) x := by
    intro h w₁ m₀ p₃ x
    obtain ⟨hr, hc⟩ := liftEncoding_rowGen (K := K) Y₁ hP h w₁
    exact absorb_entry _ (Matrix.of fun m p => liftEncodingGen (K := K) Y₁ (h, (w₁, m)) p) U
      (phi_range_absorbGen (K := K) Y₁ Y₂ U hUU hUb _ hr hc) m₀ p₃ x
  have hK := juxtSplit_encoding (hostSplitterGen (K := K) (fun T => FPc (padded T)) L₂) e (liftEncodingGen (K := K) Y₁₂) (liftEncodingGen (K := K) Y₁) (liftEncodingGen (K := K) Y₂) U
    Y₂.Λ.φ hA (hostSplitter_phi_adjointGen (K := K) hpc Y₂) habs
  unfold realOfStringGen
  rw [hJA, hJe, Matrix.mul_assoc, Matrix.mul_assoc, hK, ← Matrix.mul_assoc (J L₁ ⊗ₖ J L₂), ← Matrix.mul_kronecker_mul]

end Shores

end SymPlGH.Paper.Section15Steps
