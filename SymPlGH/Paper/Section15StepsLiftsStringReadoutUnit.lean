module

public import SymPlGH.Paper.Section15StepsLiftsStringReadoutProducts
public import SymPlGH.Paper.Section15StepsLiftsSecondWaySeed
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyCoords
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPass

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.46: the readouts carry the vector `𝟙` with `Ω` to the products of the realised units

The vector `𝟙` of a string passes every padded string, on its range (the blocks of each passage add up to the
range projection, `stringPass_ones`); so the splitter of a nonempty string carries `𝟙 ⊗ m` to the product over
`𝒩` of `m` and `Ω` (`hostSplitter_ones`), and the readout of a juxtaposition carries `𝟙 ⊗ Ω` to the product of
the two readouts of `𝟙 ⊗ Ω` (`juxtMat_ones`).

* `stringPass_blockSum`, `stringPass_ones`, `hostSplitter_ones`, `juxtMat_ones`.
-/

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

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {Tw : Type} [Fintype Tw] [DecidableEq Tw] (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
  {Q : Matrix Tw Tw ℂ}

/-- **The blocks of the passage of a string add up to the range projection**, one output fixed: `Q (∑ₓ B_{a x}) = Q`
for every string, and `∑ₓ B_{a x} = Q` for a nonempty one. -/
theorem stringPass_blockSum (hrow : ∀ (b : Bool) (a : fineWire d b), ∑ x, passageBlock (c b) a x = Q)
    (hQh : Qᴴ = Q) (hQQ : Q * Q = Q) :
    ∀ (L : List FineLetter) (a : stringWire d L), Q * ∑ x, passageBlock (stringPass d c L) a x = Q ∧
      (L ≠ [] → ∑ x, passageBlock (stringPass d c L) a x = Q)
  | [], a => by
    refine ⟨?_, fun h => absurd rfl h⟩
    have e : ∀ x : stringWire d [], passageBlock (stringPass d c []) a x = 1 := fun x => by
      ext t t'
      simp [passageBlock, stringPass, Matrix.one_apply]
    simp [e]
  | l :: L, ⟨u, s⟩ => by
    have hl : ∑ x, passageBlock (letterPass d c l) u x = Q := by
      unfold letterPass
      split_ifs
      · simp only [letterPassDual_block, ← Matrix.conjTranspose_sum, hrow, hQh]
      · exact hrow l.1 u
    have hsum : ∑ x, passageBlock (stringPass d c (l :: L)) (u, s) x =
        (∑ x, passageBlock (letterPass d c l) u x) * ∑ y, passageBlock (stringPass d c L) s y := by
      show ∑ x, passageBlock (successiveCablePassage (letterPass d c l) (stringPass d c L)) (u, s) x = _
      rw [Fintype.sum_prod_type]
      simp only [passageBlock_successiveCablePassage, ← Finset.mul_sum, ← Finset.sum_mul]
    have hall : ∑ x, passageBlock (stringPass d c (l :: L)) (u, s) x = Q := by
      rw [hsum, hl, (stringPass_blockSum hrow hQh hQQ L s).1]
    exact ⟨by rw [hall, hQQ], fun _ => hall⟩

/-- **The vector `𝟙` of a nonempty string passes the range of `Q` unchanged**: `c (𝟙 ⊗ t) = t ⊗ 𝟙` when `Q t = t`. -/
theorem stringPass_ones (hrow : ∀ (b : Bool) (a : fineWire d b), ∑ x, passageBlock (c b) a x = Q)
    (hQh : Qᴴ = Q) (hQQ : Q * Q = Q) (l : FineLetter) (L : List FineLetter) (t : Tw → ℂ) (ht : Q *ᵥ t = t)
    (y : Tw) (a : stringWire d (l :: L)) :
    ∑ x, ∑ z, stringPass d c (l :: L) (y, a) (x, z) * t z = t y := by
  have h := (stringPass_blockSum d c hrow hQh hQQ (l :: L) a).2 (List.cons_ne_nil _ _)
  have k := congrFun (congrArg (fun B => B *ᵥ t) h) y
  simp only [ht, Matrix.sum_mulVec] at k
  rw [← k, Finset.sum_apply]
  rfl

/-- The splitting with the first letters and `H` kept, on a vector: the sum over the second string. -/
theorem juxtSplit_mulVec_apply {Hh Mm W W₁ W₂ : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [Fintype W]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] (F₂ : Matrix (Mm × (Hh × (W₂ × Mm))) (W₂ × Mm) ℂ) (e : W ≃ W₁ × W₂)
    (v : Hh × (W × Mm) → ℂ) (h : Hh) (w₁ : W₁) (m₀ : Mm) (b₂ : Hh × (W₂ × Mm)) :
    (juxtSplit F₂ e *ᵥ v) ((h, (w₁, m₀)), b₂) = ∑ w₂, ∑ m, F₂ (m₀, b₂) (w₂, m) * v (h, (e.symm (w₁, w₂), m)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [juxtSplit, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `(1 ⊗ B) v`, in coordinates. -/
theorem one_kron_mulVec_coord {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] (B : Matrix Z Y ℂ)
    (v : X × Y → ℂ) (x : X) (z : Z) :
    (((1 : Matrix X X ℂ) ⊗ₖ B) *ᵥ v) (x, z) = (B *ᵥ fun y => v (x, y)) z := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A matrix on `H ⊗ M` read on `H ⊗ (U ⊗ M)`, `U` a point, carries an action on `M` as before. -/
theorem unitSlot_right {Hh Mm Z U : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [Fintype Z]
    [Unique U] [Fintype U] [DecidableEq U] (E : Matrix Z (Hh × Mm) ℂ) (R : Matrix Mm Mm ℂ) (Lz : Matrix Z Z ℂ)
    (hE : E * ((1 : Matrix Hh Hh ℂ) ⊗ₖ R) = Lz * E) :
    (Matrix.of fun (z : Z × U) (p : Hh × (U × Mm)) => E z.1 (p.1, p.2.2)) *
        ((1 : Matrix Hh Hh ℂ) ⊗ₖ ((1 : Matrix U U ℂ) ⊗ₖ R)) =
      (Matrix.of fun (z : Z × U) (z' : Z × U) => Lz z.1 z'.1) *
        Matrix.of fun (z : Z × U) (p : Hh × (U × Mm)) => E z.1 (p.1, p.2.2) := by
  ext ⟨z, u⟩ ⟨h, u', m⟩
  have hu' : u' = default := Subsingleton.elim _ _
  subst hu'
  have k := congrFun (congrFun hE z) (h, m)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Fintype.sum_unique]
  exact k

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
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl

/-- The blocks of the passages of the fine classes through a padded string add up to its range projection. -/
theorem finePass_rowSum (T : List Bool) (b : Bool) (a : fineWire d b) :
    ∑ x, passageBlock (paddedFinePass M d sort pc FP T b) a x = returning (shoreKindCharts M) sort pc (padded T) := by
  cases b
  · exact (FP T).onRangeL.2.2.2.2.1 a
  · exact (FP T).onRangeR.2.2.2.2.1 a

/-- **The vector `𝟙` of a nonempty string passes the host**: `D_{host,W} (𝟙 ⊗ s) = (ε^* ε s) ⊗ 𝟙` when `ε s` lies in
the host. -/
theorem stringHostPass_ones (hpc : IsPlace M sort pc) (l : FineLetter) (L : List FineLetter) (s : Gm × Gh → ℂ)
    (hs : returning (shoreKindCharts M) sort pc (padded []) *ᵥ (εE *ᵥ s) = εE *ᵥ s) (o₁ : Gm × Gh)
    (w₂ : stringWire d (l :: L)) :
    (stringHostPass FP (l :: L) *ᵥ fun p => s p.2) (o₁, w₂) = (((εE)ᴴ * εE) *ᵥ s) o₁ := by
  have hQh := returning_herm_of hpc (M := M) (sort := sort) (padded [])
  have hQQ := returning_idem_of hpc (M := M) (sort := sort) (padded [])
  have h1 : ((1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) ⊗ₖ εE) *ᵥ (fun p => s p.2) =
      fun p => (εE *ᵥ s) p.2 := by
    have := kron_mulVec_prodVec (1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) εE (fun _ => 1) s
    simp only [one_mul, Matrix.one_mulVec] at this
    exact this
  have h2 : stringThrough M d sort pc FP [] (l :: L) *ᵥ (fun p => (εE *ᵥ s) p.2) = fun r => (εE *ᵥ s) r.1 := by
    funext ⟨y, a⟩
    have k := stringPass_ones d (paddedFinePass M d sort pc FP []) (finePass_rowSum []) hQh hQQ l L (εE *ᵥ s) hs y a
    rw [← k, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have h3 : ((εE)ᴴ ⊗ₖ (1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ)) *ᵥ (fun r => (εE *ᵥ s) r.1) =
      fun r => ((εE)ᴴ *ᵥ (εE *ᵥ s)) r.1 := by
    have := kron_mulVec_prodVec (εE)ᴴ (1 : Matrix (stringWire d (l :: L)) (stringWire d (l :: L)) ℂ) (εE *ᵥ s)
      (fun _ => 1)
    simp only [mul_one, Matrix.one_mulVec] at this
    exact this
  rw [stringHostPass, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h2, h3, Matrix.mulVec_mulVec]

/-- **The readout of a juxtaposition on `𝟙 ⊗ Ω`**: `ε (J₁ ⊗ J₂)(1 ⊗ F_{W₂})(𝟙 ⊗ Ω) = ε (J₁(𝟙 ⊗ Ω) ⊗ J₂(𝟙 ⊗ Ω))` for a
nonempty second string, `J₁` carrying the right action and `J₂` the left action. -/
theorem juxtMat_ones (hpc : IsPlace M sort pc) {L₁ : List FineLetter} (l : FineLetter) (L : List FineLetter)
    (J₁ : Matrix (G × strType q (realPow (wordLen L₁))) (Gh × (stringWire d L₁ × Gm)) ℂ)
    (J₂ : Matrix (G × strType q (realPow (wordLen (l :: L)))) (Gh × (stringWire d (l :: L) × Gm)) ℂ)
    (hJ₁ : ∀ η, J₁ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix (stringWire d L₁) (stringWire d L₁) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η)) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen L₁))) η * J₁)
    (hJ₂ : ∀ η, J₂ * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ
        (1 : Matrix (stringWire d (l :: L) × Gm) (stringWire d (l :: L) × Gm) ℂ)) =
      adjLeft (Y := strType q (realPow (wordLen (l :: L)))) (shoreFamily M) sort η * J₂) :
    juxtMat M d sort pc FP L₁ (l :: L) J₁ J₂ *ᵥ (fun p => capVec M sort pc (p.1, p.2.2)) =
      strConcatTo (shoreKindCharts M) sort (realPow (wordLen L₁)) (realPow (wordLen (l :: L)))
          (realPow (wordLen (L₁ ++ l :: L))) (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]) *ᵥ
        fun r => (J₁ *ᵥ fun p => capVec M sort pc (p.1, p.2.2)) r.1 *
          (J₂ *ᵥ fun p => capVec M sort pc (p.1, p.2.2)) r.2 := by
  obtain ⟨hp, hc, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  set c := coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) with hcd
  set e := stringAppendEquiv d L₁ (l :: L) with he
  set ε := strConcatTo (shoreKindCharts M) sort (realPow (wordLen L₁)) (realPow (wordLen (l :: L)))
    (realPow (wordLen (L₁ ++ l :: L))) (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append])
  set v₁ : Gh × (stringWire d L₁ × Gm) → ℂ := fun p => capVec M sort pc (p.1, p.2.2) with hv₁
  set v₂ : Gh × (stringWire d (l :: L) × Gm) → ℂ := fun p => capVec M sort pc (p.1, p.2.2) with hv₂
  have hJe := readout_juxt_eq (juxtMat M d sort pc FP L₁ (l :: L) J₁ J₂) ε J₁ J₂ (hostSplitter FP (l :: L)) e
    (fun z h w m => rfl)
  -- the two factors of each term of the product over `𝒩`
  set X : G × G → Gh × (stringWire d L₁ × Gm) → ℂ := fun p =>
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix (stringWire d L₁) (stringWire d L₁) ℂ) ⊗ₖ
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1))) *ᵥ v₁ with hX
  set Y : G × G → Gh × (stringWire d (l :: L) × Gm) → ℂ := fun p =>
    (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) ⊗ₖ
      (1 : Matrix (stringWire d (l :: L) × Gm) (stringWire d (l :: L) × Gm) ℂ)) *ᵥ v₂ with hY
  have hV : juxtSplit (hostSplitter FP (l :: L)) e *ᵥ (fun p => capVec M sort pc (p.1, p.2.2)) =
      ∑ p : G × G, c p • fun r => X p r.1 * Y p r.2 := by
    funext ⟨⟨h, w₁, m₀⟩, ⟨h₀, w₂, m'⟩⟩
    set x : Gm → ℂ := fun m => capVec M sort pc (h, m) with hx
    set y : Gh → ℂ := fun h' => capVec M sort pc (h', m') with hy
    have hxP : legMs (q := q) sort pc *ᵥ x = x := by
      funext m; exact capVec_cut_M hP hPh h m
    have hyQ : legHs (shoreKindCharts M) sort pc *ᵥ y = y := by
      funext h'; exact capVec_cut_H (M := M) (pc := pc) hQ hQh h' m'
    have hs : returning (shoreKindCharts M) sort pc (padded []) *ᵥ (εE *ᵥ fun r => x r.1 * y r.2) =
        εE *ᵥ fun r => x r.1 * y r.2 := by
      rw [returning_host_concat_mulVec M sort pc x y, hxP, hyQ]
    have k := stringHostPass_ones (FP := FP) hpc l L (fun r => x r.1 * y r.2) hs (m₀, h₀) w₂
    -- the left side: the splitter on `𝟙 ⊗ x`, read through `e`
    have hL : (juxtSplit (hostSplitter FP (l :: L)) e *ᵥ (fun p => capVec M sort pc (p.1, p.2.2)))
        ((h, (w₁, m₀)), (h₀, (w₂, m'))) =
        (stringHostPass FP (l :: L) *ᵥ fun p => x p.2.1 * y p.2.2) ((m₀, h₀), w₂) := by
      rw [juxtSplit_mulVec_apply]
      simp only [hostSplitter, Matrix.of_apply]
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w' _ => ?_
      conv_rhs => rw [Fintype.sum_prod_type]
      simp only [Finset.sum_mul, Finset.mul_sum, hx, hy]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h'' _ => by ring
    rw [hL, k, strConcatTo_adjoint_mul, balanceWith, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mulVec, kron_mulVec_prodVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 2
    · simp only [hX]
      rw [one_kron_mulVec_coord, one_kron_mulVec_coord]
    · change _ = ((adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) ⊗ₖ
        (1 : Matrix (stringWire d (l :: L) × Gm) (stringWire d (l :: L) × Gm) ℂ)) *ᵥ v₂) (h₀, (w₂, m'))
      conv_rhs => rw [kron_one_mulVec_apply]
  have hJX : ∀ p : G × G, J₁ *ᵥ X p =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen L₁))) (Pi.single p.1 1) *ᵥ
        (J₁ *ᵥ v₁) := by
    intro p
    rw [hX, Matrix.mulVec_mulVec, hJ₁, ← Matrix.mulVec_mulVec]
  have hJY : ∀ p : G × G, J₂ *ᵥ Y p =
      adjLeft (Y := strType q (realPow (wordLen (l :: L)))) (shoreFamily M) sort (Pi.single p.2 1) *ᵥ (J₂ *ᵥ v₂) := by
    intro p
    rw [hY, Matrix.mulVec_mulVec, hJ₂, ← Matrix.mulVec_mulVec]
  have hεb : ε * balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen L₁))))
      (adjLeft (Y := strType q (realPow (wordLen (l :: L)))) (shoreFamily M) sort) = ε := by
    rw [← strConcatTo_adjoint_mul, ← Matrix.mul_assoc, strConcatTo_coisometry, Matrix.one_mul]
  calc juxtMat M d sort pc FP L₁ (l :: L) J₁ J₂ *ᵥ (fun p => capVec M sort pc (p.1, p.2.2))
      = ε *ᵥ ((J₁ ⊗ₖ J₂) *ᵥ (juxtSplit (hostSplitter FP (l :: L)) e *ᵥ
          (fun p => capVec M sort pc (p.1, p.2.2)))) := by
        rw [hJe, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = ε *ᵥ (∑ p : G × G, c p • fun r =>
          (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen L₁))) (Pi.single p.1 1) *ᵥ
            (J₁ *ᵥ v₁)) r.1 *
          (adjLeft (Y := strType q (realPow (wordLen (l :: L)))) (shoreFamily M) sort (Pi.single p.2 1) *ᵥ
            (J₂ *ᵥ v₂)) r.2) := by
        rw [hV, Matrix.mulVec_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.mulVec_smul, kron_mulVec_prodVec, hJX p, hJY p]
    _ = ε *ᵥ (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen L₁))))
          (adjLeft (Y := strType q (realPow (wordLen (l :: L)))) (shoreFamily M) sort) *ᵥ
          fun r => (J₁ *ᵥ v₁) r.1 * (J₂ *ᵥ v₂) r.2) := by
        rw [balanceWith, Matrix.sum_mulVec]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.smul_mulVec, kron_mulVec_prodVec]
    _ = _ := by rw [Matrix.mulVec_mulVec, hεb]

/-- **The readout of a letter carries `𝟙 ⊗ Ω` to the realised unit.** -/
theorem letterString_ones (hpc : IsPlace M sort pc) (had : (core D.presentation).IsHadamard) (positive : 0 < q)
    (l : FineLetter) :
    letterString M d sort pc l *ᵥ (fun p => capVec M sort pc (p.1, p.2.2)) =
      realUnit (shoreKindCharts M) sort pc *ᵥ (shoreFamily M).frameUnit sort := by
  obtain ⟨hp, hc, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  rw [← letterReadout_unit M d sort pc had positive hp hc hQh hPh l]
  funext z
  unfold letterString letterReadoutAt
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
  exact Fintype.sum_equiv (letterIdx M d sort l (Equiv.prodPUnit _)) _ _ (fun p => rfl)

/-- **The readout of a nonempty string carries `𝟙 ⊗ Ω` to the product of the realised units**:
`J_W (𝟙 ⊗ Ω) = 𝗎_c^{⊗ N} 𝟙`. -/
theorem stringJ_ones (hpc : IsPlace M sort pc) (had : (core D.presentation).IsHadamard) (positive : 0 < q)
    (lam : ℂ) : ∀ (L : List FineLetter) (l : FineLetter),
    stringJ M d sort pc FP lam (l :: L) *ᵥ (fun p => capVec M sort pc (p.1, p.2.2)) =
      realUnitPow M sort pc (wordLen (l :: L)) *ᵥ (shoreFamily M).frameUnit sort
  | [], l => by
    show letterString M d sort pc l *ᵥ _ = realUnitPow M sort pc 1 *ᵥ _
    rw [realUnitPow_one]
    exact letterString_ones hpc had positive l
  | l' :: L, l => by
    have k := juxtMat_ones (FP := FP) hpc (L₁ := [l]) l' L (letterString M d sort pc l)
      (stringJ M d sort pc FP lam (l' :: L)) (letterReadoutAt_adjRight M d sort pc l _)
      (stringJ_adjLeft lam · (l' :: L))
    rw [stringJ_cons_cons]
    refine k.trans ?_
    rw [letterString_ones hpc had positive l, stringJ_ones hpc had positive lam L l']
    show _ = realUnitPow M sort pc (wordLen (l' :: L) + 1) *ᵥ _
    funext a
    simp only [realUnitPow, Matrix.mulVec, dotProduct, Matrix.of_apply, CodeFamily.frameUnit, mul_one]
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    rfl

/-- **The realisation read out of a lift of the empty string carries the two actions.** -/
theorem capRow_realisation_actions (hpc : IsPlace M sort pc) (lam : ℂ)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) []) (η : G → ℂ) :
    capRow M d sort pc lam * liftEncoding Y * Y.Λ.bim.l η =
        adjLeft (Y := strType q (realPow (wordLen ([] : List FineLetter)))) (shoreFamily M) sort η *
          (capRow M d sort pc lam * liftEncoding Y) ∧
      capRow M d sort pc lam * liftEncoding Y * Y.Λ.bim.r η =
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen ([] : List FineLetter)))) η *
          (capRow M d sort pc lam * liftEncoding Y) := by
  obtain ⟨-, -, -, -, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  letI : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  constructor
  · rw [Matrix.mul_assoc, ← liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita, liftEncodingR_adjLeft,
      liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita, ← Matrix.mul_assoc, capRow_adjLeft, Matrix.mul_assoc]
  · set E : Matrix G (Gh × Gm) ℂ := lam⁻¹ • legCap (shoreKindCharts M) sort pc with hE
    have hr : E * ((1 : Matrix Gh Gh ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) =
        listRight (shoreFamily M) sort η * E := by
      rw [hE, Matrix.smul_mul, legCap_right, Matrix.mul_smul]
    have e : capRow M d sort pc lam = Matrix.of fun (z : G × strType q (realPow (wordLen ([] : List FineLetter))))
        (p : Gh × (stringWire d [] × Gm)) => E z.1 (p.1, p.2.2) := by
      ext z p
      simp only [capRow, Matrix.of_apply, hE, Matrix.smul_apply, smul_eq_mul]
    have hadj : adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen ([] : List FineLetter)))) η =
        Matrix.of fun (z z' : G × strType q (realPow (wordLen ([] : List FineLetter)))) =>
          listRight (shoreFamily M) sort η z.1 z'.1 := by
      ext ⟨g, u⟩ ⟨g', u'⟩
      erw [adjRight_nil_entry]
      rfl
    have hs := unitSlot_right (U := stringWire d []) E _ _ hr
    rw [Matrix.mul_assoc, liftEncoding_adjRight Y hP η, ← Matrix.mul_assoc, e, hadj]
    exact (congrArg (· * liftEncoding Y) hs).trans (Matrix.mul_assoc _ _ _)

/-- **The realisation read out of a nonempty string carries the lifted unit to the product of the realised
units**, when it carries the left action. -/
theorem stringJ_realisation_unit (hpc : IsPlace M sort pc) (had : (core D.presentation).IsHadamard)
    (positive : 0 < q) (lam : ℂ) (l : FineLetter) (L : List FineLetter)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) (l :: L))
    (hl : ∀ η, stringJ M d sort pc FP lam (l :: L) * liftEncoding Y * Y.Λ.bim.l η =
      adjLeft (Y := strType q (realPow (wordLen (l :: L)))) (shoreFamily M) sort η *
        (stringJ M d sort pc FP lam (l :: L) * liftEncoding Y))
    (u : Matrix Y.Λ.L G ℂ) (hu : IsLiftedVector Y (fun _ => 1) u) :
    stringJ M d sort pc FP lam (l :: L) * liftEncoding Y * u = realUnitPow M sort pc (wordLen (l :: L)) := by
  obtain ⟨-, -, -, -, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  refine eq_of_adjLeft_ones sort _ _ (fun η => ?_) (fun η => realUnitPow_listLeft pc _ η) ?_
  · rw [Matrix.mul_assoc _ u, (hu.1 η).1, ← Matrix.mul_assoc, hl η, Matrix.mul_assoc]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, liftEncoding_liftedVector Y hP hPh _ u hu,
      ← stringJ_ones hpc had positive lam L l]
    congr 1
    funext a
    rw [one_mul]

end Shores

end SymPlGH.Paper.Section15Steps
