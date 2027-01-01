module

public import SymPlGH.Paper.Section14StepsChannelWire
public import SymPlGH.Paper.Section14StepsBaseVectorMapWire

@[expose] public section

attribute [local simp] Function.swap

/-!
# The matrices of a vector in the orientation of the passage, and the projection onto `𝕄^*`
(Lemma 14.17(c), (d); Lemma 14.20 (c))

The matrices of a vector `ψ` on `𝕐` are `K_μ(z, x) = ⟨μ, P_{zx} ψ⟩` with `P_{zx}` the blocks of the passage
(`StepsChannelBridge.vecMatrices (passageBlock f)`). Their transposes are the matrices that the inverse passage
reads (`exists_displacementWire_of_vector`), and lie in a displacement wire `𝕄₀ = W 𝒜`; so the `K_μ` lie in
`𝕄₀ᵀ = Wᵀ 𝒜ᵀ`, a displacement wire of the conjugate algebra `𝒜ᵀ = conj 𝒜` (`conjSide`, `transposeWire`,
`exists_displacementWire_of_vector_left`). The dual `(𝕄₀ᵀ)^* = conj 𝕄₀` has the conjugated basis, and its
projection is realisable on the matrices of a self-dual colour wire: it is the conjugated Choi matrix of the
channel `Φ ∘ E` of `𝕄₀` (`dispProj_dualTranspose_realisable`).

`baseVectorForm_map_of_vector` is Lemma 14.20 (c) with these inputs: for a realisable `ψ ≠ 0` the map
`j_ψ : 𝕹 → 𝕐` with `𝕹 = 𝕄^*` and `𝕄 = 𝕄₀ᵀ` the displacement wire of its matrices is realisable, sends the base
vector of `𝕹` to `ψ`, commutes with the passages of the colour, and, for `ψ` transparent to the other colour and `𝕐`
running from `1` to `1`, with those of the other colour.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsBaseVectorMap

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsChannelWire
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r]

/-! ## The conjugate algebra and the transposed displacement wire -/

/-- **The conjugate algebra of a side** `conj 𝒜 = 𝒜ᵀ`: the minimal projections `conj E_g = E_gᵀ`. -/
def conjSide (A : SideAlgebra ι r d) : SideAlgebra ι r d where
  E := fun g => (A.E g)ᵀ
  part := A.part
  part_card := A.part_card
  v := fun g a => star (A.v g a)
  E_eq := fun g a b => by
    rw [transpose_apply, A.E_eq]
    split_ifs with h1 h2 h2
    · simp only [Complex.star_def, Complex.conj_conj]; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  v_abs := fun g a => by
    have h := A.v_abs g a
    calc conj (star (A.v g a)) * star (A.v g a) = conj (A.v g a) * A.v g a := by
          simp only [Complex.star_def, Complex.conj_conj]; ring
      _ = _ := h
  orth := fun g h => by
    rw [← transpose_mul, A.orth h g]
    by_cases e : g = h
    · subst e; simp
    · rw [if_neg (Ne.symm e), if_neg e, transpose_zero]
  sum_one := by
    rw [← transpose_sum, A.sum_one, transpose_one]
  E_zero := fun a b => by
    rw [transpose_apply, A.E_zero]
    by_cases e : A.part a = A.part b
    · rw [if_pos e.symm, if_pos e]
    · rw [if_neg (Ne.symm e), if_neg e]

variable {A : SideAlgebra ι r d}

theorem conjSide_E (g : Fin r) : (conjSide A).E g = (A.E g)ᵀ := rfl

theorem W_transpose_one (M : DisplacementWire A) : M.Wᵀ *ᵥ (fun _ : ι => (1 : ℂ)) = fun _ => 1 := by
  have h : M.Wᴴ *ᵥ (fun _ : ι => (1 : ℂ)) = fun _ => 1 := by
    conv_lhs => rw [← M.fixOne]
    rw [mulVec_mulVec, W_adj_mul, one_mulVec]
  funext a
  have := congrArg star (congrFun h a)
  simp only [mulVec, dotProduct, conjTranspose_apply, mul_one, star_sum, star_star, star_one] at this
  simpa [mulVec, dotProduct, transpose_apply] using this

/-- **The transposed displacement wire** `𝕄ᵀ = Wᵀ (conj 𝒜)` of `𝕄 = W 𝒜`. -/
def transposeWire (M : DisplacementWire A) : DisplacementWire (conjSide A) where
  W := M.Wᵀ
  unitary := by
    have h := congrArg Matrix.transpose (W_adj_mul M)
    rw [transpose_mul, transpose_one] at h
    rw [show (M.Wᵀ)ᴴ = (M.Wᴴ)ᵀ from by ext; simp]
    exact h
  fixOne := W_transpose_one M
  τ := M.τ.symm
  parts := fun x a h => by
    rw [transpose_apply]
    have : A.part a ≠ M.τ (A.part x) := fun e =>
      h (by show A.part x = M.τ.symm (A.part a); rw [e, Equiv.symm_apply_apply])
    exact M.parts a x this
  π := M.π.symm
  conjE := fun g => by
    have h := (dualWire M).conjE g
    simp only [dualWire_W, conjTranspose_conjTranspose] at h
    have e : (M.Wᵀ)ᴴ = (M.Wᴴ)ᵀ := by ext; simp
    rw [conjSide_E, conjSide_E, e, show M.π.symm g = (dualWire M).π g from rfl, ← h, transpose_mul,
      transpose_mul, Matrix.mul_assoc]

theorem W_mul_E (M : DisplacementWire A) (g : Fin r) : M.W * A.E g = A.E (M.π g) * M.W := by
  rw [← M.conjE g, Matrix.mul_assoc, Matrix.mul_assoc, W_adj_mul, Matrix.mul_one]

/-- The basis of `𝕄ᵀ` is the transposed basis of `𝕄`: `X_gᵀ = Xᵀ_{π(g)}`. -/
theorem basis_transpose (M : DisplacementWire A) (g : Fin r) :
    (basis M g)ᵀ = basis (transposeWire M) (M.π g) := by
  unfold basis
  rw [transpose_smul, W_mul_E, transpose_mul]
  rfl

/-- The basis of `(𝕄ᵀ)^*` is the conjugated basis of `𝕄`. -/
theorem basis_dualTranspose (M : DisplacementWire A) (g : Fin r) :
    basis (dualWire (transposeWire M)) g = (basis M g).map star := by
  ext a b
  simp only [basis, dualWire_W, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.mul_apply,
    conjTranspose_apply, star_mul', star_sum, star_inv₀]
  rw [show star (sqd d) = sqd d from conj_sqd]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  show star (M.W a x) * (A.E g) b x = _
  rw [← E_conj (A := A) g x b]
  rfl

theorem dispProj_dualTranspose (M : DisplacementWire A) :
    dispProj (dualWire (transposeWire M)) = (dispProj M).map star := by
  rw [dispProj_map_star]
  have e : dispBasis (dualWire (transposeWire M)) = (dispBasis M).map star := by
    ext p g
    simp only [dispBasis, Matrix.of_apply, Matrix.map_apply, basis_dualTranspose]
  rw [dispProj, e]

theorem span_transpose (M : DisplacementWire A) {X : Matrix ι ι ℂ}
    (hX : X ∈ Submodule.span ℂ (Set.range (basis M))) :
    Xᵀ ∈ Submodule.span ℂ (Set.range (basis (transposeWire M))) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
  rw [transpose_sum]
  refine Submodule.sum_mem _ fun g _ => ?_
  rw [transpose_smul, basis_transpose]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-! ## `conj 𝒜 = 𝒜`: the transposed wire as a displacement wire of `𝒜` -/

section Conj

variable (hc : ∀ g, ∃ h, (A.E g).map star = A.E h)

theorem E_ne_zero [Nonempty ι] (g : Fin r) : A.E g ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  intro h
  have e := congrFun (congrFun h a) a
  rw [A.E_eq, if_pos rfl, Matrix.zero_apply, mul_comm] at e
  have hv := A.v_abs g a
  rw [e] at hv
  have hr : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast NeZero.ne r)
  exact hr hv.symm

theorem E_injective [Nonempty ι] : Function.Injective A.E := by
  intro g h e
  by_contra hne
  have o := A.orth g h
  rw [if_neg hne, e, A.orth h h, if_pos rfl] at o
  exact E_ne_zero h o

/-- The permutation `σ` of the minimal projections with `conj E_g = E_{σ(g)}`. -/
def conjPerm [Nonempty ι] : Equiv.Perm (Fin r) :=
  Equiv.ofBijective (fun g => (hc g).choose) (Finite.injective_iff_bijective.mp fun g h e => by
    have eg := (hc g).choose_spec
    have eh := (hc h).choose_spec
    have : (A.E g).map star = (A.E h).map star := by rw [eg, eh]; exact congrArg A.E e
    refine E_injective (ι := ι) (A := A) ?_
    ext a b
    have := congrArg star (congrFun (congrFun this a) b)
    simpa using this)

theorem transpose_E_eq [Nonempty ι] (g : Fin r) : (A.E g)ᵀ = A.E (conjPerm hc g) := by
  rw [show conjPerm hc g = (hc g).choose from rfl, ← (hc g).choose_spec]
  ext a b
  rw [transpose_apply, Matrix.map_apply, ← E_conj (A := A) g a b]
  rfl

theorem conjSide_E_eq [Nonempty ι] (g : Fin r) : (conjSide A).E g = A.E (conjPerm hc g) :=
  transpose_E_eq hc g

/-- **A displacement wire of `conj 𝒜` is a displacement wire of `𝒜`** when `conj 𝒜 = 𝒜`: the same unitary, the
minimal projections renumbered by `σ`. -/
def ofConj [Nonempty ι] (M : DisplacementWire (conjSide A)) : DisplacementWire A where
  W := M.W
  unitary := M.unitary
  fixOne := M.fixOne
  τ := M.τ
  parts := M.parts
  π := (conjPerm hc).symm.trans (M.π.trans (conjPerm hc))
  conjE := fun g => by
    have h := M.conjE ((conjPerm hc).symm g)
    rw [conjSide_E_eq hc, conjSide_E_eq hc, Equiv.apply_symm_apply] at h
    exact h

theorem basis_ofConj [Nonempty ι] (M : DisplacementWire (conjSide A)) (g : Fin r) :
    basis (ofConj hc M) (conjPerm hc g) = basis M g := by
  unfold basis
  rw [conjSide_E_eq hc]
  rfl

theorem span_ofConj [Nonempty ι] (M : DisplacementWire (conjSide A)) :
    Submodule.span ℂ (Set.range (basis (ofConj hc M))) = Submodule.span ℂ (Set.range (basis M)) := by
  congr 1
  ext X
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨(conjPerm hc).symm g, ?_⟩
    rw [← basis_ofConj hc, Equiv.apply_symm_apply]
  · rintro ⟨g, rfl⟩
    exact ⟨conjPerm hc g, basis_ofConj hc M g⟩

theorem dualWire_ofConj_W [Nonempty ι] (M : DisplacementWire (conjSide A)) :
    (dualWire (ofConj hc M)).W = (dualWire M).W := rfl

theorem basis_dual_ofConj [Nonempty ι] (M : DisplacementWire (conjSide A)) (g : Fin r) :
    basis (dualWire (ofConj hc M)) (conjPerm hc g) = basis (dualWire M) g := by
  unfold basis
  rw [conjSide_E_eq hc]
  rfl

theorem dispProj_dual_ofConj [Nonempty ι] (M : DisplacementWire (conjSide A)) :
    dispProj (dualWire (ofConj hc M)) = dispProj (dualWire M) := by
  ext p q
  simp only [dispProj, Matrix.mul_apply, conjTranspose_apply, dispBasis, Matrix.of_apply]
  rw [← Equiv.sum_comp (conjPerm hc)]
  simp only [basis_dual_ofConj hc]

end Conj

variable {l r₀ : ℕ} {P : Presentation l r₀} {R : ResiduePalette P} {D : FramedProductData P R}
variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic in
/-- **The matrices of a vector lie in one displacement wire** (Lemma 14.17(d)), in the orientation of the
passage: for a realisable passage `f` of the colour through `𝕐` with the blocks `P_{zx}` and a realisable
`ψ ≠ 0`, the matrices `K_μ(z, x) = ⟨μ, P_{zx} ψ⟩` lie in `𝕄₀ᵀ`, for the displacement wire `𝕄₀` of the channel
of `ψ`. -/
theorem exists_displacementWire_of_vector_left [Nonempty ι] {V : FramedWire D ι} (hA : IsSideAlgebra D V A)
    (hE : IsChannel D V A.E) (finite : FiniteAt D V.matricesWord)
    {Y : Type} [Fintype Y] [DecidableEq Y] (W : FramedWire D Y) {f : Matrix (Y × ι) (ι × Y) ℂ}
    (hf : RealisablePassage V W f) (blocks : StepsChannelBridge.PassageBlocks (passageBlock f)) {ψ : Y → ℂ}
    (hψ0 : ψ ≠ 0)
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) W.word
      emptyPacketChart W.chart) :
    ∃ M₀ : DisplacementWire A, IsDisplacementWire D V M₀ ∧
      ∀ μ, StepsChannelBridge.vecMatrices (passageBlock f) ψ μ ∈
        Submodule.span ℂ (Set.range (basis (transposeWire M₀))) := by
  obtain ⟨M₀, hM, hmem⟩ := exists_displacementWire_of_vector entryPeriod positive periodic hA hE finite W hf
    blocks hψ0 hψ
  refine ⟨M₀, hM, fun μ => ?_⟩
  have e : StepsChannelBridge.vecMatrices (passageBlock f) ψ μ =
      (StepsChannelBridge.vecMatrices (fun z x => passageBlock f x z) ψ μ)ᵀ := by
    ext z x; rfl
  rw [e]
  exact span_transpose M₀ (hmem μ)

include positive periodic in
/-- **The projection onto `(𝕄₀ᵀ)^* = conj 𝕄₀` is realisable** on the matrices of a self-dual colour wire
(Lemma 14.17(c)): it is `d⁻¹` times the conjugated Choi matrix of the channel `Φ ∘ E`, whose Kraus map is that of
the family `W E_g`. -/
theorem dispProj_dualTranspose_realisable [Nonempty ι] (V : FramedWire D ι) (selfWord : V.dualWord = V.word)
    (selfChart : V.dualChart = V.chart) (hE : IsChannel D V A.E) {M₀ : DisplacementWire A}
    (hM : IsDisplacementWire D V M₀) :
    RealisableOnMatrices V (dispProj (dualWire (transposeWire M₀))) := by
  obtain ⟨L, _, _, G, hG, hform⟩ := hM
  have hGE := hG.comp hE
  have h := realisable_choi_conj entryPeriod positive periodic V selfWord selfChart hGE
  have hk : ∀ X, StepsChannel.kraus (fun p : L × Fin r => G p.1 * A.E p.2) X =
      StepsChannel.kraus (fun g => M₀.W * A.E g) X :=
    StepsCommutant.kraus_compFamily_eq A G _ hform
  rw [choi_eq_of_kraus hk, choi_WE] at h
  have e : ((d : ℂ) • dispProj M₀).map star = (d : ℂ) • (dispProj M₀).map star := by
    ext p q; simp
  rw [e] at h
  have dn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (sideParts_ne_zero A)
  have h' := D.neutralCodeMapBank_smul h _ (inv_ne_zero dn)
  rw [smul_smul, inv_mul_cancel₀ dn, one_smul] at h'
  rw [dispProj_dualTranspose]
  exact h'

include positive periodic in
/-- **Lemma 14.20 (c) at the datum, from the realisable vector.** Let the self-dual colour wire `V` of a side,
at finite type at its four legs, pass a wire `𝕐` by a realisable passage `f` with the blocks `P_{zx}`, and let
`ψ ≠ 0` be realisable on `𝕐`. Its matrices lie in the displacement wire `𝕄 = 𝕄₀ᵀ` (Lemma 14.17(d)); with
`𝕹 = 𝕄^*`, whose projection is realisable (Lemma 14.17(c)), the map `j_ψ(Z) = d^{-1/2} ∑ Z(x, z) P_{zx} ψ` is
realisable from `𝕹` to `𝕐`, sends the base vector of `𝕹` to `ψ`, commutes with the passages of the colour, and, if
`ψ` is transparent to the other colour and `𝕐` runs from `1` to `1`, commutes with the passages of the other
colour, `𝕹` carrying the passage formed with the exponents `1, 1`. -/
theorem baseVectorForm_map_of_vector [Nonempty ι] (V : FramedWire D ι) (selfWord : V.dualWord = V.word)
    (selfChart : V.dualChart = V.chart) (hA : IsSideAlgebra D V A) (hE : IsChannel D V A.E)
    (finite : FiniteAt D V.matricesWord) {Y : Type} [Fintype Y] [DecidableEq Y] (Wy : FramedWire D Y)
    {f : Matrix (Y × ι) (ι × Y) ℂ} (hf : RealisablePassage V Wy f)
    (blocks : StepsChannelBridge.PassageBlocks (passageBlock f)) {ψ : Y → ℂ} (hψ0 : ψ ≠ 0)
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Wy.word
      emptyPacketChart Wy.chart) :
    ∃ (M₀ : DisplacementWire A) (proj : RealisableOnMatrices V (dispProj (dualWire (transposeWire M₀)))),
      IsDisplacementWire D V M₀ ∧
      (∀ μ, StepsChannelBridge.vecMatrices (passageBlock f) ψ μ ∈
        Submodule.span ℂ (Set.range (basis (transposeWire M₀)))) ∧
      Realisable (dispFrame V (dualWire (transposeWire M₀)) proj) Wy
        (jmap (passageBlock f) ψ (dualWire (transposeWire M₀))) ∧
      jmap (passageBlock f) ψ (dualWire (transposeWire M₀)) *ᵥ StepsBaseVector.e₀ = ψ ∧
      (∀ z x, passageBlock f z x * jmap (passageBlock f) ψ (dualWire (transposeWire M₀)) =
        jmap (passageBlock f) ψ (dualWire (transposeWire M₀)) *
          StepsDisplacement.pass (dualWire (transposeWire M₀)) z x) ∧
      ∀ (C : Matrix ι ι ℂ) (Rr : ι → ι → Matrix Y Y ℂ), C.IsHadamard →
        StepsRuns.RunsFrom C (passageBlock f) Rr 1 1 →
        (∀ yh y, Rr yh y *ᵥ ψ = if yh = y then ψ else 0) →
        (∀ yh y g, StepsOtherColour.kap C 1 1 yh y (basis (dualWire (transposeWire M₀)) g) ∈
          Submodule.span ℂ (Set.range (basis (dualWire (transposeWire M₀))))) →
        ∀ yh y, Rr yh y * jmap (passageBlock f) ψ (dualWire (transposeWire M₀)) =
          jmap (passageBlock f) ψ (dualWire (transposeWire M₀)) *
            StepsOtherPassage.compression (dualWire (transposeWire M₀)) C 1 1 yh y := by
  obtain ⟨M₀, hM, hmem⟩ := exists_displacementWire_of_vector_left entryPeriod positive periodic hA hE finite Wy
    hf blocks hψ0 hψ
  have proj := dispProj_dualTranspose_realisable entryPeriod positive periodic V selfWord selfChart hE hM
  exact ⟨M₀, proj, hM, hmem,
    baseVectorForm_map entryPeriod positive periodic V Wy hf blocks hψ (transposeWire M₀) hmem proj⟩

include positive periodic in
/-- **Lemma 14.20 (c) at the datum, in a displacement wire of `𝒜`.** With `conj 𝒜 = 𝒜` (part of
`IsSideAlgebra`), the matrices `K_μ(z, x) = ⟨μ, P_{zx} ψ⟩` of a realisable `ψ ≠ 0` lie in the displacement wire
`𝕄 = 𝕄₀ᵀ` of `𝒜` (Lemma 14.17(d)); with `𝕹 = 𝕄^*`, whose projection is realisable (Lemma 14.17(c)), the map
`j_ψ(Z) = d^{-1/2} ∑ Z(x, z) P_{zx} ψ` is realisable from `𝕹` to `𝕐`, sends the base vector of `𝕹` to `ψ`, commutes
with the passages of the colour, and, if `ψ` is transparent to the other colour and `𝕐` runs from `1` to `1`, with
the passages of the other colour, `𝕹` carrying the passage formed with the exponents `1, 1`. -/
theorem baseVectorForm_map_of_vector_side [Nonempty ι] (V : FramedWire D ι) (selfWord : V.dualWord = V.word)
    (selfChart : V.dualChart = V.chart) (hA : IsSideAlgebra D V A) (hE : IsChannel D V A.E)
    (finite : FiniteAt D V.matricesWord) {Y : Type} [Fintype Y] [DecidableEq Y] (Wy : FramedWire D Y)
    {f : Matrix (Y × ι) (ι × Y) ℂ} (hf : RealisablePassage V Wy f)
    (blocks : StepsChannelBridge.PassageBlocks (passageBlock f)) {ψ : Y → ℂ} (hψ0 : ψ ≠ 0)
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Wy.word
      emptyPacketChart Wy.chart) :
    ∃ (M : DisplacementWire A) (proj : RealisableOnMatrices V (dispProj (dualWire M))),
      (∀ μ, StepsChannelBridge.vecMatrices (passageBlock f) ψ μ ∈ Submodule.span ℂ (Set.range (basis M))) ∧
      Realisable (dispFrame V (dualWire M) proj) Wy (jmap (passageBlock f) ψ (dualWire M)) ∧
      jmap (passageBlock f) ψ (dualWire M) *ᵥ StepsBaseVector.e₀ = ψ ∧
      (∀ z x, passageBlock f z x * jmap (passageBlock f) ψ (dualWire M) =
        jmap (passageBlock f) ψ (dualWire M) * StepsDisplacement.pass (dualWire M) z x) ∧
      ∀ (C : Matrix ι ι ℂ) (Rr : ι → ι → Matrix Y Y ℂ), C.IsHadamard →
        StepsRuns.RunsFrom C (passageBlock f) Rr 1 1 →
        (∀ yh y, Rr yh y *ᵥ ψ = if yh = y then ψ else 0) →
        (∀ yh y g, StepsOtherColour.kap C 1 1 yh y (basis (dualWire M) g) ∈
          Submodule.span ℂ (Set.range (basis (dualWire M)))) →
        ∀ yh y, Rr yh y * jmap (passageBlock f) ψ (dualWire M) =
          jmap (passageBlock f) ψ (dualWire M) * StepsOtherPassage.compression (dualWire M) C 1 1 yh y := by
  obtain ⟨M₀, hM, hmem⟩ := exists_displacementWire_of_vector_left entryPeriod positive periodic hA hE finite Wy
    hf blocks hψ0 hψ
  have proj₀ := dispProj_dualTranspose_realisable entryPeriod positive periodic V selfWord selfChart hE hM
  set M := ofConj hA.2 (transposeWire M₀)
  have proj : RealisableOnMatrices V (dispProj (dualWire M)) := by
    rw [dispProj_dual_ofConj]; exact proj₀
  have hmem' : ∀ μ, StepsChannelBridge.vecMatrices (passageBlock f) ψ μ ∈
      Submodule.span ℂ (Set.range (basis M)) := fun μ => by rw [span_ofConj]; exact hmem μ
  exact ⟨M, proj, hmem', baseVectorForm_map entryPeriod positive periodic V Wy hf blocks hψ M hmem' proj⟩

end SymPlGH.Paper.StepsBaseVectorMap
