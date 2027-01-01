module

public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsCore
public import SymPlGH.Paper.Section15StepsLiftsStringRealisations
public import SymPlGH.Paper.Section15StepsLiftsOnesPass
public import SymPlGH.Paper.Section15StepsLiftsMoritaMaps

/-!
# Section 15.11, Lemma 15.46 for the range of a projection on a string: the lifted unit

The vector `𝟙 ⊗ Ω` of `H ⊗ W ⊗ M` (`Ω = ev^*(𝟙)`, `𝟙` on every letter of the string `W`) lies in the range of the
encoding `A_W` of every lift of `W` at a place: the host sandwich `S_host = A_W A_W^*` (60b) carries it to `λ₀` times
itself, because `𝟙` passes the host (Lemma 15.43, the vector `𝟙` passes every padded string) and the host sandwich
of `∅` is `E^* E` with `E Ω = λ₀ 𝟙`. So `𝟙 ⊗ Ω = A_W x` with `x = λ₀⁻¹ A_W^* (𝟙 ⊗ Ω)`. The readout of `W` carries
`𝟙 ⊗ Ω` to the product `U` of the realised units; hence for the range `X` of `ι ι^*` with realisation
`ρ_X = ρ_W ι^♮`, `ρ_X^* U = ν u` for the lift `u` of `ι^* 𝟙`, and `ρ_X u = E U` with `E = ν⁻¹ ρ_X ρ_X^*`.

* `adjoint_intertwine_adjLeft`: a map carrying a left action to `l(η) ⊗ 1` carries them back by its adjoint.
* `hostSandwich_onesBeside`, `capEv_gram_capVec`, `liftEncoding_ones_range`: `S_host (𝟙 ⊗ Ω) = λ₀ (𝟙 ⊗ Ω)` and
  `A_W x = 𝟙 ⊗ Ω`.
* `range_unitRealisation_of_range`: `ρ_X u = E U`.
* `realisation_range_of`: Lemma 15.46 for the range (`realisation_range_statement`) from these and the
  realisability of `ν⁻¹ ρ_X ρ_X^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **A map carrying the left action of a bimodule to the left multiplication carries them back by its adjoint**:
`ρ l(η) = l_T(η) ρ` for every `η` gives `ρ^* l_T(η) = l(η) ρ^*`. -/
theorem adjoint_intertwine_adjLeft {L Tt : Type} [Fintype L] [DecidableEq L] [Fintype Tt] [DecidableEq Tt]
    (B : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L)
    (ρ : Matrix (G × Tt) L ℂ) (h : ∀ η, ρ * B.l η = adjLeft (Y := Tt) (shoreFamily M) sort η * ρ) (η : G → ℂ) :
    ρᴴ * adjLeft (Y := Tt) (shoreFamily M) sort η = B.l η * ρᴴ := by
  obtain ⟨η', h'⟩ := listLeft_star (shoreFamily M) sort η
  have h'' : (listLeft (shoreFamily M) sort η')ᴴ = listLeft (shoreFamily M) sort η := by
    rw [← h', Matrix.conjTranspose_conjTranspose]
  have k := congrArg Matrix.conjTranspose (h η')
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, B.l_adj η' η h'',
    adjLeft_respects (Y := Tt) sort η' η h''] at k
  exact k.symm

variable (M sort pc) in
/-- The host concatenation cut by the place, `ε^* E ε`, on `M ⊗ H`. -/
abbrev hostCut : Matrix (Gm × Gh) (Gm × Gh) ℂ :=
  (strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ *
    returning (shoreKindCharts M) sort pc (padded []) *
      strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl

variable (d sort) in
/-- **The insertion of `𝟙` beside an index**: `(h, w, m) ↦ (h, m)`, as the matrix of `a ↦ 𝟙 ⊗ a`. -/
def onesBeside (Ww : Type) : Matrix (Gh × (Ww × Gm)) (Gh × (stringWire d [] × Gm)) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 ∧ a.2.2 = b.2.2 then 1 else 0

/-- **The host sandwich of a passage fixing `𝟙`**: if `∑_w D((a, w'), (w, b)) = (ε^* E ε)(a, b)` for every `w'`,
then `S_D (𝟙 ⊗ ·) = 𝟙 ⊗ S_∅`. -/
theorem hostSandwich_onesBeside {Ww : Type} [Fintype Ww] [DecidableEq Ww]
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (Dm : Matrix ((Gm × Gh) × Ww) (Ww × (Gm × Gh)) ℂ)
    (hrow : ∀ (a : Gm × Gh) (w' : Ww) (b : Gm × Gh), ∑ w, Dm (a, w') (w, b) = hostCut M sort pc a b) :
    hostSandwich (M := M) (pc := pc) Dm * onesBeside d sort Ww =
      onesBeside d sort Ww * hostSandwich (M := M) (pc := pc) (liftHostPass (M := M) (sort := sort)
        (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [])) := by
  let _ : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  ext o ⟨h, u, m⟩
  have hl : (hostSandwich (M := M) (pc := pc) Dm * onesBeside d sort Ww) o (h, u, m) =
      ∑ w, hostSandwich (M := M) (pc := pc) Dm o (h, w, m) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single h]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m]
      · exact Finset.sum_congr rfl fun w _ => by simp [onesBeside]
      · intro m' _ hm'; exact Finset.sum_eq_zero fun w _ => by simp [onesBeside, hm']
      · simp
    · intro h' _ hh'; exact Finset.sum_eq_zero fun x _ => by simp [onesBeside, hh']
    · simp
  have hr : (onesBeside d sort Ww * hostSandwich (M := M) (pc := pc) (liftHostPass (M := M) (sort := sort)
        (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T []))) o (h, u, m) =
      hostSandwich (M := M) (pc := pc) (liftHostPass (M := M) (sort := sort)
        (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [])) (o.1, u, o.2.2)
        (h, u, m) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (o.1, u, o.2.2)]
    · simp [onesBeside]
    · rintro ⟨h', u', m'⟩ _ hne
      have : ¬ (o.1 = h' ∧ o.2.2 = m') := fun ⟨e1, e2⟩ => hne (by rw [← e1, ← e2, Subsingleton.elim u' u])
      simp [onesBeside, this]
    · simp
  rw [hl, hr]
  simp only [hostSandwich, Matrix.of_apply]
  rw [sum_three_out]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun m'' _ => ?_
  rw [← Finset.mul_sum, hrow, liftHostPass_nil_apply (FP := FP)]

/-- **`E^* E Ω = λ₀ Ω`** on `H ⊗ ∅ ⊗ M`, when `E E^* = λ₀`. -/
theorem capEv_gram_capVec (lam : ℂ)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) :
    ((capEv (M := M) (d := d) (pc := pc))ᴴ * capEv (M := M) (d := d) (pc := pc)) *ᵥ
        (fun a : Gh × (stringWire d [] × Gm) => capVec M sort pc (a.1, a.2.2)) =
      lam • fun a => capVec M sort pc (a.1, a.2.2) := by
  let _ : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  have h1 : capEv (M := M) (d := d) (pc := pc) *ᵥ
      (fun a : Gh × (stringWire d [] × Gm) => capVec M sort pc (a.1, a.2.2)) = fun _ => lam := by
    funext g
    have e := congrFun (congrArg (fun A => A *ᵥ (shoreFamily M).frameUnit sort) hgram) g
    simp only [← Matrix.mulVec_mulVec] at e
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at e
    simp only [Pi.smul_apply, smul_eq_mul, CodeFamily.frameUnit, mul_one] at e
    rw [← e]
    simp only [capEv, capVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  rw [← Matrix.mulVec_mulVec, h1]
  funext a
  simp only [capVec, Matrix.mulVec, dotProduct, capEv, Matrix.conjTranspose_apply, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, CodeFamily.frameUnit, mul_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The encoding of a lift at a place whose host passage fixes `𝟙` reaches `𝟙 ⊗ Ω`**: `A x = 𝟙 ⊗ Ω` for
`x = λ₀⁻¹ A^* (𝟙 ⊗ Ω)`. -/
theorem liftEncoding_ones_range (hpc : IsPlace M sort pc)
    (FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T))
    {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hrow : ∀ (a : Gm × Gh) (w' : Xo) (b : Gm × Gh),
      ∑ w, liftHostPass (M := M) (sort := sort) cX (a, w') (w, b) = hostCut M sort pc a b) :
    ∃ x : Y.Λ.L → ℂ, liftEncoding Y *ᵥ x = fun a => capVec M sort pc (a.1, a.2.2) := by
  let _ : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  obtain ⟨hP, -, -, -, hgram⟩ := isPlace_legs hpc
  obtain ⟨-, -, -, -, hPh, -⟩ := isPlace_letterFacts M sort pc hpc
  have hm : (legSize M : ℂ) ≠ 0 := shore_size_ne_zero M
  set z : Gh × (Xo × Gm) → ℂ := fun a => capVec M sort pc (a.1, a.2.2) with hz
  set z0 : Gh × (stringWire d [] × Gm) → ℂ := fun a => capVec M sort pc (a.1, a.2.2) with hz0
  have hzz : z = onesBeside d sort Xo *ᵥ z0 := by
    funext ⟨h, w, m⟩
    simp only [Matrix.mulVec, dotProduct, onesBeside, Matrix.of_apply]
    rw [Fintype.sum_eq_single ((h, (show stringWire d [] from ()), m) : Gh × (stringWire d [] × Gm))]
    · simp [hz, hz0]
    · rintro ⟨h', u', m'⟩ hne
      have : ¬ (h = h' ∧ m = m') := fun ⟨e1, e2⟩ => hne (by rw [← e1, ← e2, Subsingleton.elim u' ()])
      simp [this]
  have hS : hostSandwich (M := M) (pc := pc) (liftHostPass (M := M) (sort := sort) cX) *ᵥ z =
      (legSize M : ℂ) • z := by
    rw [hzz, Matrix.mulVec_mulVec, hostSandwich_onesBeside (FP := FP) _ hrow, ← Matrix.mulVec_mulVec,
      hostSandwich_nil (FP := FP) hpc, capEv_gram_capVec _ hgram, Matrix.mulVec_smul]
  have hAA : liftEncoding Y * (liftEncoding Y)ᴴ =
      hostSandwich (M := M) (pc := pc) (liftHostPass (M := M) (sort := sort) cX) := by
    rw [hostSandwich_liftHostPass Y hP, liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita]
  refine ⟨((legSize M : ℂ))⁻¹ • ((liftEncoding Y)ᴴ *ᵥ z), ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAA, hS, smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- **The realisation of a range carries the lift of `ι^* 𝟙` to `E U`**, when `𝟙 ⊗ Ω` lies in the range of the
encoding of the string and the readout carries it to `U 𝟙`: then `ρ_X^* U = ν u`. -/
theorem range_unitRealisation_of_range (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (J : Readout M d sort) {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) (Yw : LiftedString (FP := FP) X.word)
    (il : Matrix Yw.Λ.L Y.Λ.L ℂ) (hil : IsLiftOf Y Yw X.incl il) (ν : ℝ)
    (hW : IsRealisation Yw (wordLen X.word) (realOfString J Yw) ν)
    (x : Yw.Λ.L → ℂ) (hx : liftEncoding Yw *ᵥ x = fun a => capVec M sort pc (a.1, a.2.2))
    (hJ : J X.word *ᵥ (fun a => capVec M sort pc (a.1, a.2.2)) =
      realUnitPow M sort pc (wordLen X.word) *ᵥ (shoreFamily M).frameUnit sort) :
    ∀ u, IsLiftedVector Y (X.inclᴴ *ᵥ fun _ => 1) u →
      ∃ c : ℝ, 0 < c ∧ realOf J Y * u =
        (c : ℂ) • ((((ν : ℂ)⁻¹) • (realOf J Y * (realOf J Y)ᴴ)) * realUnitPow M sort pc (wordLen X.word)) := by
  intro u hu
  obtain ⟨hP, -, -, -, hgram⟩ := isPlace_legs hpc
  obtain ⟨-, -, -, -, hPh, -⟩ := isPlace_letterFacts M sort pc hpc
  have hm : (legSize M : ℂ) ≠ 0 := shore_size_ne_zero M
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW.1.ne'
  have hρeq : realOf J Y = realOfString J Yw * il := realOf_eq_realOfString_mul hpc J Y Yw il hil
  have hρl : ∀ η, realOf J Y * Y.Λ.bim.l η = adjLeft (shoreFamily M) sort η * realOf J Y := by
    intro η
    rw [hρeq, Matrix.mul_assoc, (hil.1 η).1, ← Matrix.mul_assoc, (hW.2.2.1 η).1, Matrix.mul_assoc]
  -- the encoding of the range carries `ι^{♮*} x` to `ι^* 𝟙 ⊗ Ω`
  have hAil : liftEncoding Y * ilᴴ =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ (X.inclᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ))) * liftEncoding Yw :=
    liftEncoding_mul_lift_of Yw Y X.inclᴴ ilᴴ (by simpa only [Matrix.conjTranspose_conjTranspose] using hil)
  have hAu : liftEncoding Y *ᵥ (u *ᵥ (shoreFamily M).frameUnit sort) = liftEncoding Y *ᵥ (ilᴴ *ᵥ x) := by
    rw [liftEncoding_liftedVector Y hP hPh _ u hu, Matrix.mulVec_mulVec, hAil, ← Matrix.mulVec_mulVec, hx]
    funext ⟨h, ξ, m⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.conjTranspose_apply,
      mul_one, Finset.sum_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hgA := liftEncoding_gram Y (legSize M) hgram hP
  have hux : u *ᵥ (shoreFamily M).frameUnit sort = ilᴴ *ᵥ x := by
    have k := congrArg (fun t => (liftEncoding Y)ᴴ *ᵥ t) hAu
    simp only [Matrix.mulVec_mulVec] at k
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hgA, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.one_mul, Matrix.smul_mulVec, Matrix.smul_mulVec] at k
    exact smul_right_injective _ hm k
  -- `ρ^* U = ν u`
  have hkey : (realOf J Y)ᴴ * realUnitPow M sort pc (wordLen X.word) = (ν : ℂ) • u := by
    refine eq_of_listLeft_ones Y.Λ.bim.l _ _ (fun η => ?_) (fun η => ?_) ?_
    · rw [Matrix.mul_assoc, realUnitPow_listLeft pc _ η, ← Matrix.mul_assoc,
        adjoint_intertwine_adjLeft Y.Λ.bim (realOf J Y) hρl η, Matrix.mul_assoc]
    · rw [Matrix.smul_mul, Matrix.mul_smul, (hu.1 η).1]
    · rw [← Matrix.mulVec_mulVec, ← hJ, Matrix.smul_mulVec, hux, ← hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hρeq, Matrix.conjTranspose_mul]
      unfold realOfString at hW ⊢
      rw [show ilᴴ * (J X.word * liftEncoding Yw)ᴴ * J X.word * liftEncoding Yw =
          ilᴴ * ((J X.word * liftEncoding Yw)ᴴ * (J X.word * liftEncoding Yw)) by simp only [Matrix.mul_assoc],
        hW.2.1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
  refine ⟨1, one_pos, ?_⟩
  rw [Complex.ofReal_one, one_smul, Matrix.smul_mul, Matrix.mul_assoc, hkey, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hν, one_smul]

variable (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)

/-- **Lemma 15.46 for the range of a projection on a string, from the realisability of its range projection**, the
vector `𝟙 ⊗ Ω` in the range of the encoding of the string, and the readout carrying it to `U 𝟙`. -/
theorem realisation_range_of {X : GradeZeroRange M d sort pc (fun T => FPc (padded T))} (Y : Lifted X)
    (Yw : LiftedString (FP := fun T => FPc (padded T)) X.word) (il : Matrix Yw.Λ.L Y.Λ.L ℂ) (J : Readout M d sort)
    (ν : List FineLetter → ℝ)
    (hre : IsPlace M sort pc → IsLiftOf Y Yw X.incl il →
      (shoreKindCharts M).Realisable sort (realPow (wordLen X.word)) (realPow (wordLen X.word))
        ((((ν X.word : ℝ) : ℂ)⁻¹) • (realOf J Y * (realOf J Y)ᴴ)))
    (hx : IsPlace M sort pc → ∃ x : Yw.Λ.L → ℂ, liftEncoding Yw *ᵥ x = fun a => capVec M sort pc (a.1, a.2.2))
    (hJ : IsPlace M sort pc → J X.word *ᵥ (fun a => capVec M sort pc (a.1, a.2.2)) =
      realUnitPow M sort pc (wordLen X.word) *ᵥ (shoreFamily M).frameUnit sort) :
    realisation_range_statement FPc Y Yw il J ν := by
  intro hpc hJR hil
  obtain ⟨⟨hreal, -⟩, -⟩ := hJR
  obtain ⟨hW, hWu⟩ := hreal X.word Yw
  obtain ⟨x, hx'⟩ := hx hpc
  exact ⟨realOf_eq_realOfString_mul hpc J Y Yw il hil,
    ⟨range_isRealisation hpc J Y Yw il hil (ν X.word) hW (hre hpc hil),
      range_unitRealisation_of_range hpc J Y Yw il hil (ν X.word) hW x hx' (hJ hpc)⟩,
    fun hone => range_unit_of_mem hpc J Y Yw il hil hWu hone⟩

end Generic

end SymPlGH.Paper.Section15Steps
