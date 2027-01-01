module

public import SymPlGH.Paper.Section14StepsWeightLemma
public import SymPlGH.Paper.Section14StepsWeightWireFrame
public import SymPlGH.Paper.Section14StepsRealisableParts

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 14.18 at the datum (Section 14.6, Lemma 14.18)

* `weight_lemma_of_normal` : Lemma 14.18 with the passage of the other colour required only through the wires of
  the normal forms of the conjugate channel of the weight, the wires the proof uses.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWeightLemmaDatum

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsCommutant SymPlGH.Paper.StepsBaseVector SymPlGH.Paper.StepsOtherPassage
  SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsWeight
open scoped ComplexConjugate ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r]

local notation "nn" => (Fintype.card ι : ℂ)

/-- **Lemma 14.18** (the identities of a weight read off a displacement wire), with the passage of the other colour
required only through the wires of the normal forms of the conjugate channel. -/
theorem weight_lemma_of_normal [Nonempty ι] {C : Matrix ι ι ℂ} {a b : ℤ} (hA : (pw C a).IsHadamard)
    (hB : (pw C b).IsHadamard) (S : SideAlgebra ι r d) {f : ι → ℂ} (hf : f ≠ 0)
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi (weightFamily (pw C a) (pw C b) f)))
    (hleast : ∀ Y ∈ comm {X | psi (weightFamily (pw C a) (pw C b) f) X = X}, ∃ c, Y = comb S c)
    (hleastE : ∀ Y ∈ comm {X | psi (fun p => (compFamily S (weightFamily (pw C a) (pw C b) f) p)ᴴ) X = X},
      ∃ c, Y = comb S c)
    (m : ℕ) (hm : 0 < m)
    (hrank : ∀ k, trace (Ep S {X | psi (weightFamily (pw C a) (pw C b) f) X = X} k) = (m : ℂ))
    {Q : Type} [Fintype Q] [DecidableEq Q] (part : ι → Q)
    (hcard : ∀ q, (Finset.univ.filter fun x => part x = q).card =
      Fintype.card (Cls S {X | psi (weightFamily (pw C a) (pw C b) f) X = X}))
    (hE0 : ∀ x z, Ep S {X | psi (weightFamily (pw C a) (pw C b) f) X = X} (Quotient.mk _ 0) x z =
      if part x = part z then
        ((Fintype.card (Cls S {X | psi (weightFamily (pw C a) (pw C b) f) X = X}) : ℂ))⁻¹ else 0)
    (finite' : SymPlGH.Evaluation.Frames.FinitePowerRays
      (sopPsi (weightFamily ((pw C a).map conj) ((pw C b).map conj) (fun y => conj (f y)))))
    (hleast' : ∀ Y ∈ comm {X | psi (weightFamily ((pw C a).map conj) ((pw C b).map conj)
      (fun y => conj (f y))) X = X}, ∃ c, Y = comb S c)
    (hleastE' : ∀ Y ∈ comm {X | psi (fun p => (compFamily S (weightFamily ((pw C a).map conj)
      ((pw C b).map conj) (fun y => conj (f y))) p)ᴴ) X = X}, ∃ c, Y = comb S c)
    (hkap : ∀ N : DisplacementWire S, (∀ X, kraus (weightFamily ((pw C a).map conj) ((pw C b).map conj)
      (fun y => conj (f y))) X = ∑ k : Cls S {X | psi (weightFamily ((pw C a).map conj) ((pw C b).map conj)
        (fun y => conj (f y))) X = X}, N.W * Ep S {X | psi (weightFamily ((pw C a).map conj) ((pw C b).map conj)
          (fun y => conj (f y))) X = X} k * X * Ep S {X | psi (weightFamily ((pw C a).map conj)
            ((pw C b).map conj) (fun y => conj (f y))) X = X} k * N.Wᴴ) → ∀ yh y g,
      kap C a b yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) :
    ∃ (PYm : Matrix ι ι ℂ) (N : DisplacementWire S) (J : Matrix (Fin r) ι ℂ),
      PYmᴴ = PYm ∧ PYm * PYm = PYm ∧ PYm *ᵥ f = f ∧
      (∀ z x, PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x =
        SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm) ∧
      Jᴴ * J = PYm ∧
      (∀ z x, StepsDisplacement.pass N z x * J = J * (PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm)) ∧
      (∀ y, Matched (compression N C a b) (J *ᵥ (PYm *ᵥ Pi.single y 1)) y) ∧
      (∀ y y', trace ((Vm (pw C a) (pw C b) f y')ᴴ * Vm (pw C a) (pw C b) f y) = (m : ℂ) * nf f * PYm y y') ∧
      (∀ y, elt N (fun g => J g y) = jn f m • (Vm (pw C a) (pw C b) f y).map conj) ∧
      (∀ X, kraus (weightFamily ((pw C a).map conj) ((pw C b).map conj) (fun y => conj (f y))) X =
        ∑ k : Cls S {X | psi (weightFamily ((pw C a).map conj) ((pw C b).map conj) (fun y => conj (f y))) X = X},
          N.W * Ep S {X | psi (weightFamily ((pw C a).map conj) ((pw C b).map conj) (fun y => conj (f y))) X = X} k *
            X * Ep S {X | psi (weightFamily ((pw C a).map conj) ((pw C b).map conj) (fun y => conj (f y))) X = X} k *
              N.Wᴴ) := by
  classical
  set Bs := {X | psi (weightFamily (pw C a) (pw C b) f) X = X} with hBs
  -- the displacement wire of the weight and the coefficients
  obtain ⟨M, hform, -⟩ := exists_weight_displacementWire S hA hB hf finite hleast hleastE
  obtain ⟨w, hrep, horth, h0⟩ := exists_weight_coeffs S hA hB hf Bs M.unitary M.fixOne hform
  have gram := trace_Vm_Vm S Bs M.unitary hrank hrep hf
  -- the conjugate wire
  have hf' : (fun y => conj (f y)) ≠ 0 := fun h => hf (funext fun y => by
    have := congrFun h y; simpa using this)
  obtain ⟨N, hformN, hmemN⟩ := exists_weight_displacementWire S (isHadamard_map_conj hA) (isHadamard_map_conj hB)
    hf' finite' hleast' hleastE'
  have hmem : ∀ y, (Vm (pw C a) (pw C b) f y).map conj ∈ Submodule.span ℂ (Set.range (basis N)) := fun y => by
    rw [← Vm_map_conj, ← span_WE_eq N]; exact hmemN y
  set PYm := PY w f
  set J := isoJ C a b f N (m : ℝ)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hPH : PYmᴴ = PYm := PY_herm
  have hPI : PYm * PYm = PYm := PY_idem hf horth
  have hJ : Jᴴ * J = PYm := isoJ_adj_mul hmem hmr hf (by simpa using gram)
  -- the matrix of the criterion and the image parts
  set s := Fintype.card (Cls S Bs)
  have hs : 0 < s := Fintype.card_pos_iff.mpr ⟨Quotient.mk _ 0⟩
  have crit := critMat_eq S Bs (weightFamily (pw C a) (pw C b) f) (weightValues f) M.unitary M.fixOne hform
    (weightFamily_adj_mulVec_one hA hB)
  have WW : M.Wᴴ * M.W = 1 := mul_eq_one_comm.mp M.unitary
  have img := fun z => SymPlGH.Paper.StepsImageParts.imageParts s hs part hcard _ M.W hE0 WW M.fixOne
    (fun x z => by rw [← crit]; exact weight_critMat_nonneg hf x z) z
  have nm : (s : ℂ) * m = nn := rank_mul_card S Bs hrank
  -- `J^* P_{zx}[𝕄̂] J = [A(x, z) ≠ 0] P^{(a,b)}_{zx}`
  set D : ι → ι → Prop := fun z x => critMat (weightFamily (pw C a) (pw C b) f) (weightValues f) x z ≠ 0
  have hrel : ∀ z x, Jᴴ * StepsDisplacement.pass N z x * J =
      if D z x then SymPlGH.Paper.StepsSquareRange.Pab C a b z x else 0 := fun z x => by
    rw [isoJ_adj_pass hmem, jn_sq hmr hf]
    have cv := weight_critMat_apply (A := pw C a) (B := pw C b) hf x z
    have hT : conj (Tm (pw C a) (pw C b) f x z) * Tm (pw C a) (pw C b) f x z =
        (Complex.normSq (Tm (pw C a) (pw C b) f x z) : ℂ) := by rw [mul_comm, Complex.mul_conj]
    have hn : nn ≠ 0 := card_ne_zero_of_had (ι := ι) x
    have hnf : (nfR f : ℂ) ≠ 0 := by exact_mod_cast (nfR_pos f hf).ne'
    by_cases hD : D z x
    · rw [if_pos hD]
      have v := (img z).2 x (by rw [← crit]; exact hD)
      rw [← crit, cv] at v
      have hTs : (Complex.normSq (Tm (pw C a) (pw C b) f x z) : ℂ) = nfR f / (nn * s) := by
        have v' : ((nfR f)⁻¹ : ℂ) * nn * (Complex.normSq (Tm (pw C a) (pw C b) f x z) : ℂ) = (s : ℂ)⁻¹ := by
          rw [← v]; push_cast; ring
        have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
        field_simp at v' ⊢
        linear_combination v'
      rw [hT, hTs, nf_eq, ← nm]
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      rw [show ((m : ℝ) : ℂ) = (m : ℂ) from rfl]
      rw [← nm] at hn
      field_simp
      simp
    · rw [if_neg hD]
      have : critMat (weightFamily (pw C a) (pw C b) f) (weightValues f) x z = 0 := not_not.mp hD
      rw [cv, Complex.ofReal_eq_zero] at this
      have hTz : Complex.normSq (Tm (pw C a) (pw C b) f x z) = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · rcases mul_eq_zero.mp h with h' | h'
          · exact absurd h' (inv_ne_zero (nfR_pos f hf).ne')
          · exact absurd h' (by exact_mod_cast Fintype.card_ne_zero)
        · exact h
      rw [hT, hTz]; simp
  have hcount : ∀ z, (Finset.univ.filter (D z)).card = s := fun z => by
    have := (img z).1
    rw [← this]
    congr 1
    ext x; simp [D, crit]
  have htr : trace PYm = s := trace_PY hf horth
  have PA := SymPlGH.Paper.StepsSquareRange.Pab_passageArray hA hB
  have hLI : ∀ z x, SymPlGH.Paper.StepsSquareRange.Pab C a b z x * SymPlGH.Paper.StepsSquareRange.Pab C a b z x =
      SymPlGH.Paper.StepsSquareRange.Pab C a b z x := fun z x => by rw [PA.row, if_pos rfl]
  have hKH : ∀ z x, (StepsDisplacement.pass N z x)ᴴ = StepsDisplacement.pass N z x :=
    fun z x => SymPlGH.Paper.StepsOwnColour.pass_herm N z x
  have hKI := SymPlGH.Paper.StepsOwnColour.pass_idem N
  have hJP := SymPlGH.Paper.StepsCompression.J_mul_P hPH hPI hJ
  refine ⟨PYm, N, J, hPH, hPI, PY_mulVec_f hf horth _ h0,
    SymPlGH.Paper.StepsCompression.PY_comm hPH hPI hJ PA.herm hLI (trace_Pab hA hB) PA.rowSum hrel s hcount htr,
    hJ,
    SymPlGH.Paper.StepsCompression.pass_mul_J hPH hPI hJ PA.herm hLI (trace_Pab hA hB) PA.rowSum hKH hKI hrel s
      hcount htr,
    fun y => ?_, gram, fun y => isoJ_col hmem y, hformN⟩
  -- the matched vectors
  intro yh
  have e1 : J *ᵥ (PYm *ᵥ Pi.single y 1) = fun g => J g y := by
    rw [mulVec_mulVec, hJP]; funext g; simp [mulVec, dotProduct, Pi.single_apply]
  rw [e1]
  have key : elt N (compression N C a b yh y *ᵥ fun g => J g y) =
      elt N (if yh = y then (fun g => J g y) else 0) := by
    rw [← exists_compression N (hkap N hformN), isoJ_col hmem, SymPlGH.Paper.StepsDisplacementRuns.kap_smul,
      kap_conjVm hA hB]
    split_ifs
    · rw [isoJ_col hmem]
    · simp [elt]
  funext g
  have := congrArg (tf (basis N g)) key
  rwa [tf_basis_elt, tf_basis_elt] at this


section Datum

open SymPlGH.TwoSorted SymPlGH.Paper.StepsWeightChannel SymPlGH.Paper.StepsWeightWireKap

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "C" => blockMatrix D

theorem map_conj_pw (had : (blockMatrix D).IsHadamard) (a : ℤ) : (pw C a).map conj = pw C (-a) := by
  ext x y
  rw [Matrix.map_apply, StepsWeightRealisable.pw_neg D had a]
  rfl

/-- **Lemma 14.18 at the datum** (Lemma 14.18, the identities): for a weight `f ≠ 0` of the right side, a
product of right fields at the degree `a - b` whose conjugate is a product of right fields, and the algebra `𝒜`
of the left side with its least property for the channels read on the matrices: there are the projection `P_Y`
onto a space `𝕐_f ∋ f`, commuting with every `P^{(a,b)}_{zx}`; a displacement wire `𝕄̂_f` of the left side; and
a map `J` with `J^*J = P_Y`, such that (14.Jleft) `P_{zx}[𝕄̂_f] J = J P_Y P^{(a,b)}_{zx} P_Y`, and, for the
passage of the right colour through `𝕄̂_f` formed with the exponents `a, b`, the vector `J(P_Y e_y)` is matched
at `y`; and `J e_y` is a nonzero multiple of `conj V_y` in the basis of `𝕄̂_f`. -/
theorem weight_lemma_datum (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {period phasePeriod : ℕ} (periodPositive : 0 < period) (phasePositive : 0 < phasePeriod)
    (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1) (had : (blockMatrix D).IsHadamard)
    (finite : FiniteAt D (controlWire D lc).matricesWord) (finiteN : FiniteAt D (MarkedRectangularOperator.neutralChannelWord false))
    {a b : ℤ} (ha : a.natAbs.Coprime phasePeriod) (hb : b.natAbs.Coprime phasePeriod)
    (hA : (pw C a).IsHadamard) (hB : (pw C b).IsHadamard)
    {f : Fin q → ℂ} (hf : f ≠ 0) (marks conjMarks : List (Fin D.presentation.rightFields.length))
    (hfm : ∀ y, emb (gradedProductTable D.presentation.rightFields marks y) = f y)
    (hf' : ∀ y, emb (gradedProductTable D.presentation.rightFields conjMarks y) = star (f y))
    (grade : (((marks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.rightOrder))
    (grade' : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder))
    {A : SideAlgebra (Fin q) r d}
    (hleast : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
      IsMatrixChannel D (controlWire D lc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb A cf)
    (hE : IsChannel D (controlWire D lc) A.E) (hconj : ∀ g, ∃ h, (A.E g).map star = A.E h) :
    ∃ (PYm : Matrix (Fin q) (Fin q) ℂ) (N : DisplacementWire A) (J : Matrix (Fin r) (Fin q) ℂ),
      RealisableOnMatrices (controlWire D lc) (StepsDisplacementFrame.dispProj N) ∧
      PYmᴴ = PYm ∧ PYm * PYm = PYm ∧ PYm *ᵥ f = f ∧
      (∀ z x, PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x =
        SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm) ∧
      Jᴴ * J = PYm ∧
      (∀ z x, StepsDisplacement.pass N z x * J = J * (PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm)) ∧
      (∀ y, Matched (compression N C a b) (J *ᵥ (PYm *ᵥ Pi.single y 1)) y) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ y, elt N (fun g => J g y) = c • (Vm (pw C a) (pw C b) f y).map conj := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have hMC := isMatrixChannel_weightFamily D periodPositive torsion had leftDivides rightDivides lc rc hA hB hf
    conjMarks hf' grade'
  have hEM := IsChannel.toMatrix period periodPositive torsion hE
  obtain ⟨m, hm, hrank, Qt, _, _, part, hcard, hE0⟩ :=
    StepsFiveWire.channel_partsM D lc period periodPositive torsion finiteN A _ hMC (hleast _ _ hMC)
  have hfc : (fun y => conj (f y)) ≠ 0 := fun h => hf (funext fun y => by
    have := congrFun h y; simpa using this)
  have hAc : (pw C (-a)).IsHadamard := by rw [← map_conj_pw D had]; exact isHadamard_map_conj hA
  have hBc : (pw C (-b)).IsHadamard := by rw [← map_conj_pw D had]; exact isHadamard_map_conj hB
  have hMC' := isMatrixChannel_weightFamily D periodPositive torsion had leftDivides rightDivides lc rc hAc hBc hfc
    marks (fun y => by rw [hfm]; simp [Complex.star_def]) (by rw [grade]; congr 1; ring)
  rw [← map_conj_pw D had, ← map_conj_pw D had] at hMC'
  obtain ⟨PYm, N, J, h1, h2, h3, h4, h5, h6, h7, -, h9, hformN⟩ := weight_lemma_of_normal hA hB A hf
    (hMC.finitePowerRays_psi period periodPositive torsion finite) (hleast _ _ hMC)
    (hleast _ _ ((hMC.comp hEM).adj period periodPositive torsion)) m hm hrank part hcard hE0
    (hMC'.finitePowerRays_psi period periodPositive torsion finite) (hleast _ _ hMC')
    (hleast _ _ ((hMC'.comp hEM).adj period periodPositive torsion))
    (fun N hformN yh y g => by
      have hform' := hformN
      rw [map_conj_pw D had, map_conj_pw D had] at hform'
      exact kap_mem_weightWire D periodPositive torsion had positive lc rc phasePositive dvd leftDivides
        rightDivides phaseTorsion finite hAc hBc hfc marks (fun y => by rw [hfm]; simp [Complex.star_def])
        (by rw [grade]; congr 1; ring) hleast hE N _ hform' ha hb hA hB yh y g)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨M, hformM, -⟩ := exists_weight_displacementWire A hA hB hf
    (hMC.finitePowerRays_psi period periodPositive torsion finite) (hleast _ _ hMC)
    (hleast _ _ ((hMC.comp hEM).adj period periodPositive torsion))
  have proj : RealisableOnMatrices (controlWire D lc) (StepsDisplacementFrame.dispProj N) := by
    obtain ⟨L, _, _, _, K, H, c, hc, hS, hk⟩ := weightWire_stinespring D periodPositive torsion had leftDivides
      rightDivides lc rc hA hB conjMarks hf' grade' hE M _ hformM hf
    have hch := StepsWeightWireFrame.choi_conj_onMatrices D lc K H hS
    have e : (StepsChannelBridge.choi H).map star =
        star c • (StepsChannelBridge.choi (fun g => M.W * A.E g)).map star := by
      have hs := sop_smul_of_kraus c hk
      ext p p'
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, StepsDisplacementFrame.choi_eq_sop, hs,
        star_mul']
    rw [e] at hch
    have hconjFam : (weightFamily ((pw C a).map conj) ((pw C b).map conj) (fun y => conj (f y))) =
        fun y => (weightFamily (pw C a) (pw C b) f y).map star := by
      funext y
      have hsnf : snf (fun y => conj (f y)) = snf f := by
        simp only [snf, nfR]; congr 2
        exact Finset.sum_congr rfl fun y _ => Complex.normSq_conj _
      simp only [weightFamily, Vm_map_conj, hsnf]
      ext x z
      simp [Matrix.map_apply, Complex.star_def, conj_snf]
    have hformN' := hformN
    rw [hconjFam] at hformN'
    exact StepsWeightWireFrame.dispProj_of_choi_conj _ M N (star_ne_zero.mpr hc) hch
      (StepsWeightWireFrame.conj_basis_mem hconj _ M N _ _ hformM hformN')
  refine ⟨PYm, N, J, proj, h1, h2, h3, h4, h5, h6, h7, jn f (m : ℝ), ?_, h9⟩
  rw [jn, Complex.ofReal_ne_zero]
  exact inv_ne_zero (Real.sqrt_pos.mpr (mul_pos hm' (nfR_pos f hf))).ne'

end Datum

end SymPlGH.Paper.StepsWeightLemmaDatum
