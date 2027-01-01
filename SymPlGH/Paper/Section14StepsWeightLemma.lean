module

public import SymPlGH.Paper.Section14StepsWeightIsometry
public import SymPlGH.Paper.Section14StepsCompression

@[expose] public section

attribute [local simp] Function.swap

/-!
# Every weight is read off a displacement wire (Section 14.6, Lemma 14.18, the matrix content)

Let `f` be a nonzero weight of the right side, `a, b` odd, `A = C^{∘a}`, `B = C^{∘b}` Hadamard. Given the
normal form of the channel of the weight (its least-expectation hypotheses), one rank `m` of its minimal
projections `E'_k`, and the parts of the weight (`E'_0` the sum of the averaging projections of sets of `r_f`
colours, `r_f` the number of the `E'_k`), and the normal form of the conjugate channel:

* `weight_lemma` (**Lemma 14.18**, the identities): there are the projection `P_Y` onto a space `𝕐_f ∋ f`,
  commuting with every `P^{(a,b)}_{zx}`; a displacement wire `𝕄̂_f` of the left side; and a map `J` with
  `J^*J = P_Y` (an isometry of `𝕐_f` into `𝕄̂_f`), such that (14.Jleft)
  `P_{zx}[𝕄̂_f] J = J P_Y P^{(a,b)}_{zx} P_Y`, and, for the passage of the right colour through `𝕄̂_f` formed
  with the exponents `a, b`, the vector `J(P_Y e_y)` is matched at `y`. Moreover `P_Y` is `(m n_f)⁻¹` times the
  Gram matrix of the family `(V_y)` and `J e_y = (m n_f)^{-1/2} conj V_y`: the forms in which their
  realisability is read.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWeight

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsCommutant SymPlGH.Paper.StepsBaseVector SymPlGH.Paper.StepsOtherPassage
  SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsOtherColour
open scoped ComplexConjugate ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r]

local notation "nn" => (Fintype.card ι : ℂ)

theorem isHadamard_map_conj {A : Matrix ι ι ℂ} (hA : A.IsHadamard) : (A.map conj).IsHadamard := by
  have : A.map conj = (Aᴴ)ᵀ := by ext; simp
  rw [this]; exact hA.conjTranspose.transpose

theorem Vm_map_conj (A B : Matrix ι ι ℂ) (f : ι → ℂ) (y : ι) :
    Vm (A.map conj) (B.map conj) (fun y => conj (f y)) y = (Vm A B f y).map conj := by
  ext x z
  simp [Vm_apply, Tm_apply, map_sum, map_mul]

theorem span_WE_eq {S : SideAlgebra ι r d} [Nonempty ι] (N : DisplacementWire S) :
    Submodule.span ℂ (Set.range fun g => N.W * S.E g) = Submodule.span ℂ (Set.range (basis N)) := by
  obtain ⟨x⟩ := ‹Nonempty ι›
  have hs := sqd_ne_zero S x
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨g, rfl⟩
    have : N.W * S.E g = sqd d • basis N g := by rw [basis, smul_smul, mul_inv_cancel₀ hs, one_smul]
    show N.W * S.E g ∈ _
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨g, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

theorem trace_Pab {C : Matrix ι ι ℂ} {a b : ℤ} (hA : (pw C a).IsHadamard) (hB : (pw C b).IsHadamard)
    (z x : ι) : trace (SymPlGH.Paper.StepsSquareRange.Pab C a b z x) = 1 := by
  simp only [SymPlGH.Paper.StepsSquareRange.Pab, SymPlGH.Paper.StepsSquareRange.rankOne, trace_smul,
    trace_vecMulVec, smul_eq_mul]
  have : ∀ y, SymPlGH.Paper.StepsSquareRange.rho C a b x z y *
      star (SymPlGH.Paper.StepsSquareRange.rho C a b x z y) = 1 := fun y => by
    simp only [SymPlGH.Paper.StepsSquareRange.rho]
    have h1 := had_abs hA x y
    have h2 := had_abs hB z y
    simp only [star_mul', star_star]
    rw [show star (pw C b z y) = conj (pw C b z y) from rfl, show star (pw C a x y) = conj (pw C a x y) from rfl]
    linear_combination (conj (pw C b z y) * pw C b z y) * h1 + h2
  simp only [dotProduct, Pi.star_apply, this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (card_ne_zero_of_had (ι := ι) x)

/-- **Lemma 14.18** (the identities of a weight read off a displacement wire). -/
theorem weight_lemma [Nonempty ι] {C : Matrix ι ι ℂ} {a b : ℤ} (hA : (pw C a).IsHadamard)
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
    (hkap : ∀ N : DisplacementWire S, ∀ yh y g,
      kap C a b yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) :
    ∃ (PYm : Matrix ι ι ℂ) (N : DisplacementWire S) (J : Matrix (Fin r) ι ℂ),
      PYmᴴ = PYm ∧ PYm * PYm = PYm ∧ PYm *ᵥ f = f ∧
      (∀ z x, PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x =
        SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm) ∧
      Jᴴ * J = PYm ∧
      (∀ z x, StepsDisplacement.pass N z x * J = J * (PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm)) ∧
      (∀ y, Matched (compression N C a b) (J *ᵥ (PYm *ᵥ Pi.single y 1)) y) ∧
      (∀ y y', trace ((Vm (pw C a) (pw C b) f y')ᴴ * Vm (pw C a) (pw C b) f y) = (m : ℂ) * nf f * PYm y y') ∧
      (∀ y, elt N (fun g => J g y) = jn f m • (Vm (pw C a) (pw C b) f y).map conj) := by
  classical
  set Bs := {X | psi (weightFamily (pw C a) (pw C b) f) X = X} with hBs
  -- the displacement wire of the weight and the coefficients
  obtain ⟨M, hform, -⟩ := exists_weight_displacementWire S hA hB hf finite hleast hleastE
  obtain ⟨w, hrep, horth, h0⟩ := exists_weight_coeffs S hA hB hf Bs M.unitary M.fixOne hform
  have gram := trace_Vm_Vm S Bs M.unitary hrank hrep hf
  -- the conjugate wire
  have hf' : (fun y => conj (f y)) ≠ 0 := fun h => hf (funext fun y => by
    have := congrFun h y; simpa using this)
  obtain ⟨N, -, hmemN⟩ := exists_weight_displacementWire S (isHadamard_map_conj hA) (isHadamard_map_conj hB)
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
    fun y => ?_, gram, fun y => isoJ_col hmem y⟩
  -- the matched vectors
  intro yh
  have e1 : J *ᵥ (PYm *ᵥ Pi.single y 1) = fun g => J g y := by
    rw [mulVec_mulVec, hJP]; funext g; simp [mulVec, dotProduct, Pi.single_apply]
  rw [e1]
  have key : elt N (compression N C a b yh y *ᵥ fun g => J g y) =
      elt N (if yh = y then (fun g => J g y) else 0) := by
    rw [← exists_compression N (hkap N), isoJ_col hmem, SymPlGH.Paper.StepsDisplacementRuns.kap_smul,
      kap_conjVm hA hB]
    split_ifs
    · rw [isoJ_col hmem]
    · simp [elt]
  funext g
  have := congrArg (tf (basis N g)) key
  rwa [tf_basis_elt, tf_basis_elt] at this

end SymPlGH.Paper.StepsWeight
