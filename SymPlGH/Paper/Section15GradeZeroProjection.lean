module

public import SymPlGH.Paper.Section15GradeZeroBentPasses

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.30: the part of grade zero of a string is an orthogonal projection

With the numbering adjoined, at a component of the fine opening, the numbered parts `Π_γ(X)` of total grade `γ` of a
string `X` of one side are orthogonal projections with pairwise products zero, cut by the projection of the
component: the parts of the first letter are such projections, they commute with the parts of the tail carried
across the letter (the step "a letter shifts the index"), and a dual letter has the parts of the letter at the
negative numbers. Compressed to the component the part of total grade zero is `1 ⊗ P_X` (Lemma 15.30), so `P_X` is an
orthogonal projection.

* `carryAcross_conjTranspose`, `liftY_conjTranspose`: carrying across a letter and lifting beside the tail respect
  adjoints.
* `CutParts`: orthogonal projections with pairwise products zero, cut by a projection `E`; `cutParts_cons`: the
  family `Σ_h C(N(σ γ h)) (Θ_h ⊗ 1)` of a word with a first letter has the property when the tail and the letter
  have it.
* `letterTheta_dual_cut`: on the component the parts of a dual letter are those of the letter at the negative number.
* `numParts_cutParts`: the numbered parts of every string of one side.
* `gradeZeroProj_side_herm`, `gradeZeroProj_side_idem`: **`P_X` is an orthogonal projection** for every string of
  one side and their duals.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Abstract

variable {K Z T : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]

theorem carryAcross_conjTranspose (Pn : Matrix (Z × K) (K × Z) ℂ) (A : Matrix (K × T) (K × T) ℂ) :
    (carryAcross Pn A)ᴴ = carryAcross Pn Aᴴ := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  rw [Matrix.conjTranspose_apply, carryAcross_apply, carryAcross_apply]
  simp only [star_sum, star_mul', star_star, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₃ _ => Finset.sum_congr rfl fun k₄ _ => ?_
  ring

theorem liftY_conjTranspose (M : Matrix (K × Z) (K × Z) ℂ) (Y : Matrix T T ℂ) :
    (liftY M Y)ᴴ = liftY Mᴴ Yᴴ := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  simp only [liftY, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']

theorem liftTail_conjTranspose (M : Matrix (K × Z) (K × Z) ℂ) :
    (liftTail M : Matrix (K × (Z × T)) (K × (Z × T)) ℂ)ᴴ = liftTail Mᴴ := by
  rw [liftY_conjTranspose, Matrix.conjTranspose_one]

theorem liftTail_mul (M N : Matrix (K × Z) (K × Z) ℂ) :
    (liftTail M : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) * liftTail N = liftTail (M * N) := by
  rw [liftY_mul, Matrix.mul_one]

/-- **A family of orthogonal projections with pairwise products zero, cut by `E`**: `E N_g N_g' = [g = g'] E N_g`
and `E N_g` is Hermitian, `E` commuting with every `N_g`. -/
structure CutParts {ι W : Type} [Fintype W] [DecidableEq W] [DecidableEq ι] (E : Matrix W W ℂ)
    (N : ι → Matrix W W ℂ) : Prop where
  comm : ∀ g, E * N g = N g * E
  orth : ∀ g g', E * (N g * N g') = if g = g' then E * N g else 0
  herm : ∀ g, (E * N g)ᴴ = E * N g

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The parts of a word with a first letter**: if the parts `N` of the tail are cut parts at `E₀`, the parts `Θ`
of the letter are cut parts at `E₁`, the letter carries `E₀` to `E₁ ⊗ 1`, and the carried parts of the tail commute
with those of the letter on `E₁ ⊗ 1`, then the parts `Σ_h C(N(σ γ h)) (Θ_h ⊗ 1)` are cut parts at `E₁ ⊗ 1`, for every
shift `σ` with `σ γ h = σ γ' h` only if `γ = γ'`. -/
theorem cutParts_cons {Pn : Matrix (Z × K) (K × Z) ℂ} (hco : Pn * Pnᴴ = 1) {E₀ : Matrix (K × T) (K × T) ℂ}
    {E₁ : Matrix (K × Z) (K × Z) ℂ} (hE₁ : E₁ * E₁ = E₁) {N : ι → Matrix (K × T) (K × T) ℂ}
    {Θ : ι → Matrix (K × Z) (K × Z) ℂ} (hN : CutParts E₀ N) (hΘ : CutParts E₁ Θ)
    (hCE : carryAcross Pn E₀ = liftTail E₁)
    (hcomm : ∀ g h, (liftTail E₁ : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) * (carryAcross Pn (N g) * liftTail (Θ h)) =
      liftTail E₁ * (liftTail (Θ h) * carryAcross Pn (N g)))
    (σ : ι → ι → ι) (hσ : ∀ γ γ' h, σ γ h = σ γ' h ↔ γ = γ') :
    CutParts (liftTail E₁ : Matrix (K × (Z × T)) (K × (Z × T)) ℂ)
      (fun γ => ∑ h, carryAcross Pn (N (σ γ h)) * liftTail (Θ h)) := by
  set E' : Matrix (K × (Z × T)) (K × (Z × T)) ℂ := liftTail E₁ with hE'
  have EC : ∀ X, E' * carryAcross Pn X = carryAcross Pn (E₀ * X) := fun X => by
    rw [← hCE, carryAcross_mul hco]
  have CE : ∀ X, carryAcross Pn X * E' = carryAcross Pn (X * E₀) := fun X => by
    rw [← hCE, carryAcross_mul hco]
  have EL : ∀ Y, E' * (liftTail Y : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) = liftTail (E₁ * Y) := fun Y => by
    rw [hE', liftTail_mul]
  have LE : ∀ Y, (liftTail Y : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) * E' = liftTail (Y * E₁) := fun Y => by
    rw [hE', liftTail_mul]
  have EE : E' * E' = E' := by rw [hE', liftTail_mul, hE₁]
  have ECN : ∀ g, E' * carryAcross Pn (N g) = carryAcross Pn (N g) * E' := fun g => by
    rw [EC, CE, hN.comm]
  have ELΘ : ∀ h, E' * (liftTail (Θ h) : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) = liftTail (Θ h) * E' := fun h => by
    rw [EL, LE, hΘ.comm]
  have ECN' : ∀ g (M : Matrix (K × (Z × T)) (K × (Z × T)) ℂ),
      E' * (carryAcross Pn (N g) * M) = carryAcross Pn (N g) * (E' * M) := fun g M => by
    rw [← Matrix.mul_assoc, ECN, Matrix.mul_assoc]
  have ELΘ' : ∀ h (M : Matrix (K × (Z × T)) (K × (Z × T)) ℂ),
      E' * (liftTail (Θ h) * M) = liftTail (Θ h) * (E' * M) := fun h M => by
    rw [← Matrix.mul_assoc, ELΘ, Matrix.mul_assoc]
  have EE' : ∀ M : Matrix (K × (Z × T)) (K × (Z × T)) ℂ, E' * (E' * M) = E' * M := fun M => by
    rw [← Matrix.mul_assoc, EE]
  have hcomm' : ∀ g h (M : Matrix (K × (Z × T)) (K × (Z × T)) ℂ),
      E' * (carryAcross Pn (N g) * (liftTail (Θ h) * M)) = E' * (liftTail (Θ h) * (carryAcross Pn (N g) * M)) := by
    intro g h M
    have := congrArg (· * M) (hcomm g h)
    simp only [Matrix.mul_assoc] at this
    exact this
  -- a term cut by `E'` is the product of the cut factors
  have cut : ∀ (X : Matrix (K × T) (K × T) ℂ) (Y : Matrix (K × Z) (K × Z) ℂ), E₀ * X = X * E₀ →
      E' * (carryAcross Pn X * liftTail Y) = carryAcross Pn (E₀ * X) * liftTail (E₁ * Y) := by
    intro X Y hX
    have hc : ∀ M : Matrix (K × (Z × T)) (K × (Z × T)) ℂ,
        E' * (carryAcross Pn X * M) = carryAcross Pn X * (E' * M) := fun M => by
      rw [← Matrix.mul_assoc, EC, hX, ← CE, Matrix.mul_assoc]
    rw [← EC, ← EL, Matrix.mul_assoc, ← hc, EE']
  have hNN : ∀ a b, E₀ * (N a * N b) = N a * N b * E₀ := fun a b => by
    rw [← Matrix.mul_assoc, hN.comm, Matrix.mul_assoc, hN.comm, Matrix.mul_assoc]
  have L0 : (liftTail (0 : Matrix (K × Z) (K × Z) ℂ) : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) = 0 := by
    ext; simp [liftY]
  have term : ∀ (a b : ι) (h h' : ι),
      E' * (carryAcross Pn (N a) * liftTail (Θ h) * (carryAcross Pn (N b) * liftTail (Θ h'))) =
        if h = h' then (if a = b then E' * (carryAcross Pn (N a) * liftTail (Θ h)) else 0) else 0 := by
    intro a b h h'
    have e1 : E' * (carryAcross Pn (N a) * liftTail (Θ h) * (carryAcross Pn (N b) * liftTail (Θ h'))) =
        E' * (carryAcross Pn (N a * N b) * liftTail (Θ h * Θ h')) := by
      rw [carryAcross_mul hco, ← liftTail_mul]
      simp only [Matrix.mul_assoc]
      rw [ECN', ← hcomm', ← ECN']
    rw [e1, cut _ _ (hNN a b), hN.orth, hΘ.orth]
    by_cases hh : h = h'
    · by_cases hab : a = b
      · simp only [hab, hh, ↓reduceIte]
        rw [cut _ _ (hN.comm b)]
      · simp only [hab, hh, ↓reduceIte, carryAcross_zero, Matrix.zero_mul]
    · simp only [hh, ↓reduceIte, L0, Matrix.mul_zero]
  refine ⟨fun γ => ?_, fun γ γ' => ?_, fun γ => ?_⟩
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Matrix.mul_assoc, ECN, Matrix.mul_assoc, ELΘ, Matrix.mul_assoc]
  · rw [Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.mul_sum, term, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hσ]
    by_cases hg : γ = γ'
    · simp [hg]
    · simp [hg]
  · rw [Matrix.mul_sum, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [cut _ _ (hN.comm _), Matrix.conjTranspose_mul, liftTail_conjTranspose, carryAcross_conjTranspose,
      hΘ.herm, hN.herm, ← cut _ _ (hN.comm _), ← EL, ← EC, Matrix.mul_assoc, ← ELΘ', EE', hcomm]


/-- **Cut parts from cut parts**: a family that agrees, cut by the projection `E`, with cut parts at the indices
`τ h`, `τ` injective, and commutes with `E`, is a family of cut parts. -/
theorem CutParts.of_cut_eq {ι' W : Type} [Fintype W] [DecidableEq W] [DecidableEq ι'] {E : Matrix W W ℂ}
    (hE : E * E = E) {M : ι' → Matrix W W ℂ} (hM : CutParts E M) {Θ : ι → Matrix W W ℂ} (τ : ι → ι')
    (hτ : ∀ h h', τ h = τ h' ↔ h = h') (hc : ∀ h, E * Θ h = Θ h * E) (he : ∀ h, E * Θ h = E * M (τ h)) :
    CutParts E Θ := by
  refine ⟨hc, fun h h' => ?_, fun h => by rw [he, hM.herm]⟩
  have e : E * (Θ h * Θ h') = (E * Θ h) * (E * Θ h') := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc E (Θ h) E, ← hc, ← Matrix.mul_assoc, hE]
  have e' : (E * M (τ h)) * (E * M (τ h')) = E * (M (τ h) * M (τ h')) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc E (M (τ h)) E, ← hM.comm, ← Matrix.mul_assoc, hE, Matrix.mul_assoc]
  rw [e, he, he, e', hM.orth]
  by_cases hh : h = h'
  · rw [if_pos ((hτ h h').mpr hh), if_pos hh]
  · rw [if_neg (fun h0 => hh ((hτ h h').mp h0)), if_neg hh]

end Abstract

section Cut

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d) (b : Bool)

/-- The projection of the component beside a letter. -/
abbrev cutP₁ : Matrix (Fin c.k × fineWire d b) (Fin c.k × fineWire d b) ℂ :=
  (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)

theorem cutP₁_idem : cutP₁ c b * cutP₁ c b = cutP₁ c b := by
  rw [← Matrix.mul_kronecker_mul, cutP_idem, Matrix.mul_one]

theorem cutPk_idem (L : List FineLetter) : cutPk c L * cutPk c L = cutPk c L := by
  rw [← Matrix.mul_kronecker_mul, cutP_idem, Matrix.mul_one]

theorem cutPk_herm (L : List FineLetter) : (cutPk c L)ᴴ = cutPk c L := by
  rw [Matrix.conjTranspose_kronecker, cutP_herm, Matrix.conjTranspose_one]

/-- The projection of the component, compressed: `V Vᴴ Γ(g, x) = V u(g, x) Vᴴ`. -/
theorem cutP_mul_cutΓ (g : CutNum c b) (x : Fin (fineCount d b)) :
    c.V * c.Vᴴ * cutΓ c b g x = c.V * cutU c b g x * c.Vᴴ := by
  calc c.V * c.Vᴴ * cutΓ c b g x = c.V * c.Vᴴ * (c.V * c.Vᴴ * cutΓ c b g x) := by
        rw [← Matrix.mul_assoc, cutP_idem]
    _ = c.V * (c.Vᴴ * cutΓ c b g x * c.V) * c.Vᴴ := by rw [cutΓ_comm]; simp only [Matrix.mul_assoc]
    _ = _ := rfl

theorem letterTheta_eq (du : Bool) (h : CutNum c b) :
    letterTheta c b du h = ∑ x : Fin (fineCount d b), cutΓ c b h x ⊗ₖ letterRead d (b, du) b x := rfl

/-- **The parts of the letter are cut parts**: `Θ_h = Σ_x Γ(h, x) ⊗ P_x`. -/
theorem cutParts_letter : CutParts (cutP₁ c b) (letterTheta c b false) := by
  have hR : ∀ x, letterRead d (b, false) b x = fineLabel d b x := fun x => by
    have e := letterRead_self d (b, false) x
    simpa using e
  have hP := fine_projection d b
  obtain ⟨-, -, -, -, herm, mul, -⟩ := hP
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · unfold letterTheta numLetter
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, cutΓ_comm, Matrix.one_mul, Matrix.mul_one]
  · have e : letterTheta c b false h * letterTheta c b false h' =
        if h = h' then letterTheta c b false h else 0 := by
      unfold letterTheta numLetter
      simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, hR, mul]
      have e2 : ∀ x x' : Fin (fineCount d b), (cutΓ c b h x * cutΓ c b h' x') ⊗ₖ
          (if x = x' then fineLabel d b x else 0) =
          if x = x' then (cutΓ c b h x * cutΓ c b h' x) ⊗ₖ fineLabel d b x else 0 := by
        intro x x'
        by_cases hx : x = x'
        · subst hx; simp
        · simp [hx]
      simp only [e2, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have e3 : ∀ x, cutΓ c b h x * cutΓ c b h' x = if h = h' then cutΓ c b h x else 0 :=
        fun x => slotIdem_mul c.R c.full b h h' x
      simp only [e3]
      by_cases hh : h = h'
      · simp [hh]
      · simp [hh]
    rw [e]
    split_ifs <;> simp
  · have hT : (letterTheta c b false h)ᴴ = letterTheta c b false h := by
      unfold letterTheta numLetter
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.conjTranspose_kronecker, cutΓ_herm, hR, (herm x).eq]
    have hc : cutP₁ c b * letterTheta c b false h = letterTheta c b false h * cutP₁ c b := by
      unfold letterTheta numLetter
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, cutΓ_comm, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.conjTranspose_mul, hT, Matrix.conjTranspose_kronecker, cutP_herm, Matrix.conjTranspose_one, ← hc]

/-- **On the component a dual letter has the parts of the letter at the negative number**:
`(V Vᴴ ⊗ 1) Θ^∨_h = (V Vᴴ ⊗ 1) Θ_{-h}`, the label `x` on a dual letter being read as `Σ_a ϑ(x, a, 0) P_a` and the
table turning the number `h` into `-h` (the antipode of the magic unitary). -/
theorem letterTheta_dual_cut (h : CutNum c b) :
    cutP₁ c b * letterTheta c b true h = cutP₁ c b * letterTheta c b false (-h) := by
  have hR : ∀ x, letterRead d (b, true) b x = dualHead d b x := fun x => by
    have e := letterRead_self d (b, true) x
    simpa using e
  have hR' : ∀ x, letterRead d (b, false) b x = fineLabel d b x := fun x => by
    have e := letterRead_self d (b, false) x
    simpa using e
  have anti : ∀ a, ∑ x, gradeTable d b x a (fineZero d b) • cutU c b h x = cutU c b (-h) a := fun a =>
    ((cutU_magic c b).antipode (fun a b' e => gradeTable d b a b' e) (fun α β e => cutU_fuse c b α β e)
      (cutU_zero c b) h a).symm
  have A : ∀ (g : CutNum c b) (R : Fin (fineCount d b) → Matrix (fineWire d b) (fineWire d b) ℂ),
      cutP₁ c b * ∑ x : Fin (fineCount d b), cutΓ c b g x ⊗ₖ R x =
        ∑ x : Fin (fineCount d b), (c.V * cutU c b g x * c.Vᴴ) ⊗ₖ R x := by
    intro g R
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, cutP_mul_cutΓ]
  rw [letterTheta_eq, letterTheta_eq, A, A]
  simp only [hR, hR']
  unfold dualHead
  simp only [← anti, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    sum_kronecker_left', sum_kronecker_right', Matrix.smul_kronecker, Matrix.kronecker_smul]
  exact Finset.sum_comm

theorem letterTheta_comm (du : Bool) (h : CutNum c b) :
    cutP₁ c b * letterTheta c b du h = letterTheta c b du h * cutP₁ c b := by
  rw [letterTheta_eq, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, cutΓ_comm, Matrix.one_mul, Matrix.mul_one]

/-- **The parts of a letter or of a dual letter are cut parts.** -/
theorem cutParts_letterTheta : ∀ du, CutParts (cutP₁ c b) (letterTheta c b du)
  | false => cutParts_letter c b
  | true => CutParts.of_cut_eq (cutP₁_idem c b) (cutParts_letter c b) (fun h => -h)
      (fun h h' => neg_inj) (letterTheta_comm c b true) (letterTheta_dual_cut c b)

/-- The letter carries the projection of the component beside the tail to the projection beside the letter. -/
theorem carry_cutPk (du : Bool) (δs : List Bool) :
    carryAcross (letterPn c b du) (cutPk c (sideString b δs)) = liftTail (cutP₁ c b) := by
  rw [cutPk, carryAcross_kron, (letterShiftAt_all c b du).passV]

/-- The carried parts of the tail commute with the parts of the letter on the component. -/
theorem carry_numParts_comm (du : Bool) (δs : List Bool) (g h : CutNum c b) :
    (liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × stringWire d (sideString b δs)))
        (Fin c.k × (fineWire d b × stringWire d (sideString b δs))) ℂ) *
      (carryAcross (letterPn c b du) (numParts c b δs g) * liftTail (letterTheta c b du h)) =
    liftTail (cutP₁ c b) * (liftTail (letterTheta c b du h) * carryAcross (letterPn c b du) (numParts c b δs g)) := by
  have H := letterShiftAt_all c b du
  have hu := letterPn_unitary c b du
  have hDV : ∀ (g : CutNum c b) (x : Fin (fineCount d b)),
      ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
        ((letterPn c b du)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b g x) * letterPn c b du) =
      ((letterPn c b du)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b g x) * letterPn c b du) *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) := fun g x =>
    conj_comm_of_pass _ _ _ hu.2 H.passV (cutGamma_comm c b g x)
  refine RightBlocksOn.carry_comm ?_
  refine RightBlocksOn.gradeSumM (cutΓ c b) hu.2 _ ?_ _ ?_ g
  · intro l _ h'
    unfold numLetter
    exact RightBlocksOn.sum _ fun x _ => RightBlocksOn.kron _ (H.comm h h' x) (hDV h' x)
  · intro g'
    split_ifs
    · exact RightBlocksOn.one hu.1
    · exact RightBlocksOn.zero

/-- **The numbered parts of every string of one side are cut parts** at the projection of the component. -/
theorem numParts_cutParts : ∀ δs : List Bool, CutParts (cutPk c (sideString b δs)) (numParts c b δs)
  | [] => by
    have e : ∀ γ, numParts c b [] γ = if γ = 0 then 1 else 0 := fun γ => rfl
    refine ⟨fun γ => ?_, fun γ γ' => ?_, fun γ => ?_⟩
    · rw [e]; split_ifs <;> simp
    · simp only [e]
      by_cases h1 : γ = 0 <;> by_cases h2 : γ' = 0
      · subst h1; subst h2; simp
      · subst h1; simp [h2, Ne.symm h2]
      · subst h2; simp [h1]
      · simp [h1, h2]
    · rw [e]; split_ifs
      · rw [Matrix.mul_one, cutPk_herm]
      · simp
  | du :: δs => by
    have key := cutParts_cons (letterPn_unitary c b du).2 (cutP₁_idem c b) (numParts_cutParts δs)
      (cutParts_letterTheta c b du) (carry_cutPk c b du δs) (carry_numParts_comm c b du δs)
      (fun γ h => if du then γ + h else γ - h) (fun γ γ' h => by cases du <;> simp)
    have e2 : numParts c b (du :: δs) = fun γ => ∑ h, carryAcross (letterPn c b du)
        (numParts c b δs (if du then γ + h else γ - h)) * liftTail (letterTheta c b du h) :=
      funext (numParts_cons c b du δs)
    have e1 : cutPk c (sideString b (du :: δs)) = liftTail (cutP₁ c b) := by
      rw [cutPk, cutP₁, liftTail_kron, Matrix.one_kronecker_one]
      rfl
    rw [e2, e1]
    exact key

end Cut

section Projection

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

theorem kron_one_cancel {n : ℕ} (hn : 0 < n) {Y : Type} {A B : Matrix Y Y ℂ}
    (h : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ A = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ B) : A = B := by
  ext x y
  have e := congrFun (congrFun h (⟨0, hn⟩, x)) (⟨0, hn⟩, y)
  simpa [Matrix.kroneckerMap_apply] using e

theorem compressY_conjTranspose {K r Y : Type} [Fintype K] [DecidableEq K] [Fintype r] [DecidableEq r] [Fintype Y]
    [DecidableEq Y] (W : Matrix K r ℂ) (M : Matrix (K × Y) (K × Y) ℂ) :
    (compressY W M)ᴴ = compressY W Mᴴ := by
  unfold compressY
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_assoc]

theorem compressY_cut_left {K r Y : Type} [Fintype K] [DecidableEq K] [Fintype r] [DecidableEq r] [Fintype Y]
    [DecidableEq Y] (W : Matrix K r ℂ) (hW : Wᴴ * W = 1) (M : Matrix (K × Y) (K × Y) ℂ) :
    compressY W (((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * M) = compressY W M := by
  unfold compressY
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.mul_one]

theorem compressY_cut_right {K r Y : Type} [Fintype K] [DecidableEq K] [Fintype r] [DecidableEq r] [Fintype Y]
    [DecidableEq Y] (W : Matrix K r ℂ) (hW : Wᴴ * W = 1) (M : Matrix (K × Y) (K × Y) ℂ) :
    compressY W (M * ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) = compressY W M := by
  unfold compressY
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_assoc W, hW, Matrix.mul_one, Matrix.mul_one]

/-- **`P_X` is Hermitian** for every string of one side and their duals (Lemma 15.30). -/
theorem gradeZeroProj_side_herm (b : Bool) (δs : List Bool) :
    (gradeZeroProj d (sideString b δs))ᴴ = gradeZeroProj d (sideString b δs) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have hN := numParts_cutParts c b δs
  have hc := numParts_compress c b δs
  refine kron_one_cancel (cut_r_pos c) ?_
  rw [← Matrix.conjTranspose_one, ← Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← hc,
    compressY_conjTranspose, ← compressY_cut_right c.V c.hV.iso, ← cutPk, ← cutPk_herm c,
    ← Matrix.conjTranspose_mul, hN.herm, compressY_cut_left c.V c.hV.iso]

/-- **`P_X` is idempotent** for every string of one side and their duals (Lemma 15.30). -/
theorem gradeZeroProj_side_idem (b : Bool) (δs : List Bool) :
    gradeZeroProj d (sideString b δs) * gradeZeroProj d (sideString b δs) = gradeZeroProj d (sideString b δs) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have hN := numParts_cutParts c b δs
  have hc := numParts_compress c b δs
  refine kron_one_cancel (cut_r_pos c) ?_
  rw [← Matrix.mul_one (1 : Matrix (Fin c.r) (Fin c.r) ℂ), Matrix.mul_kronecker_mul, Matrix.mul_one, ← hc,
    ← compressY_mul c.V c.hV.iso _ _ (hN.comm 0), ← compressY_cut_left c.V c.hV.iso, ← cutPk, hN.orth]
  simp only [↓reduceIte]
  rw [compressY_cut_left c.V c.hV.iso]

end Projection



end SymPlGH.Paper.Section15Steps
