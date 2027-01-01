module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedLetterSplit

/-!
# The readers of a letter are natural for a compressed half-passage (Lemmas 15.17 and 13.19)

Lemma 15.17 (the crossings of the new codes with the old codes; the readers of the letters
pass the new codes), Section 15 (the reader of a letter is the block of the passage of the
outer code through the letter at its copied point), Lemma 13.19.

Let `pA` be a half-passage at an opened word through a letter, natural for an outer code `o`: the passage of `o`
through the letter beside the opened word, `c₀` through the letter and `c` through the opened word, intertwined by `pA`.
Compress `pA` and `c` by an isometry `emb` whose range projection the blocks of `c` keep: the half-passage `T` and the
mixed passage `mix`. When the column of `mix` at a point `p₀` of `o` is literal, the reader `ρ_y` of the letter, the
block of `c₀` at the output `p₀`, is natural for `T` with the crossing `mix`ᴴ (`reader_of_hom`): the block of `T`
followed by `ρ_y` is the sum of the readers after the blocks of `T`, weighted by the blocks of `mix`ᴴ.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {Y O A H : Type} [Fintype Y] [DecidableEq Y] [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A]
  [Fintype H] [DecidableEq H]

/-- The blocks of a passage after a map of the passing coordinates beside the identity. -/
theorem passageBlock_kron_one_mul (R : Matrix Y Y ℂ) (T : Matrix (Y × H) (H × Y) ℂ) (b b' : H) :
    passageBlock ((R ⊗ₖ (1 : Matrix H H ℂ)) * T) b b' = R * passageBlock T b b' := by
  ext z₁ z₂
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- The blocks of a passage before a product map of the two factors. -/
theorem passageBlock_mul_kron (T : Matrix (Y × H) (H × Y) ℂ) (N : Matrix H H ℂ) (R : Matrix Y Y ℂ) (b b' : H) :
    passageBlock (T * (N ⊗ₖ R)) b b' = ∑ h, N h b' • (passageBlock T b h * R) := by
  ext z₁ z₂
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun z _ => by ring

/-- The blocks of a sum of passages are the sums of the blocks. -/
theorem passageBlock_sum {ι : Type} (t : Finset ι) (T : ι → Matrix (Y × H) (H × Y) ℂ) (b b' : H) :
    passageBlock (∑ i ∈ t, T i) b b' = ∑ i ∈ t, passageBlock (T i) b b' := by
  ext z₁ z₂
  simp only [passageBlock, Matrix.sum_apply]

/-- A sum beside a matrix is the sum of the products. -/
theorem sum_kron {ι : Type} (t : Finset ι) (A : ι → Matrix H H ℂ) (B : Matrix Y Y ℂ) :
    (∑ i ∈ t, A i) ⊗ₖ B = ∑ i ∈ t, A i ⊗ₖ B := by
  ext ⟨h₁, y₁⟩ ⟨h₂, y₂⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The blocks of a passage after a map of the passing object. -/
theorem passageBlock_mul_kron_one (T : Matrix (Y × H) (H × Y) ℂ) (N : Matrix H H ℂ) (b d : H) :
    passageBlock (T * (N ⊗ₖ (1 : Matrix Y Y ℂ))) b d = ∑ b', N b' d • passageBlock T b b' := by
  ext z₁ z₂
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The blocks of a passage after and before maps of the passed coordinates. -/
theorem passageBlock_kron_mul_kron (L : Matrix H A ℂ) (R : Matrix A H ℂ) (c : Matrix (A × O) (O × A) ℂ) (u v : O) :
    passageBlock ((L ⊗ₖ (1 : Matrix O O ℂ)) * c * ((1 : Matrix O O ℂ) ⊗ₖ R)) u v = L * passageBlock c u v * R := by
  ext h₁ h₂
  show ((L ⊗ₖ (1 : Matrix O O ℂ)) * c * ((1 : Matrix O O ℂ) ⊗ₖ R)) (h₁, u) (v, h₂) = (L * passageBlock c u v * R) h₁ h₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · simp only [kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single u]
    · simp [passageBlock]
    · intro x _ hx
      simp [Matrix.one_apply, Ne.symm hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    simp [kroneckerMap_apply, Matrix.one_apply, hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The blocks of a passage compressed in the passed coordinates are the compressed blocks. -/
theorem passageBlock_compressWord (emb : Matrix A H ℂ) (c : Matrix (A × O) (O × A) ℂ) (u v : O) :
    passageBlock ((emb ⊗ₖ (1 : Matrix O O ℂ))ᴴ * c * ((1 : Matrix O O ℂ) ⊗ₖ emb)) u v =
      embᴴ * passageBlock c u v * emb := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact passageBlock_kron_mul_kron _ _ _ _ _

/-- **A passage compressed by an isometry whose range its blocks keep is unitary**, on both sides. -/
theorem compressWord_unitary (emb : Matrix A H ℂ) (c : Matrix (A × O) (O × A) ℂ) (iso : embᴴ * emb = 1)
    (cU : c * cᴴ = 1) (cU' : cᴴ * c = 1)
    (hE : ∀ a b, passageBlock c a b * (emb * embᴴ) = (emb * embᴴ) * passageBlock c a b) :
    ((emb ⊗ₖ (1 : Matrix O O ℂ))ᴴ * c * ((1 : Matrix O O ℂ) ⊗ₖ emb)) *
        ((emb ⊗ₖ (1 : Matrix O O ℂ))ᴴ * c * ((1 : Matrix O O ℂ) ⊗ₖ emb))ᴴ = 1 ∧
      ((emb ⊗ₖ (1 : Matrix O O ℂ))ᴴ * c * ((1 : Matrix O O ℂ) ⊗ₖ emb))ᴴ *
        ((emb ⊗ₖ (1 : Matrix O O ℂ))ᴴ * c * ((1 : Matrix O O ℂ) ⊗ₖ emb)) = 1 := by
  have nat := (matrixCarrierNaturality_iff_block c c (emb * embᴴ)).mpr hE
  have hEh : (emb * embᴴ)ᴴ = emb * embᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have nat' : cᴴ * ((emb * embᴴ) ⊗ₖ (1 : Matrix O O ℂ)) = ((1 : Matrix O O ℂ) ⊗ₖ (emb * embᴴ)) * cᴴ := by
    have h := congrArg Matrix.conjTranspose nat
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hEh] at h
    exact h.symm
  have hEE : embᴴ * (emb * embᴴ) * emb = 1 := by
    rw [← Matrix.mul_assoc, iso, Matrix.one_mul, iso]
  have fZ : ((1 : Matrix O O ℂ) ⊗ₖ emb) * ((1 : Matrix O O ℂ) ⊗ₖ emb)ᴴ = (1 : Matrix O O ℂ) ⊗ₖ (emb * embᴴ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have fX : (emb ⊗ₖ (1 : Matrix O O ℂ))ᴴ * (emb ⊗ₖ (1 : Matrix O O ℂ)) = (embᴴ * emb) ⊗ₖ (1 : Matrix O O ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hX : (emb ⊗ₖ (1 : Matrix O O ℂ))ᴴ * ((emb * embᴴ) ⊗ₖ (1 : Matrix O O ℂ)) * (emb ⊗ₖ (1 : Matrix O O ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hEE, Matrix.one_kronecker_one]
  have hZ : ((1 : Matrix O O ℂ) ⊗ₖ emb)ᴴ * ((1 : Matrix O O ℂ) ⊗ₖ (emb * embᴴ)) * ((1 : Matrix O O ℂ) ⊗ₖ emb) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hEE, Matrix.one_kronecker_one]
  have hXX : (emb ⊗ₖ (1 : Matrix O O ℂ)) * (emb ⊗ₖ (1 : Matrix O O ℂ))ᴴ = (emb * embᴴ) ⊗ₖ (1 : Matrix O O ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  set X := (emb ⊗ₖ (1 : Matrix O O ℂ))ᴴ
  set Z := (1 : Matrix O O ℂ) ⊗ₖ emb
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc X * c * Z * (Zᴴ * (cᴴ * (emb ⊗ₖ (1 : Matrix O O ℂ))))
        = X * (c * (Z * Zᴴ)) * cᴴ * (emb ⊗ₖ (1 : Matrix O O ℂ)) := by simp only [Matrix.mul_assoc]
      _ = X * (((emb * embᴴ) ⊗ₖ (1 : Matrix O O ℂ)) * c) * cᴴ * (emb ⊗ₖ (1 : Matrix O O ℂ)) := by rw [fZ, nat]
      _ = X * ((emb * embᴴ) ⊗ₖ (1 : Matrix O O ℂ)) * (c * cᴴ) * (emb ⊗ₖ (1 : Matrix O O ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [cU, Matrix.mul_one, hX]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Zᴴ * (cᴴ * (emb ⊗ₖ (1 : Matrix O O ℂ))) * (X * c * Z)
        = Zᴴ * (cᴴ * ((emb ⊗ₖ (1 : Matrix O O ℂ)) * X)) * c * Z := by simp only [Matrix.mul_assoc]
      _ = Zᴴ * (((1 : Matrix O O ℂ) ⊗ₖ (emb * embᴴ)) * cᴴ) * c * Z := by
          rw [hXX, nat']
      _ = Zᴴ * ((1 : Matrix O O ℂ) ⊗ₖ (emb * embᴴ)) * (cᴴ * c) * Z := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [cU', Matrix.mul_one, hZ]

/-- **A unitary passage with a literal column at a point has a literal row there.** -/
theorem passage_row_of_column (V : Matrix (H × O) (O × H) ℂ) (iso : Vᴴ * V = 1) (p₀ : O)
    (col : ∀ x, passageBlock V x p₀ = if x = p₀ then 1 else 0) (x : O) :
    passageBlock V p₀ x = if x = p₀ then 1 else 0 := by
  have hc : ∀ (r : H × O) (h : H), V r (p₀, h) = if r = (h, p₀) then 1 else 0 := by
    rintro ⟨h', x'⟩ h
    have e := congrFun (congrFun (col x') h') h
    simp only [passageBlock] at e
    rw [e]
    by_cases hx : x' = p₀
    · subst hx
      by_cases hh : h' = h
      · subst hh
        simp
      · simp [hh, Matrix.one_apply]
    · simp [hx]
  ext h₁ h₂
  have e := congrFun (congrFun iso (x, h₂)) (p₀, h₁)
  rw [Matrix.mul_apply, Finset.sum_eq_single (h₁, p₀)] at e
  · simp only [Matrix.conjTranspose_apply, hc, ite_true, mul_one] at e
    change V (h₁, p₀) (x, h₂) = _
    have e' := congrArg star e
    rw [star_star] at e'
    rw [e']
    by_cases hx : x = p₀
    · subst hx
      by_cases hh : h₂ = h₁
      · subst hh
        simp
      · simp [hh, Matrix.one_apply, Ne.symm hh]
    · simp [hx, Matrix.one_apply]
  · intro r _ hr
    simp [hc r h₁, hr]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The readers of a letter are natural for a compressed half-passage** (for Lemma 15.17). -/
theorem reader_of_hom (c₀ : Matrix (Y × O) (O × Y) ℂ) (c : Matrix (A × O) (O × A) ℂ) (pA : Matrix (Y × A) (A × Y) ℂ)
    (emb : Matrix A H ℂ) (p₀ : O) (iso : embᴴ * emb = 1) (cU : c * cᴴ = 1) (cU' : cᴴ * c = 1)
    (hE : ∀ a b, passageBlock c a b * (emb * embᴴ) = (emb * embᴴ) * passageBlock c a b)
    (hom : ∀ a b, passageBlock (successiveCarrierPassage c₀ c) a b * pA =
      pA * passageBlock (successiveCarrierPassage c c₀) a b)
    (col : ∀ x, passageBlock ((emb ⊗ₖ (1 : Matrix O O ℂ))ᴴ * c * ((1 : Matrix O O ℂ) ⊗ₖ emb)) x p₀ =
      if x = p₀ then 1 else 0)
    (b d : H) (y : O) :
    passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ emb)ᴴ * pA * (emb ⊗ₖ (1 : Matrix Y Y ℂ))) b d * passageBlock c₀ p₀ y =
      ∑ b', ∑ y', passageBlock ((emb ⊗ₖ (1 : Matrix O O ℂ))ᴴ * c * ((1 : Matrix O O ℂ) ⊗ₖ emb))ᴴ b' d y' y •
        (passageBlock c₀ p₀ y' *
          passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ emb)ᴴ * pA * (emb ⊗ₖ (1 : Matrix Y Y ℂ))) b b') := by
  obtain ⟨VU, VU'⟩ := compressWord_unitary emb c iso cU cU' hE
  have hMx : ∀ u v, passageBlock ((emb ⊗ₖ (1 : Matrix O O ℂ))ᴴ * c * ((1 : Matrix O O ℂ) ⊗ₖ emb)) u v =
      embᴴ * passageBlock c u v * emb := passageBlock_compressWord emb c
  have hT' : ((1 : Matrix Y Y ℂ) ⊗ₖ emb)ᴴ * pA * (emb ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ embᴴ) * pA * (emb ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  generalize hV : (emb ⊗ₖ (1 : Matrix O O ℂ))ᴴ * c * ((1 : Matrix O O ℂ) ⊗ₖ emb) = V at VU VU' hMx col ⊢
  generalize hT : ((1 : Matrix Y Y ℂ) ⊗ₖ emb)ᴴ * pA * (emb ⊗ₖ (1 : Matrix Y Y ℂ)) = T at hT' ⊢
  have hE' : embᴴ * (emb * embᴴ) = embᴴ := by rw [← Matrix.mul_assoc, iso, Matrix.one_mul]
  have hEe : (emb * embᴴ) * emb = emb := by rw [Matrix.mul_assoc, iso, Matrix.mul_one]
  have kL : ∀ u v, embᴴ * passageBlock c u v = passageBlock V u v * embᴴ := by
    intro u v
    calc embᴴ * passageBlock c u v = embᴴ * (emb * embᴴ) * passageBlock c u v := by rw [hE']
      _ = embᴴ * (passageBlock c u v * (emb * embᴴ)) := by rw [Matrix.mul_assoc, ← hE u v]
      _ = passageBlock V u v * embᴴ := by rw [hMx]; simp only [Matrix.mul_assoc]
  have kR : ∀ u v, passageBlock c u v * emb = emb * passageBlock V u v := by
    intro u v
    calc passageBlock c u v * emb = passageBlock c u v * ((emb * embᴴ) * emb) := by rw [hEe]
      _ = (emb * embᴴ) * passageBlock c u v * emb := by rw [← Matrix.mul_assoc, hE u v]
      _ = emb * passageBlock V u v := by rw [hMx]; simp only [Matrix.mul_assoc]
  have row := passage_row_of_column V VU' p₀ col
  -- the reader passes the compressed half-passage
  have key : ∀ y : O, (passageBlock c₀ p₀ y ⊗ₖ (1 : Matrix H H ℂ)) * T =
      T * ∑ x, (passageBlock V x y ⊗ₖ passageBlock c₀ p₀ x) := by
    intro y
    have hb := hom p₀ y
    rw [passageBlock_successiveCarrierPassage, passageBlock_successiveCarrierPassage] at hb
    have lhs : ((1 : Matrix Y Y ℂ) ⊗ₖ embᴴ) * ((∑ h, passageBlock c₀ h y ⊗ₖ passageBlock c p₀ h) * pA) =
        (passageBlock c₀ p₀ y ⊗ₖ (1 : Matrix H H ℂ)) * (((1 : Matrix Y Y ℂ) ⊗ₖ embᴴ) * pA) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_sum]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      rw [Finset.sum_eq_single p₀]
      · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, kL, row]
        simp
      · intro x _ hx
        rw [← Matrix.mul_kronecker_mul, kL, row]
        simp [hx]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have rhs : pA * (∑ h, passageBlock c h y ⊗ₖ passageBlock c₀ p₀ h) * (emb ⊗ₖ (1 : Matrix Y Y ℂ)) =
        pA * (emb ⊗ₖ (1 : Matrix Y Y ℂ)) * ∑ h, (passageBlock V h y ⊗ₖ passageBlock c₀ p₀ h) := by
      rw [Matrix.mul_assoc pA, Matrix.mul_assoc pA]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      rw [Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, kR, Matrix.mul_one, Matrix.one_mul]
    calc (passageBlock c₀ p₀ y ⊗ₖ (1 : Matrix H H ℂ)) * T
        = (passageBlock c₀ p₀ y ⊗ₖ (1 : Matrix H H ℂ)) * (((1 : Matrix Y Y ℂ) ⊗ₖ embᴴ) * pA) *
            (emb ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [hT']; simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix Y Y ℂ) ⊗ₖ embᴴ) * ((∑ h, passageBlock c₀ h y ⊗ₖ passageBlock c p₀ h) * pA) *
            (emb ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [lhs]
      _ = ((1 : Matrix Y Y ℂ) ⊗ₖ embᴴ) * (pA * (∑ h, passageBlock c h y ⊗ₖ passageBlock c₀ p₀ h) *
            (emb ⊗ₖ (1 : Matrix Y Y ℂ))) := by rw [hb]; simp only [Matrix.mul_assoc]
      _ = T * ∑ x, (passageBlock V x y ⊗ₖ passageBlock c₀ p₀ x) := by
          rw [rhs, hT']; simp only [Matrix.mul_assoc]
  -- the weights of the crossing
  let N : O → Matrix H H ℂ := fun y' => Matrix.of fun b' d' => passageBlock Vᴴ b' d' y' y
  have unit : ∀ x, ∑ y', passageBlock V x y' * N y' = if x = y then 1 else 0 := by
    intro x
    ext h d'
    have e := congrFun (congrFun VU (h, x)) (d', y)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    rw [Matrix.sum_apply]
    calc ∑ y', (passageBlock V x y' * N y') h d' = ∑ y', ∑ b', V (h, x) (y', b') * Vᴴ (y', b') (d', y) :=
          Finset.sum_congr rfl fun y' _ => by rw [Matrix.mul_apply]; rfl
      _ = (1 : Matrix (H × O) (H × O) ℂ) (h, x) (d', y) := e
      _ = (if x = y then (1 : Matrix H H ℂ) else 0) h d' := by
          by_cases hx : x = y
          · subst hx
            by_cases hh : h = d'
            · subst hh
              simp
            · simp [hh, Matrix.one_apply]
          · simp [hx, Matrix.one_apply]
  have hrhs : ∑ b', ∑ y', passageBlock Vᴴ b' d y' y • (passageBlock c₀ p₀ y' * passageBlock T b b') =
      passageBlock (∑ y', (passageBlock c₀ p₀ y' ⊗ₖ (1 : Matrix H H ℂ)) * T * (N y' ⊗ₖ (1 : Matrix Y Y ℂ))) b d := by
    rw [Finset.sum_comm, passageBlock_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [passageBlock_mul_kron_one, passageBlock_kron_one_mul]
    rfl
  rw [hrhs]
  have hsum : ∑ y', (passageBlock c₀ p₀ y' ⊗ₖ (1 : Matrix H H ℂ)) * T * (N y' ⊗ₖ (1 : Matrix Y Y ℂ)) =
      T * ((1 : Matrix H H ℂ) ⊗ₖ passageBlock c₀ p₀ y) := by
    calc ∑ y', (passageBlock c₀ p₀ y' ⊗ₖ (1 : Matrix H H ℂ)) * T * (N y' ⊗ₖ (1 : Matrix Y Y ℂ))
        = ∑ y', T * ((∑ x, (passageBlock V x y' ⊗ₖ passageBlock c₀ p₀ x)) * (N y' ⊗ₖ (1 : Matrix Y Y ℂ))) :=
          Finset.sum_congr rfl fun y' _ => by rw [key y', Matrix.mul_assoc]
      _ = T * ∑ y', ∑ x, ((passageBlock V x y' * N y') ⊗ₖ passageBlock c₀ p₀ x) := by
          rw [← Matrix.mul_sum]
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Matrix.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = T * ∑ x, ((∑ y', passageBlock V x y' * N y') ⊗ₖ passageBlock c₀ p₀ x) := by
          rw [Finset.sum_comm]
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
          exact Finset.sum_congr rfl fun x _ => (sum_kron _ _ _).symm
      _ = T * ((1 : Matrix H H ℂ) ⊗ₖ passageBlock c₀ p₀ y) := by
          simp only [unit]
          rw [Finset.sum_eq_single y]
          · simp
          · intro x _ hx
            simp [hx]
          · intro h
            exact absurd (Finset.mem_univ _) h
  rw [hsum, passageBlock_mul_kron]
  rw [Finset.sum_eq_single d]
  · simp
  · intro h _ hh
    simp [Matrix.one_apply, hh]
  · intro h
    exact absurd (Finset.mem_univ _) h

end SymPlGH.Evaluation.Odd.Record
