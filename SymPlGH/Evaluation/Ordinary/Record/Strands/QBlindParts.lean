module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedLetters

/-!
# The sector-blind matrix parts of a bit split

See Lemma 17.27.

The canonical matrix part of a matrix at a twist (`splitM`) is the restriction to the pairs of matrix parts of that
twist of one matrix independent of the twist, the **sector-blind matrix part** (`blindPart`): the coefficient of every
bit block along the bit matrix of its own twist (`splitM_eq_blind`); every bit block is this coefficient times the bit
matrix of its twist (`bitBlk_eq_blind`). The coefficient is linear (`bitCoef_add`, `bitCoef_smul`, `bitCoef_sum`). An
operator on the matrix parts times the identity on the bits acts on the bit blocks through the matrix parts
(`bitBlk_krW_one_mul`, `bitBlk_mul_krW_one`), so when two such operators intertwine a matrix and keep the twists of
the pairs they move, their matrix parts intertwine the sector-blind matrix part (`blindPart_comm`): the even
matrix-unit calculation runs on the sector-blind matrix part. For the bit split of a family from its bit blocks this
is `blindM` (`ofBlocks_M₀_eq_blind`, `bitBlk_fam_eq_blind`, `blindM_comm`).

A block keyed at a set of letters stays keyed when it is read through maps of the coordinates that reach all its
nonzero entries and keep the strand lists (`keyedBy_comap`); in particular a matrix of matrix parts is keyed when its
Kronecker product with a single bit entry is (`keyedBy_of_krW_single`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

/-! ## Linearity of the coefficient along a bit matrix -/

section Coef

variable {𝕜 : Type} [Field 𝕜] {β' β : Type}

/-- The bit coefficient is additive. -/
theorem bitCoef_add (B Y Z : Matrix β' β 𝕜) : bitCoef B (Y + Z) = bitCoef B Y + bitCoef B Z := by
  classical
  unfold bitCoef
  split_ifs
  · simp only [Matrix.add_apply, add_div]
  · simp

/-- The bit coefficient is homogeneous. -/
theorem bitCoef_smul (B Y : Matrix β' β 𝕜) (c : 𝕜) : bitCoef B (c • Y) = c * bitCoef B Y := by
  classical
  unfold bitCoef
  split_ifs
  · simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
  · simp

/-- The bit coefficient is additive over finite sums. -/
theorem bitCoef_sum {ι : Type} (s : Finset ι) (B : Matrix β' β 𝕜) (Y : ι → Matrix β' β 𝕜) :
    bitCoef B (∑ x ∈ s, Y x) = ∑ x ∈ s, bitCoef B (Y x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bitCoef_zero B
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bitCoef_add, ih]

end Coef

/-! ## The sector-blind matrix part of a matrix -/

section Blind

variable {𝕜 : Type} [Field 𝕜] {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))
  {u v : List (Fin n)}

/-- **The sector-blind matrix part of a matrix**: at every pair of matrix parts, the coefficient of its bit block
along the bit matrix of the twist of the pair. -/
def blindPart (B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) 𝕜) (τOf : WordIdx dim₀ v → WordIdx dim₀ u → Fin 2)
    (X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜) : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) 𝕜 :=
  fun j i => bitCoef (B (τOf j i)) (bitBlk sp X j i)

/-- **The canonical matrix part at a twist is the sector-blind matrix part restricted to the pairs of that twist.** -/
theorem splitM_eq_blind (B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) 𝕜)
    (τOf : WordIdx dim₀ v → WordIdx dim₀ u → Fin 2) (X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜) (τ : Fin 2)
    (j : WordIdx dim₀ v) (i : WordIdx dim₀ u) :
    splitM sp B τOf X τ j i = if τOf j i = τ then blindPart sp B τOf X j i else 0 := by
  unfold splitM blindPart
  split_ifs with h
  · rw [h]
  · rfl

/-- Every bit block that is a multiple of the bit matrix of its twist is the sector-blind coefficient times it. -/
theorem bitBlk_eq_blind (B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) 𝕜)
    (τOf : WordIdx dim₀ v → WordIdx dim₀ u → Fin 2) (X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜)
    (j : WordIdx dim₀ v) (i : WordIdx dim₀ u) (h : ∃ c : 𝕜, bitBlk sp X j i = c • B (τOf j i)) :
    bitBlk sp X j i = blindPart sp B τOf X j i • B (τOf j i) := by
  obtain ⟨c, hc⟩ := h
  exact bitCoef_spec hc

/-- **An operator on the matrix parts times the identity on the bits acts on the bit blocks from the left** through
its matrix part. -/
theorem bitBlk_krW_one_mul (D : Matrix (WordIdx dim₀ v) (WordIdx dim₀ v) 𝕜)
    (X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜) (j : WordIdx dim₀ v) (i : WordIdx dim₀ u) :
    bitBlk sp (krW sp D 1 * X) j i = ∑ j', D j j' • bitBlk sp X j' i := by
  ext b' b
  simp only [bitBlk, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← (splitW sp v).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_eq_single b']
  · rw [krW_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp
  · intro b'' _ hb
    rw [krW_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp [Matrix.one_apply_ne (Ne.symm hb)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **An operator on the matrix parts times the identity on the bits acts on the bit blocks from the right** through
its matrix part. -/
theorem bitBlk_mul_krW_one (D : Matrix (WordIdx dim₀ u) (WordIdx dim₀ u) 𝕜)
    (X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜) (j : WordIdx dim₀ v) (i : WordIdx dim₀ u) :
    bitBlk sp (X * krW sp D 1) j i = ∑ i', D i' i • bitBlk sp X j i' := by
  ext b' b
  simp only [bitBlk, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← (splitW sp u).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_eq_single b]
  · rw [krW_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp [mul_comm]
  · intro b'' _ hb
    rw [krW_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp [Matrix.one_apply_ne hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Operators on the matrix parts intertwining a matrix intertwine its sector-blind matrix part** (Lemma 17.27) when
they keep the twists of the pairs of matrix parts they move. -/
theorem blindPart_comm (B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) 𝕜)
    (τOf : WordIdx dim₀ v → WordIdx dim₀ u → Fin 2) (X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜)
    (D : Matrix (WordIdx dim₀ v) (WordIdx dim₀ v) 𝕜) (D' : Matrix (WordIdx dim₀ u) (WordIdx dim₀ u) 𝕜)
    (hX : krW sp D 1 * X = X * krW sp D' 1)
    (hL : ∀ j j' i, D j j' ≠ 0 → τOf j' i = τOf j i) (hR : ∀ j i' i, D' i' i ≠ 0 → τOf j i' = τOf j i) :
    D * blindPart sp B τOf X = blindPart sp B τOf X * D' := by
  ext j i
  have eL : (D * blindPart sp B τOf X) j i = bitCoef (B (τOf j i)) (bitBlk sp (krW sp D 1 * X) j i) := by
    rw [bitBlk_krW_one_mul, bitCoef_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hD : D j j' = 0
    · simp [hD, bitCoef_zero]
    · rw [bitCoef_smul, blindPart, hL j j' i hD]
  have eR : (blindPart sp B τOf X * D') j i = bitCoef (B (τOf j i)) (bitBlk sp (X * krW sp D' 1) j i) := by
    rw [bitBlk_mul_krW_one, bitCoef_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases hD : D' i' i = 0
    · simp [hD, bitCoef_zero]
    · rw [bitCoef_smul, blindPart, hR j i' i hD, mul_comm]
  rw [eL, eR, hX]

end Blind

/-! ## The sector-blind matrix part of the bit split of a family -/

section Family

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {K : KronCoords n J₀} {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ}
  {C : QCoordsK K}
  (Bt : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.μx (out k)) (WordIdx C.μx (inp k)) ℂ)
  (τOf : ∀ k (_ _ : J₀), WordIdx C.dim₀ (out k) → WordIdx C.dim₀ (inp k) → Fin 2)

variable (Ψk) in
/-- **The sector-blind matrix part of an atom** at a pair of outer labels. -/
def blindM (k : A) (a c : J₀) : Matrix (WordIdx C.dim₀ (out k)) (WordIdx C.dim₀ (inp k)) ℂ :=
  blindPart C.sp (Bt k a c) (τOf k a c) (Ψk k a c)

/-- **The matrix parts of the bit split from bit blocks are the sector-blind matrix parts restricted to their
twist.** -/
theorem ofBlocks_M₀_eq_blind (h : BitBlocks K Ψk C Bt τOf) (k : A) (a c : J₀) (τ : Fin 2)
    (j : WordIdx C.dim₀ (out k)) (i : WordIdx C.dim₀ (inp k)) :
    (QSplitK.ofBlocks h).M₀ k a c τ j i = if τOf k a c j i = τ then blindM Ψk Bt τOf k a c j i else 0 :=
  splitM_eq_blind C.sp _ _ _ τ j i

/-- **Operators on the matrix parts intertwining the family at an atom intertwine its sector-blind matrix part** when
they keep the twists of the pairs they move. -/
theorem blindM_comm (k : A) (a c : J₀) (D : Matrix (WordIdx C.dim₀ (out k)) (WordIdx C.dim₀ (out k)) ℂ)
    (D' : Matrix (WordIdx C.dim₀ (inp k)) (WordIdx C.dim₀ (inp k)) ℂ)
    (hX : krW C.sp D 1 * Ψk k a c = Ψk k a c * krW C.sp D' 1)
    (hL : ∀ j j' i, D j j' ≠ 0 → τOf k a c j' i = τOf k a c j i)
    (hR : ∀ j i' i, D' i' i ≠ 0 → τOf k a c j i' = τOf k a c j i) :
    D * blindM Ψk Bt τOf k a c = blindM Ψk Bt τOf k a c * D' :=
  blindPart_comm C.sp _ _ _ D D' hX hL hR

end Family

/-! ## Keyed blocks read through maps of the coordinates -/

section Comap

variable {S O I O₀ I₀ : Type} {n m : ℕ} {key : Fin m → Prop} {pos : Fin m → S → S → Fin n × Fin n}

/-- **A keyed block stays keyed when read through maps of the coordinates** that reach all its nonzero entries and
keep the strand lists. -/
theorem keyedBy_comap {B : O → I → ℂ} {sO : O → S} {sI : I → S} (hk : KeyedBy key pos B sO sI)
    (B₀ : O₀ → I₀ → ℂ) (sO₀ : O₀ → S) (sI₀ : I₀ → S) (f : O₀ → O) (g : I₀ → I)
    (hB : ∀ o i, B (f o) (g i) = B₀ o i) (hreach : ∀ o i, B o i ≠ 0 → ∃ o₀ i₀, f o₀ = o ∧ g i₀ = i)
    (hsO : ∀ o, sO (f o) = sO₀ o) (hsI : ∀ i, sI (g i) = sI₀ i) : KeyedBy key pos B₀ sO₀ sI₀ where
  supp P hP := by
    obtain ⟨o, i, hne, hpos⟩ := hk.supp P fun j => by
      obtain ⟨o, i, hne, hp⟩ := hP j
      exact ⟨f o, g i, by rwa [hB], by rw [hsO, hsI]; exact hp⟩
    obtain ⟨o₀, i₀, rfl, rfl⟩ := hreach o i hne
    exact ⟨o₀, i₀, by rwa [← hB], fun j => by rw [← hsO, ← hsI]; exact hpos j⟩
  keep o i o' i' hne hne' hkey := by
    obtain ⟨o'', i'', hval, hpos⟩ := hk.keep (f o) (g i) (f o') (g i') (by rwa [hB]) (by rwa [hB])
      fun j hj => by rw [hsO, hsI, hsO, hsI]; exact hkey j hj
    have hne'' : B o'' i'' ≠ 0 := by rw [hval, hB]; exact hne
    obtain ⟨o₀, i₀, rfl, rfl⟩ := hreach o'' i'' hne''
    exact ⟨o₀, i₀, by rw [← hB, hval, hB], fun j => by rw [← hsO, ← hsI, hpos j, hsO, hsI]⟩

variable {𝕜 : Type} [Field 𝕜] {nL : ℕ} {dim dim₀ μ : Fin nL → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))
  {u v : List (Fin nL)}

/-- The bit matrix with the single entry `1` at a pair of bit coordinates. -/
def bitSingle (b' : WordIdx μ v) (b : WordIdx μ u) : Matrix (WordIdx μ v) (WordIdx μ u) ℂ :=
  fun y x => if y = b' ∧ x = b then 1 else 0

end Comap

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
