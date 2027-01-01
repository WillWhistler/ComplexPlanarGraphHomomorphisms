module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeExists

/-!
# A coherent matrix-unit basis with the bit coordinates of type Q

See Lemma 17.19.

A self-adjoint involution `M` splits the space by its eigenvalues `(-1)^c` (`halfProj`), and two commuting complete
families of orthogonal projections multiply to one (`ProjResolution.mul`). On a space with matrix units, two commuting
self-adjoint involutions `t`, `s` commuting with the units and odd for a grading `G` commuting with the units give the
refined tags of the blocks cut by the eigenspaces of `t s` and of `G`. Their algebraic orthonormal corner vectors of
the even part (`exists_algDiag`), together with their images under `s`, are orthonormal corner vectors spanning the
corners; in the coherent basis they generate (`unitBasis`) a map commuting with the units is read on the corner vectors
(`unitBasis_conj_comm`), so `s` toggles the bit, `t` toggles it with the sign of the eigenvalue of `t s`, and `G` is
the sign of the bit (`exists_unitBasisQ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open Matrix SymPlGH.Evaluation.Odd.Overlap.ShiftClock
open scoped Matrix BigOperators

section Resolution

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **A complete family of orthogonal projections**: self-adjoint, idempotent, pairwise orthogonal, summing to one. -/
structure ProjResolution {G : Type} [Fintype G] (T : G → Matrix α α ℂ) : Prop where
  herm : ∀ g, (T g)ᴴ = T g
  idem : ∀ g, T g * T g = T g
  orth : ∀ g h, g ≠ h → T g * T h = 0
  sum : ∑ g, T g = 1

/-- **Two commuting complete families of orthogonal projections multiply to one.** -/
theorem ProjResolution.mul {G H : Type} [Fintype G] [Fintype H] {T : G → Matrix α α ℂ} {U : H → Matrix α α ℂ}
    (hT : ProjResolution T) (hU : ProjResolution U) (hc : ∀ g h, T g * U h = U h * T g) :
    ProjResolution fun p : G × H => T p.1 * U p.2 := by
  refine ⟨fun p => ?_, fun p => ?_, fun p q hpq => ?_, ?_⟩
  · rw [conjTranspose_mul, hT.herm, hU.herm, hc]
  · calc T p.1 * U p.2 * (T p.1 * U p.2) = T p.1 * (U p.2 * T p.1) * U p.2 := by simp only [Matrix.mul_assoc]
      _ = T p.1 * U p.2 := by rw [← hc, ← Matrix.mul_assoc, hT.idem, Matrix.mul_assoc, hU.idem]
  · have e : T p.1 * U p.2 * (T q.1 * U q.2) = T p.1 * T q.1 * (U p.2 * U q.2) := by
      calc T p.1 * U p.2 * (T q.1 * U q.2) = T p.1 * (U p.2 * T q.1) * U q.2 := by simp only [Matrix.mul_assoc]
        _ = T p.1 * T q.1 * (U p.2 * U q.2) := by rw [← hc]; simp only [Matrix.mul_assoc]
    rw [e]
    by_cases h1 : p.1 = q.1
    · rw [hU.orth _ _ fun h2 => hpq (Prod.ext h1 h2), Matrix.mul_zero]
    · rw [hT.orth _ _ h1, Matrix.zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [← Matrix.mul_sum, hU.sum, Matrix.mul_one, hT.sum]

/-- The sign `(-1)^c` of a bit. -/
def qBitSign (c : Fin 2) : ℂ := (-1 : ℂ) ^ c.val

/-- The bit sign of `0` is `1`. -/
theorem qBitSign_zero : qBitSign 0 = 1 := by simp [qBitSign]

/-- The bit sign of `1` is `-1`. -/
theorem qBitSign_one : qBitSign 1 = -1 := by simp [qBitSign]

/-- **The eigenprojection of a self-adjoint involution** for the eigenvalue `(-1)^c`. -/
def halfProj (M : Matrix α α ℂ) (c : Fin 2) : Matrix α α ℂ := (2 : ℂ)⁻¹ • (1 + qBitSign c • M)

variable (M : Matrix α α ℂ)

/-- Maps commuting with `M` commute with its half projections. -/
theorem halfProj_comm (N : Matrix α α ℂ) (h : N * M = M * N) (c : Fin 2) : N * halfProj M c = halfProj M c * N := by
  simp only [halfProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul, h]

/-- `M` acts on its half projections by the bit signs. -/
theorem mul_halfProj (h2 : M * M = 1) (c : Fin 2) : M * halfProj M c = qBitSign c • halfProj M c := by
  rw [halfProj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h2]
  fin_cases c <;> norm_num [qBitSign] <;> module

/-- For a self-adjoint involution `M`, its half projections form a resolution of the identity. -/
theorem isResolution_halfProj (hH : Mᴴ = M) (h2 : M * M = 1) : ProjResolution (halfProj M) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c d hcd => ?_, ?_⟩
  · fin_cases c <;> simp [halfProj, qBitSign, hH, Matrix.conjTranspose_smul]
  · nth_rewrite 1 [halfProj]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, mul_halfProj M h2, smul_smul]
    fin_cases c <;> norm_num [qBitSign] <;> module
  · fin_cases c <;> fin_cases d
    · exact absurd rfl hcd
    · nth_rewrite 1 [halfProj]
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, mul_halfProj M h2, smul_smul]
      norm_num [qBitSign]
    · nth_rewrite 1 [halfProj]
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, mul_halfProj M h2, smul_smul]
      norm_num [qBitSign]
    · exact absurd rfl hcd
  · rw [Fin.sum_univ_two, halfProj, halfProj]
    norm_num [qBitSign]
    module

/-- With algebraic entries, the half projections have algebraic entries. -/
theorem halfProj_alg (hM : ∀ a b, M a b ∈ algNum) (c : Fin 2) (a b : α) : halfProj M c a b ∈ algNum := by
  have h2 : ((2 : ℂ)⁻¹) ∈ algNum := by
    rw [show ((2 : ℂ)⁻¹) = algebraMap ℚ ℂ (2⁻¹) by simp]
    exact algNum.algebraMap_mem _
  have hs : qBitSign c ∈ algNum := by
    fin_cases c
    · rw [show qBitSign _ = algebraMap ℚ ℂ 1 by simp [qBitSign]]
      exact algNum.algebraMap_mem _
    · rw [show qBitSign _ = algebraMap ℚ ℂ (-1) by simp [qBitSign]]
      exact algNum.algebraMap_mem _
  simp only [halfProj, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  refine mul_mem h2 (add_mem ?_ (mul_mem hs (hM a b)))
  rw [Matrix.one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

end Resolution

section Basis

variable {α : Type} [Fintype α] [DecidableEq α] {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {κ : Type} [Fintype κ] [DecidableEq κ] {L R : Blk → Fin B → Fin B → Matrix α α ℂ}
  (blk : κ → Blk × Blk) (Ξ : Matrix α κ ℂ) (z : Fin B)

/-- **A map commuting with the units, in the coherent basis**, is the identity on the indices of the units times the
map read on the corner vectors of the same pair of blocks. -/
theorem unitBasis_conj_comm (hU : UnitRelations L R)
    (hcorner : ∀ i j, cornerP L R z i j * Ξ = Ξ * blkDiag blk i j) (M : Matrix α α ℂ)
    (hM : ∀ i p q, M * L i p q = L i p q * M ∧ M * R i p q = R i p q * M) (t' t : κ × Fin B × Fin B) :
    ((unitBasis L R blk Ξ z)ᴴ * M * unitBasis L R blk Ξ z) t' t =
      if blk t'.1 = blk t.1 ∧ t'.2 = t.2 then (Ξᴴ * M * Ξ) t'.1 t.1 else 0 := by
  obtain ⟨k', p', q'⟩ := t'
  obtain ⟨k, p, q⟩ := t
  rw [unitBasis_conj_apply, hU.comm_units M hM, hU.inner_units]
  dsimp only
  by_cases hc : (blk k').1 = (blk k).1 ∧ p' = p ∧ (blk k').2 = (blk k).2 ∧ q' = q
  · rw [ite_eq_left hc, ite_eq_left ⟨Prod.ext hc.1 hc.2.2.1, Prod.ext hc.2.1 hc.2.2.2⟩]
    have e : Ξᴴ * (M * cornerP L R z (blk k').1 (blk k').2) * Ξ = Ξᴴ * M * Ξ * blkDiag blk (blk k').1 (blk k').2 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hcorner]
      simp only [Matrix.mul_assoc]
    rw [e, blkDiag, mul_diagonal, ite_eq_left (Prod.ext hc.1.symm hc.2.2.1.symm), mul_one]
  · rw [ite_eq_right hc]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
    refine (ite_eq_right ?_).symm
    rintro ⟨h1, h2⟩
    exact hc ⟨congrArg Prod.fst h1, congrArg Prod.fst h2, congrArg Prod.snd h1, congrArg Prod.snd h2⟩

end Basis

section QBasis

variable {α : Type} [Fintype α] [DecidableEq α] {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {L R : Blk → Fin B → Fin B → Matrix α α ℂ}

/-- A map commuting with the units commutes with their products and sums. -/
theorem comm_refineTags (M : Matrix α α ℂ)
    (hM : ∀ i p q, M * L i p q = L i p q * M ∧ M * R i p q = R i p q * M) (g : (Blk × Blk) × Fin B × Fin B) :
    M * refineTags L R id (blockTags L R) g = refineTags L R id (blockTags L R) g * M := by
  have hL : ∀ i, M * ∑ p, L i p p = (∑ p, L i p p) * M := fun i => by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun p _ => (hM i p p).1
  have hR : ∀ i, M * ∑ p, R i p p = (∑ p, R i p p) * M := fun i => by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun p _ => (hM i p p).2
  simp only [refineTags, blockTags, id]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL, Matrix.mul_assoc _ M, hR,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ M, (hM _ _ _).1, ← Matrix.mul_assoc, Matrix.mul_assoc _ M, (hM _ _ _).2]
  simp only [Matrix.mul_assoc]

/-- The bit of an index of the even corner vectors or of their images. -/
def qBitOf {κ₀ : Type} : κ₀ ⊕ κ₀ → Fin 2 := Sum.elim (fun _ => 0) fun _ => 1

/-- The corner vector of an index of the even corner vectors or of their images. -/
def qVecOf {κ₀ : Type} : κ₀ ⊕ κ₀ → κ₀ := Sum.elim id id

/-- An index is determined by its vector and its bit. -/
theorem qVecOf_qBitOf_inj {κ₀ : Type} {k k' : κ₀ ⊕ κ₀} (h1 : qVecOf k = qVecOf k') (h2 : qBitOf k = qBitOf k') :
    k = k' := by
  rcases k with a | a <;> rcases k' with b | b <;> simp_all [qVecOf, qBitOf]

/-- The toggle of the bit on the even corner vectors and their images. -/
theorem fromBlocks_toggle_apply {κ₀ : Type} [Fintype κ₀] [DecidableEq κ₀] (D : κ₀ → ℂ) (k' k : κ₀ ⊕ κ₀) :
    (Matrix.fromBlocks 0 (diagonal D) (diagonal D) 0 : Matrix (κ₀ ⊕ κ₀) (κ₀ ⊕ κ₀) ℂ) k' k =
      if qVecOf k' = qVecOf k ∧ qBitOf k' = qBitOf k + 1 then D (qVecOf k) else 0 := by
  rcases k' with a | a <;> rcases k with b | b <;> by_cases h : a = b <;>
    simp [qVecOf, qBitOf, Matrix.fromBlocks, h]

/-- The sign of the bit on the even corner vectors and their images. -/
theorem fromBlocks_sign_apply {κ₀ : Type} [Fintype κ₀] [DecidableEq κ₀] (k' k : κ₀ ⊕ κ₀) :
    (Matrix.fromBlocks 1 0 0 (-1) : Matrix (κ₀ ⊕ κ₀) (κ₀ ⊕ κ₀) ℂ) k' k = if k' = k then qBitSign (qBitOf k) else 0 := by
  rcases k' with a | a <;> rcases k with b | b <;> by_cases h : a = b <;>
    simp [qBitOf, Matrix.fromBlocks, Matrix.one_apply, qBitSign, h]

end QBasis

section QExists

variable {α : Type} [Fintype α] [DecidableEq α] {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {L R : Blk → Fin B → Fin B → Matrix α α ℂ}

/-- A product of matrices with algebraic entries has algebraic entries. -/
theorem mul_alg {m n o : Type} [Fintype n] {M : Matrix m n ℂ} {N : Matrix n o ℂ} (hM : ∀ a b, M a b ∈ algNum)
    (hN : ∀ a b, N a b ∈ algNum) (a : m) (b : o) : (M * N) a b ∈ algNum := by
  rw [Matrix.mul_apply]
  exact sum_mem fun c _ => mul_mem (hM a c) (hN c b)

/-- **A coherent matrix-unit basis with the bit coordinates of type Q** (Section 17, Clifford summands): for two
commuting self-adjoint involutions `t`, `s` commuting with the units, odd for a self-adjoint involutive grading `G`
commuting with the units, all with algebraic entries, a coherent matrix-unit basis with algebraic entries in which a
coordinate is a pair of blocks, a row, a column, a corner vector and a bit; the corner vector fixes the blocks and the
sector; `s` toggles the bit, `t` toggles it with the sign of the sector, and `G` is the sign of the bit. -/
theorem exists_unitBasisQ (hU : UnitRelations L R) (hLa : ∀ i p q a b, L i p q a b ∈ algNum)
    (hRa : ∀ i p q a b, R i p q a b ∈ algNum) (z : Fin B) (t s G : Matrix α α ℂ)
    (htH : tᴴ = t) (hsH : sᴴ = s) (hGH : Gᴴ = G) (ht2 : t * t = 1) (hs2 : s * s = 1) (hG2 : G * G = 1)
    (hts : t * s = s * t) (hGt : G * t = -(t * G)) (hGs : G * s = -(s * G))
    (htU : ∀ i p q, t * L i p q = L i p q * t ∧ t * R i p q = R i p q * t)
    (hsU : ∀ i p q, s * L i p q = L i p q * s ∧ s * R i p q = R i p q * s)
    (hGU : ∀ i p q, G * L i p q = L i p q * G ∧ G * R i p q = R i p q * G)
    (hta : ∀ a b, t a b ∈ algNum) (hsa : ∀ a b, s a b ∈ algNum) (hGa : ∀ a b, G a b ∈ algNum) :
    ∃ (V : Matrix α α ℂ) (blk : α → Blk × Blk) (row col : α → Fin B) (num : α → α) (bit sec : α → Fin 2),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧ (∀ a b, V a b ∈ algNum) ∧
      (∀ x x', blk x = blk x' → row x = row x' → col x = col x' → num x = num x' → bit x = bit x' → x = x') ∧
      (∀ x x', num x = num x' → blk x = blk x' ∧ sec x = sec x') ∧
      (∀ x r q c, ∃ x', row x' = r ∧ col x' = q ∧ num x' = num x ∧ bit x' = c) ∧
      (∀ i r q, V * L i r q * Vᴴ = Matrix.of fun x' x =>
        if (blk x).1 = i ∧ row x = q ∧ num x' = num x ∧ bit x' = bit x ∧ row x' = r ∧ col x' = col x then 1
          else 0) ∧
      (∀ i r q, V * R i r q * Vᴴ = Matrix.of fun x' x =>
        if (blk x).2 = i ∧ col x = r ∧ num x' = num x ∧ bit x' = bit x ∧ row x' = row x ∧ col x' = q then 1
          else 0) ∧
      V * s * Vᴴ = Matrix.of (fun x' x =>
        if num x' = num x ∧ bit x' = bit x + 1 ∧ row x' = row x ∧ col x' = col x then 1 else 0) ∧
      V * t * Vᴴ = Matrix.of (fun x' x =>
        if num x' = num x ∧ bit x' = bit x + 1 ∧ row x' = row x ∧ col x' = col x then qBitSign (sec x) else 0) ∧
      V * G * Vᴴ = diagonal fun x => qBitSign (bit x) := by
  classical
  have hcommB : ∀ (ij : Blk × Blk) (i : Blk) (p q : Fin B), blockTags L R ij * L i p q = L i p q * blockTags L R ij ∧
      blockTags L R ij * R i p q = R i p q * blockTags L R ij := blockTags_comm hU
  have hT'' : ProjResolution (refineTags L R id (blockTags L R)) :=
    ⟨refineTags_herm hU id (blockTags L R) hcommB (blockTags_herm hU),
      refineTags_idem hU id (blockTags L R) hcommB (blockTags_idem hU),
      refineTags_orth hU id (blockTags L R) hcommB (blockTags_orth hU),
      refineTags_sum hU id (blockTags L R) (blockTags_sum hU) (blockTags_under hU)⟩
  have hT''a : ∀ g a b, refineTags L R id (blockTags L R) g a b ∈ algNum :=
    refineTags_alg id (blockTags L R) hLa hRa (blockTags_alg hLa hRa)
  have hTU : ∀ M : Matrix α α ℂ, (∀ i p q, M * L i p q = L i p q * M ∧ M * R i p q = R i p q * M) →
      ∀ g, M * refineTags L R id (blockTags L R) g = refineTags L R id (blockTags L R) g * M :=
    fun M hM => comm_refineTags M hM
  have hCorner : ∀ i j ij', cornerP L R z i j * refineTags L R id (blockTags L R) (ij', z, z) =
      (if ij' = (i, j) then (1 : ℂ) else 0) • refineTags L R id (blockTags L R) (ij', z, z) :=
    fun i j ij' => cornerP_mul_refineTags hU id (blockTags L R) hcommB z i j ij'
  have hCsum : ∑ i, ∑ j, cornerP L R z i j = ∑ g, refineTags L R id (blockTags L R) (g, z, z) :=
    refineTags_corner_sum hU id (blockTags L R) (blockTags_sum hU) (blockTags_under hU) hcommB z
  generalize refineTags L R id (blockTags L R) = T at hT'' hT''a hTU hCorner hCsum
  -- the even involution `t s` and its eigenprojections
  have htsH : (t * s)ᴴ = t * s := by rw [conjTranspose_mul, htH, hsH, hts]
  have hts2 : t * s * (t * s) = 1 := by
    calc t * s * (t * s) = t * (s * t) * s := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← hts, ← Matrix.mul_assoc, ht2, Matrix.one_mul, hs2]
  have htsU : ∀ i p q, t * s * L i p q = L i p q * (t * s) ∧ t * s * R i p q = R i p q * (t * s) := fun i p q => by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_assoc, (hsU i p q).1, ← Matrix.mul_assoc, (htU i p q).1, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, (hsU i p q).2, ← Matrix.mul_assoc, (htU i p q).2, Matrix.mul_assoc]
  have hGts : G * (t * s) = t * s * G := by
    rw [← Matrix.mul_assoc, hGt, Matrix.neg_mul, Matrix.mul_assoc, hGs, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have htsa : ∀ a b, (t * s) a b ∈ algNum := mul_alg hta hsa
  generalize hu : t * s = u at htsH hts2 htsU hGts htsa
  have hQ := isResolution_halfProj u htsH hts2
  have hE := isResolution_halfProj G hGH hG2
  have hTts : ∀ g, u * T g = T g * u := hTU u htsU
  have hTG : ∀ g, G * T g = T g * G := hTU G hGU
  have hTs : ∀ g, s * T g = T g * s := hTU s hsU
  have hcTQ : ∀ g σ, T g * halfProj u σ = halfProj u σ * T g := fun g σ => halfProj_comm u (T g) (hTts g).symm σ
  have hF1 := hT''.mul hQ hcTQ
  have hcGQ : ∀ σ c, halfProj u σ * halfProj G c = halfProj G c * halfProj u σ := fun σ c =>
    halfProj_comm G (halfProj u σ) (halfProj_comm u G hGts σ).symm c
  have hcFE : ∀ (p : ((Blk × Blk) × Fin B × Fin B) × Fin 2) (c : Fin 2),
      T p.1 * halfProj u p.2 * halfProj G c = halfProj G c * (T p.1 * halfProj u p.2) := fun p c => by
    rw [Matrix.mul_assoc, hcGQ, ← Matrix.mul_assoc, halfProj_comm G (T p.1) (hTG p.1).symm c, Matrix.mul_assoc]
  have hF := hF1.mul hE hcFE
  obtain ⟨F, hFdef⟩ : ∃ F : (((Blk × Blk) × Fin B × Fin B) × Fin 2) × Fin 2 → Matrix α α ℂ,
      F = fun p => T p.1.1 * halfProj u p.1.2 * halfProj G p.2 := ⟨_, rfl⟩
  have hFv : ∀ g₀ σ c, F ((g₀, σ), c) = T g₀ * halfProj u σ * halfProj G c := fun g₀ σ c => by rw [hFdef]
  rw [← hFdef] at hF
  have hFa : ∀ g a b, F g a b ∈ algNum := fun g a b => by
    rw [hFdef]
    exact mul_alg (mul_alg (hT''a g.1.1) (halfProj_alg u htsa g.1.2)) (halfProj_alg G hGa g.2) a b
  obtain ⟨W, fam, hWu, hWd, hWa⟩ := exists_algDiag F hF.herm hF.idem hF.orth hF.sum hFa
  -- the even corner vectors
  let Sc : (((Blk × Blk) × Fin B × Fin B) × Fin 2) × Fin 2 → Prop := fun g => g.1.1.2 = (z, z) ∧ g.2 = 0
  let κ₀ := {x : α // Sc (fam x)}
  let Ξ₀ : Matrix α κ₀ ℂ := cornerVecs W fam Sc
  let bl₀ : κ₀ → Blk × Blk := fun k => (fam k.1).1.1.1
  let sec₀ : κ₀ → Fin 2 := fun k => (fam k.1).1.2
  have hΞ₀ : Ξ₀ᴴ * Ξ₀ = 1 := cornerVecs_orth _ _ _ hWu.2
  have hcorner₀ : ∀ i j, cornerP L R z i j * Ξ₀ = Ξ₀ * blkDiag bl₀ i j := fun i j => by
    refine cornerVecs_mul_of W fam Sc F hWu.1 hWd _ (fun g => if g.1.1.1 = (i, j) then 1 else 0)
      fun g hg => ?_
    obtain ⟨⟨⟨ij', p, q⟩, σ⟩, c⟩ := g
    obtain ⟨hpq, -⟩ := hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
    rw [hFv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCorner, Matrix.smul_mul, Matrix.smul_mul]
  have hGΞ₀ : G * Ξ₀ = Ξ₀ := by
    have h := cornerVecs_mul_of W fam Sc F hWu.1 hWd G (fun _ => 1) fun g hg => by
      obtain ⟨⟨g₀, σ⟩, c⟩ := g
      obtain ⟨-, hc⟩ := hg
      obtain rfl : c = 0 := hc
      rw [hFv, one_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTG, Matrix.mul_assoc _ G,
        halfProj_comm u G hGts σ, Matrix.mul_assoc, Matrix.mul_assoc, mul_halfProj G hG2, qBitSign_zero,
        one_smul, Matrix.mul_assoc]
    rw [h]
    exact Matrix.mul_one _
  have htsΞ₀ : u * Ξ₀ = Ξ₀ * diagonal fun k => qBitSign (sec₀ k) := by
    refine cornerVecs_mul_of W fam Sc F hWu.1 hWd u (fun g => qBitSign g.1.2) fun g _ => ?_
    obtain ⟨⟨g₀, σ⟩, c⟩ := g
    rw [hFv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTts, Matrix.mul_assoc _ u, mul_halfProj u hts2,
      Matrix.mul_smul, Matrix.smul_mul]
  -- the corner vectors with their images under `s`
  let Ξ : Matrix α (κ₀ ⊕ κ₀) ℂ := Matrix.fromCols Ξ₀ (s * Ξ₀)
  let bl : κ₀ ⊕ κ₀ → Blk × Blk := fun k => bl₀ (qVecOf k)
  have hGsΞ₀ : G * (s * Ξ₀) = -(s * Ξ₀) := by rw [← Matrix.mul_assoc, hGs, Matrix.neg_mul, Matrix.mul_assoc, hGΞ₀]
  have hΞ₀G : Ξ₀ᴴ * G = Ξ₀ᴴ := by rw [← hGH, ← conjTranspose_mul, hGΞ₀]
  have hsodd : Ξ₀ᴴ * (s * Ξ₀) = 0 := by
    have e : Ξ₀ᴴ * (s * Ξ₀) = -(Ξ₀ᴴ * (s * Ξ₀)) := by
      calc Ξ₀ᴴ * (s * Ξ₀) = Ξ₀ᴴ * G * (s * Ξ₀) := by rw [hΞ₀G]
        _ = Ξ₀ᴴ * (G * (s * Ξ₀)) := Matrix.mul_assoc _ _ _
        _ = -(Ξ₀ᴴ * (s * Ξ₀)) := by rw [hGsΞ₀, Matrix.mul_neg]
    ext a b
    have h := congrFun (congrFun e a) b
    rw [Matrix.neg_apply] at h
    rw [Matrix.zero_apply]
    linear_combination (1 / 2 : ℂ) * h
  have hsodd' : (s * Ξ₀)ᴴ * Ξ₀ = 0 := by
    rw [conjTranspose_mul, hsH, Matrix.mul_assoc]
    have e := congrArg Matrix.conjTranspose hsodd
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hsH, conjTranspose_zero,
      Matrix.mul_assoc] at e
  have hss : (s * Ξ₀)ᴴ * (s * Ξ₀) = 1 := by
    rw [conjTranspose_mul, hsH, Matrix.mul_assoc, ← Matrix.mul_assoc s, hs2, Matrix.one_mul, hΞ₀]
  have hΞ : Ξᴴ * Ξ = 1 := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul_fromCols, hΞ₀, hsodd, hsodd',
      hss, Matrix.fromBlocks_one]
  have hcorner : ∀ i j, cornerP L R z i j * Ξ = Ξ * blkDiag bl i j := fun i j => by
    have hsc : s * cornerP L R z i j = cornerP L R z i j * s := by
      rw [cornerP, ← Matrix.mul_assoc, (hsU _ _ _).1, Matrix.mul_assoc, (hsU _ _ _).2, Matrix.mul_assoc]
    have e : cornerP L R z i j * (s * Ξ₀) = s * Ξ₀ * blkDiag bl₀ i j := by
      rw [← Matrix.mul_assoc, ← hsc, Matrix.mul_assoc, hcorner₀, Matrix.mul_assoc]
    ext x k
    rcases k with a | a
    · show (cornerP L R z i j * Ξ₀) x a = (Ξ * blkDiag bl i j) x (Sum.inl a)
      rw [hcorner₀, blkDiag, blkDiag, mul_diagonal, mul_diagonal]
      rfl
    · show (cornerP L R z i j * (s * Ξ₀)) x a = (Ξ * blkDiag bl i j) x (Sum.inr a)
      rw [e, blkDiag, blkDiag, mul_diagonal, mul_diagonal]
      rfl
  -- the span of the corner vectors: the corners
  have hspan₀ : Ξ₀ * Ξ₀ᴴ = (∑ g : Blk × Blk, T (g, z, z)) * halfProj G 0 := by
    rw [cornerVecs_span W fam Sc F hWu.1 hWd, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Fintype.sum_prod_type]
    have e1 : ∀ g₀ : (Blk × Blk) × Fin B × Fin B, (∑ σ : Fin 2, ∑ c : Fin 2,
        if Sc ((g₀, σ), c) then F ((g₀, σ), c) else 0) = if g₀.2 = (z, z) then T g₀ * halfProj G 0 else 0 :=
      fun g₀ => by
        simp only [Sc, Fin.sum_univ_two, hFv]
        by_cases hg : g₀.2 = (z, z)
        · have h1 : ¬((1 : Fin 2) = 0) := by decide
          simp only [hg, h1, and_true, and_false, eq_self_iff_true, ite_true, ite_false, add_zero]
          rw [← Matrix.add_mul, ← Matrix.mul_add, show halfProj u 0 + halfProj u 1 = 1 by
            rw [← hQ.sum, Fin.sum_univ_two], Matrix.mul_one]
        · simp [hg]
    simp only [e1]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single z fun p hp => Finset.sum_eq_zero fun q _ =>
        ite_eq_right fun h => hp (congrArg Prod.fst h),
      Fintype.sum_eq_single z fun q hq => ite_eq_right fun h => hq (congrArg Prod.snd h), ite_eq_left rfl]
  have hsE : s * halfProj G 0 * s = halfProj G 1 := by
    simp only [halfProj, qBitSign_zero, qBitSign_one, one_smul, neg_one_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hs2]
    rw [Matrix.mul_assoc s G s, hGs, Matrix.mul_neg, ← Matrix.mul_assoc, hs2, Matrix.one_mul]
  have hspan : Ξ * Ξᴴ = ∑ i, ∑ j, cornerP L R z i j := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows, conjTranspose_mul,
      hsH, hCsum]
    have hsC : s * ∑ g : Blk × Blk, T (g, z, z) = (∑ g : Blk × Blk, T (g, z, z)) * s := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun g _ => hTs _
    have e2 : s * Ξ₀ * (Ξ₀ᴴ * s) = (∑ g : Blk × Blk, T (g, z, z)) * halfProj G 1 := by
      calc s * Ξ₀ * (Ξ₀ᴴ * s) = s * (Ξ₀ * Ξ₀ᴴ) * s := by simp only [Matrix.mul_assoc]
        _ = s * (∑ g : Blk × Blk, T (g, z, z)) * halfProj G 0 * s := by rw [hspan₀]; simp only [Matrix.mul_assoc]
        _ = (∑ g : Blk × Blk, T (g, z, z)) * (s * halfProj G 0 * s) := by rw [hsC]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hsE]
    rw [hspan₀, e2, ← Matrix.mul_add, show halfProj G 0 + halfProj G 1 = 1 by rw [← hE.sum, Fin.sum_univ_two],
      Matrix.mul_one]
  -- the maps on the corner vectors
  have htΞ₀ : t * Ξ₀ = s * Ξ₀ * diagonal fun k => qBitSign (sec₀ k) := by
    calc t * Ξ₀ = s * (u * Ξ₀) := by
          rw [← hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hts, Matrix.mul_assoc t, hs2, Matrix.mul_one]
      _ = _ := by rw [htsΞ₀, Matrix.mul_assoc]
  have htsΞ₀' : t * (s * Ξ₀) = Ξ₀ * diagonal fun k => qBitSign (sec₀ k) := by rw [← Matrix.mul_assoc, hu, htsΞ₀]
  have hssΞ : s * (s * Ξ₀) = Ξ₀ := by rw [← Matrix.mul_assoc, hs2, Matrix.one_mul]
  have hΞs : Ξᴴ * s * Ξ = Matrix.fromBlocks 0 (diagonal fun _ => 1) (diagonal fun _ => 1) 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_fromCols, hssΞ, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromRows_mul_fromCols, hsodd, hΞ₀, hss, hsodd', diagonal_one]
  have hΞt : Ξᴴ * t * Ξ =
      Matrix.fromBlocks 0 (diagonal fun k => qBitSign (sec₀ k)) (diagonal fun k => qBitSign (sec₀ k)) 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_fromCols, htΞ₀, htsΞ₀', Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromRows_mul_fromCols, ← Matrix.mul_assoc Ξ₀ᴴ, hsodd, ← Matrix.mul_assoc Ξ₀ᴴ Ξ₀, hΞ₀,
      ← Matrix.mul_assoc (s * Ξ₀)ᴴ (s * Ξ₀), hss, ← Matrix.mul_assoc (s * Ξ₀)ᴴ Ξ₀, hsodd', Matrix.zero_mul,
      Matrix.one_mul]
  have hΞG : Ξᴴ * G * Ξ = Matrix.fromBlocks 1 0 0 (-1) := by
    rw [Matrix.mul_assoc, Matrix.mul_fromCols, hGΞ₀, hGsΞ₀, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromRows_mul_fromCols, hΞ₀, Matrix.mul_neg, hsodd, neg_zero, hsodd', Matrix.mul_neg, hss]
  -- the coherent basis
  have hΞa : ∀ x k, Ξ x k ∈ algNum := fun x k => by
    rcases k with a | a
    · exact cornerVecs_alg W fam Sc hWa x a
    · exact mul_alg hsa (fun y b => cornerVecs_alg W fam Sc hWa y b) x a
  let E : Matrix α ((κ₀ ⊕ κ₀) × Fin B × Fin B) ℂ := unitBasis L R bl Ξ z
  have hE1 : Eᴴ * E = 1 := unitBasis_conjTranspose_mul bl Ξ z hU hΞ hcorner
  have hE2 : E * Eᴴ = 1 := unitBasis_mul_conjTranspose bl Ξ z hU hcorner hspan
  let e : α ≃ (κ₀ ⊕ κ₀) × Fin B × Fin B := Fintype.equivOfCardEq (card_eq_of_unitary E hE1 hE2).symm
  have hEalg : ∀ x t, E x t ∈ algNum := fun x t => unitBasis_alg bl Ξ z hLa hRa hΞa x t
  have hbl : ∀ x x', (qVecOf (e x).1).1 = (qVecOf (e x').1).1 → bl (e x).1 = bl (e x').1 := fun x x' h => by
    show bl₀ (qVecOf (e x).1) = bl₀ (qVecOf (e x').1)
    rw [Subtype.ext h]
  refine ⟨basisGauge E e, fun x => bl (e x).1, fun x => (e x).2.1, fun x => (e x).2.2, fun x => (qVecOf (e x).1).1,
    fun x => qBitOf (e x).1, fun x => sec₀ (qVecOf (e x).1), basisGauge_unitary E e hE1 hE2,
    basisGauge_alg E e hEalg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x x' _ hr hc hn hb
    exact e.injective (Prod.ext (qVecOf_qBitOf_inj (Subtype.ext hn) hb) (Prod.ext hr hc))
  · intro x x' hn
    refine ⟨hbl x x' hn, ?_⟩
    show sec₀ (qVecOf (e x).1) = sec₀ (qVecOf (e x').1)
    rw [Subtype.ext hn]
  · intro x r q c
    fin_cases c
    · refine ⟨e.symm (Sum.inl (qVecOf (e x).1), r, q), ?_, ?_, ?_, ?_⟩ <;> simp [qVecOf, qBitOf]
    · refine ⟨e.symm (Sum.inr (qVecOf (e x).1), r, q), ?_, ?_, ?_, ?_⟩ <;> simp [qVecOf, qBitOf]
  · intro i r q
    rw [basisGauge_conj, unitBasis_left bl Ξ z hU hΞ hcorner]
    ext x' x
    simp only [submatrix_apply, Matrix.of_apply]
    refine if_congr ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, by rw [h3], by rw [h3], h4, h5⟩,
      fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, qVecOf_qBitOf_inj (Subtype.ext h3) h4, h5, h6⟩⟩ rfl rfl
  · intro i r q
    rw [basisGauge_conj, unitBasis_right bl Ξ z hU hΞ hcorner]
    ext x' x
    simp only [submatrix_apply, Matrix.of_apply]
    refine if_congr ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, by rw [h3], by rw [h3], h4, h5⟩,
      fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, qVecOf_qBitOf_inj (Subtype.ext h3) h4, h5, h6⟩⟩ rfl rfl
  · rw [basisGauge_conj]
    ext x' x
    rw [submatrix_apply, unitBasis_conj_comm bl Ξ z hU hcorner s hsU, hΞs, fromBlocks_toggle_apply, Matrix.of_apply]
    by_cases hc : (qVecOf (e x').1).1 = (qVecOf (e x).1).1 ∧ qBitOf (e x').1 = qBitOf (e x).1 + 1 ∧
        (e x').2.1 = (e x).2.1 ∧ (e x').2.2 = (e x).2.2
    · rw [ite_eq_left hc, ite_eq_left ⟨hbl x' x hc.1, Prod.ext hc.2.2.1 hc.2.2.2⟩,
        ite_eq_left ⟨Subtype.ext hc.1, hc.2.1⟩]
    · rw [ite_eq_right hc]
      split_ifs with h1 h2
      · exact absurd ⟨congrArg Subtype.val h2.1, h2.2, congrArg Prod.fst h1.2, congrArg Prod.snd h1.2⟩ hc
      · rfl
      · rfl
  · rw [basisGauge_conj]
    ext x' x
    rw [submatrix_apply, unitBasis_conj_comm bl Ξ z hU hcorner t htU, hΞt, fromBlocks_toggle_apply, Matrix.of_apply]
    by_cases hc : (qVecOf (e x').1).1 = (qVecOf (e x).1).1 ∧ qBitOf (e x').1 = qBitOf (e x).1 + 1 ∧
        (e x').2.1 = (e x).2.1 ∧ (e x').2.2 = (e x).2.2
    · rw [ite_eq_left hc, ite_eq_left ⟨hbl x' x hc.1, Prod.ext hc.2.2.1 hc.2.2.2⟩,
        ite_eq_left ⟨Subtype.ext hc.1, hc.2.1⟩]
    · rw [ite_eq_right hc]
      split_ifs with h1 h2
      · exact absurd ⟨congrArg Subtype.val h2.1, h2.2, congrArg Prod.fst h1.2, congrArg Prod.snd h1.2⟩ hc
      · rfl
      · rfl
  · rw [basisGauge_conj]
    ext x' x
    rw [submatrix_apply, unitBasis_conj_comm bl Ξ z hU hcorner G hGU, hΞG, fromBlocks_sign_apply, diagonal_apply]
    by_cases hx : x' = x
    · subst hx
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hx]
      split_ifs with h1 h2
      · exact absurd (e.injective (Prod.ext h2 h1.2)) hx
      · rfl
      · rfl

end QExists

section QExistsP

variable {α : Type} [Fintype α] [DecidableEq α] {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {L R : Blk → Fin B → Fin B → Matrix α α ℂ} {P : Matrix α α ℂ}

/-- **A coherent matrix-unit basis with the bit coordinates of type Q on a projection** (Section 17, Clifford
summands): for units resolving a projection `P`, two commuting self-adjoint maps `t`, `s` squaring to `P`, absorbing
it and commuting with the units, odd for a self-adjoint involutive grading `G` commuting with the units and `P`, all
algebraic: on the live coordinates (the range of `P`) the coherent basis of `exists_unitBasisQ` on the compressed
space, on the dead ones an algebraic orthonormal basis of the complement diagonalizing `G`. The
units move the indices of the live coordinates, `P` is the indicator of the live coordinates,
`s` toggles the bit of the live coordinates, `t` toggles it with the sign of the sector, and `G` is the sign of the
bit of every coordinate. -/
theorem exists_unitBasisXQ [Nonempty Blk] [NeZero B] (hU : UnitRelationsP L R P)
    (hLa : ∀ i p q a b, L i p q a b ∈ algNum) (hRa : ∀ i p q a b, R i p q a b ∈ algNum) (t s G : Matrix α α ℂ)
    (htH : tᴴ = t) (hsH : sᴴ = s) (hGH : Gᴴ = G) (ht2 : t * t = P) (hs2 : s * s = P) (hG2 : G * G = 1)
    (htP : t * P = t) (hsP : s * P = s) (hGP : G * P = P * G)
    (hts : t * s = s * t) (hGt : G * t = -(t * G)) (hGs : G * s = -(s * G))
    (htU : ∀ i p q, t * L i p q = L i p q * t ∧ t * R i p q = R i p q * t)
    (hsU : ∀ i p q, s * L i p q = L i p q * s ∧ s * R i p q = R i p q * s)
    (hGU : ∀ i p q, G * L i p q = L i p q * G ∧ G * R i p q = R i p q * G)
    (hta : ∀ a b, t a b ∈ algNum) (hsa : ∀ a b, s a b ∈ algNum) (hGa : ∀ a b, G a b ∈ algNum) :
    ∃ (V : Matrix α α ℂ) (live : α → Bool) (blk : α → Blk × Blk) (row col : α → Fin B) (num : α → α)
      (bit sec : α → Fin 2),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧ (∀ a b, V a b ∈ algNum) ∧
      (∀ x x', blk x = blk x' → row x = row x' → col x = col x' → num x = num x' → bit x = bit x' → x = x') ∧
      (∀ x x', live x = true → live x' = true → num x = num x' → blk x = blk x' ∧ sec x = sec x') ∧
      (∀ x r q c, live x = true → ∃ x', live x' = true ∧ row x' = r ∧ col x' = q ∧ num x' = num x ∧ bit x' = c) ∧
      (∀ x, live x = false → sec x = 0) ∧
      (∀ x x', live x = true → live x' = false → num x ≠ num x') ∧
      (∀ i r q, V * L i r q * Vᴴ = Matrix.of fun x' x =>
        if live x = true ∧ (blk x).1 = i ∧ row x = q ∧ live x' = true ∧ num x' = num x ∧ bit x' = bit x ∧
          row x' = r ∧ col x' = col x then 1 else 0) ∧
      (∀ i r q, V * R i r q * Vᴴ = Matrix.of fun x' x =>
        if live x = true ∧ (blk x).2 = i ∧ col x = r ∧ live x' = true ∧ num x' = num x ∧ bit x' = bit x ∧
          row x' = row x ∧ col x' = q then 1 else 0) ∧
      V * P * Vᴴ = diagonal (fun x => if live x = true then 1 else 0) ∧
      V * s * Vᴴ = Matrix.of (fun x' x => if live x = true ∧ live x' = true ∧ num x' = num x ∧
        bit x' = bit x + 1 ∧ row x' = row x ∧ col x' = col x then 1 else 0) ∧
      V * t * Vᴴ = Matrix.of (fun x' x => if live x = true ∧ live x' = true ∧ num x' = num x ∧
        bit x' = bit x + 1 ∧ row x' = row x ∧ col x' = col x then qBitSign (sec x) else 0) ∧
      V * G * Vᴴ = diagonal fun x => qBitSign (bit x) := by
  classical
  have hPa : ∀ a b, P a b ∈ algNum := fun a b => by
    rw [← hU.sumL]
    simp only [Matrix.sum_apply]
    exact sum_mem fun i _ => sum_mem fun p _ => hLa i p p a b
  have hPH := hU.P_herm
  have hPP := hU.P_idem
  have hPt : P * t = t := by
    have h := congrArg Matrix.conjTranspose htP
    rwa [conjTranspose_mul, hPH, htH] at h
  have hPs : P * s = s := by
    have h := congrArg Matrix.conjTranspose hsP
    rwa [conjTranspose_mul, hPH, hsH] at h
  -- the live projection and the two parts of its complement by the grading
  have hE := isResolution_halfProj G hGH hG2
  have hGEc : ∀ c, P * halfProj G c = halfProj G c * P := fun c => halfProj_comm G P hGP.symm c
  let T : Option (Fin 2) → Matrix α α ℂ := fun g => Option.elim g P fun c => (1 - P) * halfProj G c
  have hTres : ProjResolution T := by
    have h1P : ProjResolution fun b : Bool => cond b P (1 - P) := by
      refine ⟨fun b => ?_, fun b => ?_, fun b b' hb => ?_, ?_⟩
      · cases b
        · show (1 - P)ᴴ = 1 - P
          rw [conjTranspose_sub, conjTranspose_one, hPH]
        · exact hPH
      · cases b
        · show (1 - P) * (1 - P) = 1 - P
          rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
        · exact hPP
      · cases b <;> cases b'
        · exact absurd rfl hb
        · show (1 - P) * P = 0
          rw [sub_mul, one_mul, hPP, sub_self]
        · show P * (1 - P) = 0
          rw [mul_sub, mul_one, hPP, sub_self]
        · exact absurd rfl hb
      · rw [Fintype.sum_bool]
        show P + (1 - P) = 1
        rw [add_sub_cancel]
    have hm := h1P.mul hE fun b c => by
      cases b
      · show (1 - P) * halfProj G c = halfProj G c * (1 - P)
        rw [sub_mul, mul_sub, one_mul, mul_one, hGEc]
      · exact hGEc c
    refine ⟨fun g => ?_, fun g => ?_, fun g g' hg => ?_, ?_⟩
    · rcases g with _ | c
      · exact hPH
      · exact hm.herm (false, c)
    · rcases g with _ | c
      · exact hPP
      · exact hm.idem (false, c)
    · rcases g with _ | c <;> rcases g' with _ | c'
      · exact absurd rfl hg
      · show P * ((1 - P) * halfProj G c') = 0
        rw [← Matrix.mul_assoc, mul_sub, mul_one, hPP, sub_self, Matrix.zero_mul]
      · show (1 - P) * halfProj G c * P = 0
        rw [Matrix.mul_assoc, ← hGEc, ← Matrix.mul_assoc, sub_mul, one_mul, hPP, sub_self, Matrix.zero_mul]
      · exact hm.orth (false, c) (false, c') fun h => hg (by rw [(Prod.mk.inj h).2])
    · rw [Fintype.sum_option]
      show P + ∑ c, (1 - P) * halfProj G c = 1
      rw [← Matrix.mul_sum, hE.sum, Matrix.mul_one, add_sub_cancel]
  have hTa : ∀ g a b, T g a b ∈ algNum := fun g a b => by
    rcases g with _ | c
    · exact hPa a b
    · refine mul_alg (fun a b => ?_) (halfProj_alg G hGa c) a b
      rw [Matrix.sub_apply, Matrix.one_apply]
      exact sub_mem (by split_ifs <;> simp) (hPa a b)
  obtain ⟨W, famW, hWu, hWd, hWa⟩ := exists_algDiag T hTres.herm hTres.idem hTres.orth hTres.sum hTa
  let Ξ : Matrix α {x : α // famW x = none} ℂ := cornerVecs W famW fun g => g = none
  let D : Matrix α {x : α // ¬famW x = none} ℂ := cornerVecs W famW fun g => ¬g = none
  have hΞ1 : Ξᴴ * Ξ = 1 := cornerVecs_orth _ _ _ hWu.2
  have hD1 : Dᴴ * D = 1 := cornerVecs_orth _ _ _ hWu.2
  have hΞ2 : Ξ * Ξᴴ = P :=
    (cornerVecs_span W famW (fun g => g = none) T hWu.1 hWd).trans (by
      rw [Fintype.sum_option]
      simp [T])
  have hD2 : D * Dᴴ = 1 - P := by
    refine (cornerVecs_span W famW (fun g => ¬g = none) T hWu.1 hWd).trans ?_
    rw [Fintype.sum_option]
    simp only [T, not_true_eq_false, ite_false, zero_add, reduceCtorEq, not_false_eq_true, ite_true,
      Option.elim_some]
    rw [← Matrix.mul_sum, hE.sum, Matrix.mul_one]
  let dbit : {x : α // ¬famW x = none} → Fin 2 := fun k => (famW k.1).getD 0
  have hGD : G * D = D * diagonal fun k => qBitSign (dbit k) := by
    refine cornerVecs_mul_of W famW (fun g => ¬g = none) T hWu.1 hWd G (fun g => qBitSign (g.getD 0)) fun g hg => ?_
    rcases g with _ | c
    · exact absurd rfl hg
    · show G * ((1 - P) * halfProj G c) = qBitSign c • ((1 - P) * halfProj G c)
      have hG1 : G * (1 - P) = (1 - P) * G := by rw [mul_sub, sub_mul, mul_one, one_mul, hGP]
      rw [← Matrix.mul_assoc, hG1, Matrix.mul_assoc, mul_halfProj G hG2, Matrix.mul_smul]
  have hPD : P * D = 0 := by
    have h0 : P * (D * Dᴴ) = 0 := by rw [hD2, mul_sub, mul_one, hPP, sub_self]
    calc P * D = P * (D * Dᴴ) * D := by rw [Matrix.mul_assoc P, Matrix.mul_assoc D, hD1, Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  have hDP : Dᴴ * P = 0 := by
    rw [← hPH, ← conjTranspose_mul, hPD, conjTranspose_zero]
  have hΞD : Ξᴴ * D = 0 := by
    calc Ξᴴ * D = Ξᴴ * Ξ * Ξᴴ * D := by rw [hΞ1, Matrix.one_mul]
      _ = Ξᴴ * (P * D) := by rw [← hΞ2]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPD, Matrix.mul_zero]
  have hDΞ : Dᴴ * Ξ = 0 := by
    rw [← conjTranspose_conjTranspose Ξ, ← conjTranspose_mul, hΞD, conjTranspose_zero]
  have hPΞ : P * Ξ = Ξ := by rw [← hΞ2, Matrix.mul_assoc, hΞ1, Matrix.mul_one]
  have hΞP : Ξᴴ * P = Ξᴴ := by rw [← hPH, ← conjTranspose_mul, hPΞ]
  have hΞPΞ : Ξᴴ * P * Ξ = 1 := by rw [hΞP, hΞ1]
  have hΞa : ∀ x k, Ξ x k ∈ algNum := fun x k => cornerVecs_alg W famW (fun g => g = none) hWa x k
  have hDa : ∀ x k, D x k ∈ algNum := fun x k => cornerVecs_alg W famW (fun g => ¬g = none) hWa x k
  -- the compressed data
  have hmid : ∀ X Y : Matrix α α ℂ, Ξᴴ * X * Ξ * (Ξᴴ * Y * Ξ) = Ξᴴ * (X * P * Y) * Ξ := fun X Y => by
    rw [← hΞ2]
    simp only [Matrix.mul_assoc]
  have hU' := hU.compress Ξ hΞ1 hΞ2
  have hconjA : ∀ (M : Matrix α α ℂ), (∀ a b, M a b ∈ algNum) → ∀ a b, (Ξᴴ * M * Ξ) a b ∈ algNum :=
    fun M hM a b => by
      simp only [Matrix.mul_apply, conjTranspose_apply]
      exact sum_mem fun c _ => mul_mem (sum_mem fun d _ => mul_mem (star_mem_algNum (hΞa d a)) (hM d c))
        (hΞa c b)
  have hcU : ∀ M : Matrix α α ℂ, (∀ i p q, M * L i p q = L i p q * M ∧ M * R i p q = R i p q * M) →
      M * P = P * M → ∀ i p q, Ξᴴ * M * Ξ * (Ξᴴ * L i p q * Ξ) = Ξᴴ * L i p q * Ξ * (Ξᴴ * M * Ξ) ∧
        Ξᴴ * M * Ξ * (Ξᴴ * R i p q * Ξ) = Ξᴴ * R i p q * Ξ * (Ξᴴ * M * Ξ) := fun M hM hMP i p q => by
    refine ⟨?_, ?_⟩
    · rw [hmid, hmid, hMP, Matrix.mul_assoc P, (hM i p q).1, ← Matrix.mul_assoc P, hU.P_mulL, hU.mulL_P]
    · rw [hmid, hmid, hMP, Matrix.mul_assoc P, (hM i p q).2, ← Matrix.mul_assoc P, hU.P_mulR, hU.mulR_P]
  have htPc : t * P = P * t := by rw [htP, hPt]
  have hsPc : s * P = P * s := by rw [hsP, hPs]
  obtain ⟨V', blk', row', col', num', bit', sec', hV'u, hV'a, hV'i, hV'n, hV'pos, hV'l, hV'R, hV's, hV't, hV'G⟩ :=
    exists_unitBasisQ hU' (fun i p q => hconjA (L i p q) (hLa i p q)) (fun i p q => hconjA (R i p q) (hRa i p q)) 0
      (Ξᴴ * t * Ξ) (Ξᴴ * s * Ξ) (Ξᴴ * G * Ξ)
      (by rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, htH, Matrix.mul_assoc])
      (by rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hsH, Matrix.mul_assoc])
      (by rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hGH, Matrix.mul_assoc])
      (by rw [hmid, htP, ht2, hΞPΞ]) (by rw [hmid, hsP, hs2, hΞPΞ])
      (by rw [hmid, hGP, Matrix.mul_assoc P, hG2, Matrix.mul_one, hΞPΞ])
      (by rw [hmid, hmid, htP, hsP, hts])
      (by rw [hmid, hmid, hGP, Matrix.mul_assoc P, hGt, Matrix.mul_neg, ← Matrix.mul_assoc, hPt, htP, Matrix.mul_neg,
        Matrix.neg_mul])
      (by rw [hmid, hmid, hGP, Matrix.mul_assoc P, hGs, Matrix.mul_neg, ← Matrix.mul_assoc, hPs, hsP, Matrix.mul_neg,
        Matrix.neg_mul])
      (hcU t htU htPc) (hcU s hsU hsPc) (hcU G hGU hGP) (hconjA t hta) (hconjA s hsa) (hconjA G hGa)
  -- the gauge: the coherent basis on the live coordinates, the basis of the complement on the dead ones
  let pL : α → Prop := fun x => famW x = none
  let eS : α ≃ {x : α // pL x} ⊕ {x : α // ¬pL x} := (Equiv.sumCompl pL).symm
  let M : Matrix ({x : α // pL x} ⊕ {x : α // ¬pL x}) α ℂ := Matrix.fromRows (V' * Ξᴴ) Dᴴ
  let Vg : Matrix α α ℂ := M.submatrix eS id
  have hsub : ∀ X : Matrix α α ℂ, Vg * X * Vgᴴ = (M * X * Mᴴ).submatrix eS eS := fun X => by
    ext a b
    simp only [Vg, Matrix.mul_apply, submatrix_apply, conjTranspose_apply, id]
  have hblk : ∀ X : Matrix α α ℂ, M * X * Mᴴ = Matrix.fromBlocks (V' * (Ξᴴ * X * Ξ) * V'ᴴ) (V' * Ξᴴ * X * D)
      (Dᴴ * X * (V' * Ξᴴ)ᴴ) (Dᴴ * X * D) := fun X => by
    simp only [M]
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromRows_mul,
      Matrix.fromRows_mul_fromCols, conjTranspose_conjTranspose]
    refine congrArg (fun A => Matrix.fromBlocks A (V' * Ξᴴ * X * D) (Dᴴ * X * (V' * Ξᴴ)ᴴ) (Dᴴ * X * D)) ?_
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have epos : ∀ x (h : pL x), eS x = Sum.inl ⟨x, h⟩ := fun x h => Equiv.sumCompl_symm_apply_of_pos (p := pL) h
  have eneg : ∀ x (h : ¬pL x), eS x = Sum.inr ⟨x, h⟩ := fun x h => Equiv.sumCompl_symm_apply_of_neg (p := pL) h
  have hentry : ∀ (X : Matrix α α ℂ) (x' x : α), (Vg * X * Vgᴴ) x' x =
      if h' : pL x' then (if h : pL x then (V' * (Ξᴴ * X * Ξ) * V'ᴴ) ⟨x', h'⟩ ⟨x, h⟩
        else (V' * Ξᴴ * X * D) ⟨x', h'⟩ ⟨x, h⟩)
      else (if h : pL x then (Dᴴ * X * (V' * Ξᴴ)ᴴ) ⟨x', h'⟩ ⟨x, h⟩ else (Dᴴ * X * D) ⟨x', h'⟩ ⟨x, h⟩) := by
    intro X x' x
    rw [hsub, submatrix_apply, hblk]
    by_cases h' : pL x' <;> by_cases h : pL x
    · rw [epos x' h', epos x h, dite_eq_left h', dite_eq_left h, Matrix.fromBlocks_apply₁₁]
    · rw [epos x' h', eneg x h, dite_eq_left h', dite_eq_right h, Matrix.fromBlocks_apply₁₂]
    · rw [eneg x' h', epos x h, dite_eq_right h', dite_eq_left h, Matrix.fromBlocks_apply₂₁]
    · rw [eneg x' h', eneg x h, dite_eq_right h', dite_eq_right h, Matrix.fromBlocks_apply₂₂]
  have hzR : ∀ X : Matrix α α ℂ, X * D = 0 → V' * Ξᴴ * X * D = 0 := fun X h => by
    rw [Matrix.mul_assoc, h, Matrix.mul_zero]
  have hzL : ∀ X : Matrix α α ℂ, Dᴴ * X = 0 → Dᴴ * X * (V' * Ξᴴ)ᴴ = 0 := fun X h => by
    rw [h, Matrix.zero_mul]
  have hzD : ∀ X : Matrix α α ℂ, Dᴴ * X = 0 → Dᴴ * X * D = 0 := fun X h => by
    rw [h, Matrix.zero_mul]
  have hkill : ∀ X : Matrix α α ℂ, X * P = X → P * X = X → X * D = 0 ∧ Dᴴ * X = 0 := fun X h1 h2 =>
    ⟨by rw [← h1, Matrix.mul_assoc, hPD, Matrix.mul_zero], by rw [← h2, ← Matrix.mul_assoc, hDP, Matrix.zero_mul]⟩
  -- the data of the coordinates
  obtain ⟨blk, hblkL⟩ : ∃ blk : α → Blk × Blk, ∀ x (h : pL x), blk x = blk' ⟨x, h⟩ :=
    ⟨fun x => if h : pL x then blk' ⟨x, h⟩ else (Classical.arbitrary Blk, Classical.arbitrary Blk),
      fun x h => dite_eq_left h⟩
  obtain ⟨row, hrowL⟩ : ∃ row : α → Fin B, ∀ x (h : pL x), row x = row' ⟨x, h⟩ :=
    ⟨fun x => if h : pL x then row' ⟨x, h⟩ else 0, fun x h => dite_eq_left h⟩
  obtain ⟨col, hcolL⟩ : ∃ col : α → Fin B, ∀ x (h : pL x), col x = col' ⟨x, h⟩ :=
    ⟨fun x => if h : pL x then col' ⟨x, h⟩ else 0, fun x h => dite_eq_left h⟩
  obtain ⟨num, hnumL, hnumD⟩ : ∃ num : α → α, (∀ x (h : pL x), num x = (num' ⟨x, h⟩).1) ∧
      ∀ x, ¬pL x → num x = x :=
    ⟨fun x => if h : pL x then (num' ⟨x, h⟩).1 else x, fun x h => dite_eq_left h, fun x h => dite_eq_right h⟩
  obtain ⟨bit, hbitL, hbitD⟩ : ∃ bit : α → Fin 2, (∀ x (h : pL x), bit x = bit' ⟨x, h⟩) ∧
      ∀ x (h : ¬pL x), bit x = dbit ⟨x, h⟩ :=
    ⟨fun x => if h : pL x then bit' ⟨x, h⟩ else dbit ⟨x, h⟩, fun x h => dite_eq_left h, fun x h => dite_eq_right h⟩
  obtain ⟨sec, hsecL, hsecD⟩ : ∃ sec : α → Fin 2, (∀ x (h : pL x), sec x = sec' ⟨x, h⟩) ∧
      ∀ x, ¬pL x → sec x = 0 :=
    ⟨fun x => if h : pL x then sec' ⟨x, h⟩ else 0, fun x h => dite_eq_left h, fun x h => dite_eq_right h⟩
  have hlive : ∀ x, decide (pL x) = true ↔ pL x := fun x => decide_eq_true_iff
  have hnumEq : ∀ x' x (h' : pL x') (h : pL x), num x' = num x ↔ num' ⟨x', h'⟩ = num' ⟨x, h⟩ := fun x' x h' h => by
    rw [hnumL x' h', hnumL x h]
    exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  refine ⟨Vg, fun x => decide (pL x), blk, row, col, num, bit, sec, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · -- orthonormal columns
    simp only [Vg]
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
    simp only [M]
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
      conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, hD2]
    calc Ξ * V'ᴴ * (V' * Ξᴴ) + (1 - P) = Ξ * (V'ᴴ * V') * Ξᴴ + (1 - P) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV'u.1, Matrix.mul_one, hΞ2, add_sub_cancel]
  · -- orthonormal rows
    have h := hsub 1
    rw [Matrix.mul_one, Matrix.mul_one] at h
    rw [h, show M * Mᴴ = M * (1 : Matrix α α ℂ) * Mᴴ by rw [Matrix.mul_one], hblk]
    simp only [Matrix.mul_one]
    rw [hΞ1, Matrix.mul_one, hV'u.2,
      show V' * Ξᴴ * D = 0 by rw [Matrix.mul_assoc, hΞD, Matrix.mul_zero],
      show Dᴴ * (V' * Ξᴴ)ᴴ = 0 by rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, hDΞ,
        Matrix.zero_mul], hD1, Matrix.fromBlocks_one, submatrix_one_equiv]
  · -- algebraic
    intro a b
    show Matrix.fromRows (V' * Ξᴴ) Dᴴ (eS a) b ∈ algNum
    rcases eS a with k | d
    · rw [Matrix.fromRows_apply_inl, Matrix.mul_apply]
      exact sum_mem fun c _ => mul_mem (hV'a k c) (star_mem_algNum (hΞa b c))
    · rw [Matrix.fromRows_apply_inr, conjTranspose_apply]
      exact star_mem_algNum (hDa b d)
  · -- the data determine the coordinates
    intro x x' hb hr hc hn hbt
    by_cases h : pL x
    · by_cases h' : pL x'
      · rw [hblkL x h, hblkL x' h'] at hb
        rw [hrowL x h, hrowL x' h'] at hr
        rw [hcolL x h, hcolL x' h'] at hc
        rw [hbitL x h, hbitL x' h'] at hbt
        exact congrArg Subtype.val (hV'i _ _ hb hr hc ((hnumEq x x' h h').1 hn) hbt)
      · rw [hnumL x h, hnumD x' h'] at hn
        exact absurd (hn ▸ (num' ⟨x, h⟩).2) h'
    · by_cases h' : pL x'
      · rw [hnumD x h, hnumL x' h'] at hn
        exact absurd (hn.symm ▸ (num' ⟨x', h'⟩).2) h
      · rw [hnumD x h, hnumD x' h'] at hn
        exact hn
  · -- the corner vector fixes the blocks and the sector
    intro x x' hl hl' hn
    have h := (hlive x).1 hl
    have h' := (hlive x').1 hl'
    obtain ⟨e1, e2⟩ := hV'n _ _ ((hnumEq x x' h h').1 hn)
    exact ⟨by rw [hblkL x h, hblkL x' h', e1], by rw [hsecL x h, hsecL x' h', e2]⟩
  · -- every position and bit beside a live coordinate
    intro x r q c hl
    have h := (hlive x).1 hl
    obtain ⟨k', h1, h2, h3, h4⟩ := hV'pos ⟨x, h⟩ r q c
    refine ⟨k'.1, (hlive _).2 k'.2, ?_, ?_, ?_, ?_⟩
    · rw [hrowL _ k'.2]; exact h1
    · rw [hcolL _ k'.2]; exact h2
    · exact (hnumEq _ _ k'.2 h).2 h3
    · rw [hbitL _ k'.2]; exact h4
  · -- the sector of a dead coordinate
    intro x hl
    refine hsecD x fun h => ?_
    have hl2 : decide (pL x) = false := hl
    rw [(hlive x).2 h] at hl2
    exact Bool.noConfusion hl2
  · -- live and dead coordinates have different corner vectors
    intro x x' hl hl' hn
    have h := (hlive x).1 hl
    have h' : ¬pL x' := fun h' => by
      have hl2 : decide (pL x') = false := hl'
      rw [(hlive x').2 h'] at hl2
      exact Bool.noConfusion hl2
    rw [hnumL x h, hnumD x' h'] at hn
    exact h' (hn ▸ (num' ⟨x, h⟩).2)
  · -- the left units
    intro i r q
    obtain ⟨k1, k2⟩ := hkill (L i r q) (hU.mulL_P i r q) (hU.P_mulL i r q)
    ext x' x
    rw [hentry, hzR _ k1, hzL _ k2, hzD _ k2, Matrix.of_apply]
    by_cases h' : pL x' <;> by_cases h : pL x
    · rw [dite_eq_left h', dite_eq_left h, hV'l i r q, Matrix.of_apply]
      simp only [hblkL x h, hrowL x h, hrowL x' h', hcolL x h, hcolL x' h', hbitL x h, hbitL x' h',
        hnumEq x' x h' h]
      exact if_congr ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨(hlive x).2 h, a, b, (hlive x').2 h', c, d, e, f⟩,
        fun ⟨_, a, b, _, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩ rfl rfl
    · rw [dite_eq_left h', dite_eq_right h, Matrix.zero_apply]
      exact (ite_eq_right fun hc => h ((hlive x).1 hc.1)).symm
    · rw [dite_eq_right h', dite_eq_left h, Matrix.zero_apply]
      exact (ite_eq_right fun hc => h' ((hlive x').1 hc.2.2.2.1)).symm
    · rw [dite_eq_right h', dite_eq_right h, Matrix.zero_apply]
      exact (ite_eq_right fun hc => h ((hlive x).1 hc.1)).symm
  · -- the right units
    intro i r q
    obtain ⟨k1, k2⟩ := hkill (R i r q) (hU.mulR_P i r q) (hU.P_mulR i r q)
    ext x' x
    rw [hentry, hzR _ k1, hzL _ k2, hzD _ k2, Matrix.of_apply]
    by_cases h' : pL x' <;> by_cases h : pL x
    · rw [dite_eq_left h', dite_eq_left h, hV'R i r q, Matrix.of_apply]
      simp only [hblkL x h, hrowL x h, hrowL x' h', hcolL x h, hcolL x' h', hbitL x h, hbitL x' h',
        hnumEq x' x h' h]
      exact if_congr ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨(hlive x).2 h, a, b, (hlive x').2 h', c, d, e, f⟩,
        fun ⟨_, a, b, _, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩ rfl rfl
    · rw [dite_eq_left h', dite_eq_right h, Matrix.zero_apply]
      exact (ite_eq_right fun hc => h ((hlive x).1 hc.1)).symm
    · rw [dite_eq_right h', dite_eq_left h, Matrix.zero_apply]
      exact (ite_eq_right fun hc => h' ((hlive x').1 hc.2.2.2.1)).symm
    · rw [dite_eq_right h', dite_eq_right h, Matrix.zero_apply]
      exact (ite_eq_right fun hc => h ((hlive x).1 hc.1)).symm
  · -- the projection
    ext x' x
    rw [hentry, hzR _ hPD, hzL _ hDP, hzD _ hDP, hΞPΞ, Matrix.mul_one, hV'u.2, diagonal_apply]
    by_cases h' : pL x' <;> by_cases h : pL x
    · rw [dite_eq_left h', dite_eq_left h, Matrix.one_apply]
      by_cases hx : x' = x
      · subst hx
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left ((hlive x').2 h')]
      · rw [ite_eq_right fun e => hx (congrArg Subtype.val e), ite_eq_right hx]
    · rw [dite_eq_left h', dite_eq_right h, Matrix.zero_apply]
      exact (ite_eq_right fun (e : x' = x) => h (e ▸ h')).symm
    · rw [dite_eq_right h', dite_eq_left h, Matrix.zero_apply]
      exact (ite_eq_right fun (e : x' = x) => h' (e.symm ▸ h)).symm
    · rw [dite_eq_right h', dite_eq_right h, Matrix.zero_apply]
      by_cases hx : x' = x
      · subst hx
        simp [h']
      · simp [hx]
  · -- `s`
    obtain ⟨k1, k2⟩ := hkill s hsP hPs
    ext x' x
    rw [hentry, hzR _ k1, hzL _ k2, hzD _ k2, Matrix.of_apply]
    by_cases h' : pL x' <;> by_cases h : pL x
    · rw [dite_eq_left h', dite_eq_left h, hV's, Matrix.of_apply]
      simp only [hrowL x h, hrowL x' h', hcolL x h, hcolL x' h', hbitL x h, hbitL x' h', hnumEq x' x h' h]
      exact if_congr ⟨fun ⟨a, b, c, d⟩ => ⟨(hlive x).2 h, (hlive x').2 h', a, b, c, d⟩,
        fun ⟨_, _, a, b, c, d⟩ => ⟨a, b, c, d⟩⟩ rfl rfl
    · rw [dite_eq_left h', dite_eq_right h, Matrix.zero_apply]
      exact (ite_eq_right fun hc => h ((hlive x).1 hc.1)).symm
    · rw [dite_eq_right h', dite_eq_left h, Matrix.zero_apply]
      exact (ite_eq_right fun hc => h' ((hlive x').1 hc.2.1)).symm
    · rw [dite_eq_right h', dite_eq_right h, Matrix.zero_apply]
      exact (ite_eq_right fun hc => h ((hlive x).1 hc.1)).symm
  · -- `t`
    obtain ⟨k1, k2⟩ := hkill t htP hPt
    ext x' x
    rw [hentry, hzR _ k1, hzL _ k2, hzD _ k2, Matrix.of_apply]
    by_cases h' : pL x' <;> by_cases h : pL x
    · rw [dite_eq_left h', dite_eq_left h, hV't, Matrix.of_apply]
      simp only [hrowL x h, hrowL x' h', hcolL x h, hcolL x' h', hbitL x h, hbitL x' h', hnumEq x' x h' h,
        hsecL x h]
      exact if_congr ⟨fun ⟨a, b, c, d⟩ => ⟨(hlive x).2 h, (hlive x').2 h', a, b, c, d⟩,
        fun ⟨_, _, a, b, c, d⟩ => ⟨a, b, c, d⟩⟩ rfl rfl
    · rw [dite_eq_left h', dite_eq_right h, Matrix.zero_apply]
      exact (ite_eq_right fun hc => h ((hlive x).1 hc.1)).symm
    · rw [dite_eq_right h', dite_eq_left h, Matrix.zero_apply]
      exact (ite_eq_right fun hc => h' ((hlive x').1 hc.2.1)).symm
    · rw [dite_eq_right h', dite_eq_right h, Matrix.zero_apply]
      exact (ite_eq_right fun hc => h ((hlive x).1 hc.1)).symm
  · -- `G`
    have hDG : Dᴴ * G = (diagonal fun k => qBitSign (dbit k)) * Dᴴ := by
      have e := congrArg Matrix.conjTranspose hGD
      rw [conjTranspose_mul, conjTranspose_mul, hGH, diagonal_conjTranspose] at e
      rw [e]
      congr 2
      funext k
      simp only [Pi.star_apply, qBitSign]
      rw [star_pow, star_neg, star_one]
    ext x' x
    rw [hentry, diagonal_apply]
    by_cases h' : pL x' <;> by_cases h : pL x
    · rw [dite_eq_left h', dite_eq_left h, hV'G, diagonal_apply, hbitL x' h']
      exact if_congr ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩ rfl rfl
    · rw [dite_eq_left h', dite_eq_right h, Matrix.mul_assoc, hGD, ← Matrix.mul_assoc, Matrix.mul_assoc V', hΞD,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
      exact (ite_eq_right fun (e : x' = x) => h (e ▸ h')).symm
    · rw [dite_eq_right h', dite_eq_left h, hDG, Matrix.mul_assoc, conjTranspose_mul, conjTranspose_conjTranspose,
        ← Matrix.mul_assoc Dᴴ, hDΞ, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply]
      exact (ite_eq_right fun (e : x' = x) => h' (e.symm ▸ h)).symm
    · rw [dite_eq_right h', dite_eq_right h, Matrix.mul_assoc, hGD, ← Matrix.mul_assoc, hD1, Matrix.one_mul,
        diagonal_apply,
        hbitD x' h']
      exact if_congr ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩ rfl rfl

end QExistsP

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
