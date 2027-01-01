module

public import SymPlGH.Algebra.SuperPoly.OrthoProj
public import SymPlGH.Paper.Section15PiecesPrintedFamily

/-!
# Lemma 15.75 (T2), the matrix core: the corner double commutant and the transport through one piece

* `IsCornerStarAlg`: a space `𝔅` of matrices closed under products and adjoints, with the unit `P` (a projection with
  `Pb = b = bP` on `𝔅`).
* `corner_doubleCommutant`: **the double commutant in a corner**: an operator `T = PTP` that commutes with every
  `a = PaP` commuting with `𝔅` lies in `𝔅`. The proof amplifies: the orthogonal projection `Q` of the matrices onto
  `𝔅` commutes with the left multiplications by `𝔅`, so its blocks lie in the commutant and commute with `T`; then
  `T = TP = T Q(P) = Q(TP) ∈ 𝔅`.

Paper: Lemma 15.75 (T2), the proof: the transport through one piece.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Kronecker BigOperators ComplexOrder

/-! ### The double commutant in a corner -/

section Corner

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A star algebra in a corner**: a subspace `𝔅` of matrices, closed under products and adjoints, with the unit
`P`, a projection with `Pb = b = bP` for `b ∈ 𝔅`. -/
structure IsCornerStarAlg (B : Submodule ℂ (Matrix V V ℂ)) (P : Matrix V V ℂ) : Prop where
  unit_mem : P ∈ B
  unit_star : Pᴴ = P
  unit_idem : P * P = P
  mul_mem : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B
  star_mem : ∀ b ∈ B, bᴴ ∈ B
  left_unit : ∀ b ∈ B, P * b = b
  right_unit : ∀ b ∈ B, b * P = b

/-- A matrix as a vector on the pairs of indices. -/
def matVec (M : Matrix V V ℂ) : V × V → ℂ := fun p => M p.1 p.2

/-- A vector on the pairs of indices as a matrix. -/
def vecMat (f : V × V → ℂ) : Matrix V V ℂ := Matrix.of fun a b => f (a, b)

@[simp] theorem vecMat_matVec (M : Matrix V V ℂ) : vecMat (matVec M) = M := by
  ext a b; rfl

@[simp] theorem matVec_vecMat (f : V × V → ℂ) : matVec (vecMat f) = f := by
  funext p; rfl

/-- The subspace of vectors of the matrices of `𝔅`. -/
def vecSub (B : Submodule ℂ (Matrix V V ℂ)) : Submodule ℂ (V × V → ℂ) where
  carrier := {f | vecMat f ∈ B}
  add_mem' {f g} hf hg := by
    have : vecMat (f + g) = vecMat f + vecMat g := by ext a b; rfl
    show vecMat (f + g) ∈ B
    rw [this]; exact B.add_mem hf hg
  zero_mem' := by
    have : vecMat (0 : V × V → ℂ) = 0 := by ext a b; rfl
    show vecMat (0 : V × V → ℂ) ∈ B
    rw [this]; exact B.zero_mem
  smul_mem' c {f} hf := by
    have : vecMat (c • f) = c • vecMat f := by ext a b; rfl
    show vecMat (c • f) ∈ B
    rw [this]; exact B.smul_mem c hf

theorem mem_vecSub {B : Submodule ℂ (Matrix V V ℂ)} {f : V × V → ℂ} : f ∈ vecSub B ↔ vecMat f ∈ B := Iff.rfl

/-- The left multiplication by a matrix, on the vectors of the matrices. -/
def matLeftMulVec (a : Matrix V V ℂ) : (V × V → ℂ) →ₗ[ℂ] (V × V → ℂ) where
  toFun f := matVec (a * vecMat f)
  map_add' f g := by
    funext p
    simp only [matVec, vecMat, Matrix.mul_apply, Matrix.of_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext p
    simp only [matVec, vecMat, Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem vecMat_matLeftMulVec (a : Matrix V V ℂ) (f : V × V → ℂ) : vecMat (matLeftMulVec a f) = a * vecMat f := by
  ext x y; rfl

theorem herm_matLeftMulVec (a : Matrix V V ℂ) (f g : V × V → ℂ) :
    SymPlGH.Algebra.SuperPoly.herm (matLeftMulVec a f) g = SymPlGH.Algebra.SuperPoly.herm f (matLeftMulVec aᴴ g) := by
  simp only [SymPlGH.Algebra.SuperPoly.herm, matLeftMulVec, LinearMap.coe_mk, AddHom.coe_mk, matVec, vecMat,
    Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, star_sum, star_mul,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => by ring

variable {B : Submodule ℂ (Matrix V V ℂ)} {P : Matrix V V ℂ}

/-- The orthogonal projection onto `𝔅`, read on the matrices. -/
def cornerOrthProj (B : Submodule ℂ (Matrix V V ℂ)) (x : Matrix V V ℂ) : Matrix V V ℂ :=
  vecMat (SymPlGH.Algebra.SuperPoly.projOnto (vecSub B) (matVec x))

theorem cornerOrthProj_mem (x : Matrix V V ℂ) : cornerOrthProj B x ∈ B :=
  SymPlGH.Algebra.SuperPoly.projOnto_mem (vecSub B) (matVec x)

theorem cornerOrthProj_eq_self {x : Matrix V V ℂ} (hx : x ∈ B) : cornerOrthProj B x = x := by
  unfold cornerOrthProj
  rw [SymPlGH.Algebra.SuperPoly.projOnto_eq_self (show matVec x ∈ vecSub B by simpa [mem_vecSub] using hx),
    vecMat_matVec]

theorem cornerOrthProj_add (x y : Matrix V V ℂ) : cornerOrthProj B (x + y) = cornerOrthProj B x + cornerOrthProj B y := by
  unfold cornerOrthProj
  have : matVec (x + y) = matVec x + matVec y := by funext p; rfl
  rw [this, map_add]
  ext a b; rfl

theorem cornerOrthProj_smul (c : ℂ) (x : Matrix V V ℂ) : cornerOrthProj B (c • x) = c • cornerOrthProj B x := by
  unfold cornerOrthProj
  have : matVec (c • x) = c • matVec x := by funext p; rfl
  rw [this, map_smul]
  ext a b; rfl

theorem cornerOrthProj_sum {ι : Type} (s : Finset ι) (f : ι → Matrix V V ℂ) :
    cornerOrthProj B (∑ i ∈ s, f i) = ∑ i ∈ s, cornerOrthProj B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := cornerOrthProj_smul (B := B) 0 0
    simpa using this
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cornerOrthProj_add, ih]

variable (hB : IsCornerStarAlg B P)
include hB

/-- **The projection onto `𝔅` commutes with the left multiplications by `𝔅`.** -/
theorem cornerOrthProj_lmul {b : Matrix V V ℂ} (hb : b ∈ B) (x : Matrix V V ℂ) :
    cornerOrthProj B (b * x) = b * cornerOrthProj B x := by
  have h := SymPlGH.Algebra.SuperPoly.projOnto_comm (B := vecSub B) (B' := vecSub B) (matLeftMulVec b) (matLeftMulVec bᴴ)
    (herm_matLeftMulVec b) (fun f hf => by
      rw [mem_vecSub, vecMat_matLeftMulVec]; exact hB.mul_mem _ hb _ hf)
    (fun f hf => by
      rw [mem_vecSub, vecMat_matLeftMulVec]; exact hB.mul_mem _ (hB.star_mem _ hb) _ hf) (matVec x)
  unfold cornerOrthProj
  have e : matLeftMulVec b (matVec x) = matVec (b * x) := by
    unfold matLeftMulVec; simp
  rw [← e, h, vecMat_matLeftMulVec]

/-- The projection onto `𝔅` does not see the part of the source outside `P`: `Q(x) = Q(Px)`. -/
theorem cornerOrthProj_unit_mul (x : Matrix V V ℂ) : cornerOrthProj B (P * x) = cornerOrthProj B x := by
  have hP := cornerOrthProj_lmul hB hB.unit_mem x
  have hPQ : P * cornerOrthProj B x = cornerOrthProj B x := hB.left_unit _ (cornerOrthProj_mem x)
  -- `Q((1-P)x) = 0`: it is orthogonal to `𝔅`, since `𝔅 = P 𝔅`
  have h0 : cornerOrthProj B (x - P * x) = 0 := by
    have hq : cornerOrthProj B (x - P * x) = cornerOrthProj B x - cornerOrthProj B (P * x) := by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (P * x), cornerOrthProj_add, cornerOrthProj_smul, neg_one_smul, ← sub_eq_add_neg]
    rw [hq, hP, hPQ, sub_self]
  have : x = (x - P * x) + P * x := by abel
  conv_rhs => rw [this, cornerOrthProj_add, h0, zero_add]

omit hB in
/-- The matrix unit `E_{u j}`. -/
theorem single_mul_apply (b : Matrix V V ℂ) (u j : V) :
    b * Matrix.single u j (1 : ℂ) = ∑ t, b t u • Matrix.single t j (1 : ℂ) := by
  ext v w
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hw : j = w
  · subst hw
    simp only [and_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq']
    simp
  · simp [hw]

omit hB in
theorem eq_sum_single (x : Matrix V V ℂ) : x = ∑ u, ∑ j, x u j • Matrix.single u j (1 : ℂ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

/-- **The double commutant in a corner**: an operator `T = PTP` commuting with every `a = PaP` that commutes with
`𝔅` lies in `𝔅`. -/
theorem corner_doubleCommutant {T : Matrix V V ℂ} (hT : P * T * P = T)
    (hcomm : ∀ a : Matrix V V ℂ, P * a * P = a → (∀ b ∈ B, a * b = b * a) → T * a = a * T) : T ∈ B := by
  -- the blocks of `Q`: `Φ_{j j'} v u = Q(E_{u j})(v, j')`
  let Φ : V → V → Matrix V V ℂ := fun j j' => Matrix.of fun v u => cornerOrthProj B (Matrix.single u j (1 : ℂ)) v j'
  have hΦb : ∀ j j', ∀ b ∈ B, Φ j j' * b = b * Φ j j' := by
    intro j j' b hb
    ext v u
    simp only [Φ, Matrix.mul_apply, Matrix.of_apply]
    have h := congrFun (congrFun (cornerOrthProj_lmul hB hb (Matrix.single u j (1 : ℂ))) v) j'
    rw [single_mul_apply, cornerOrthProj_sum] at h
    simp only [cornerOrthProj_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hΦP : ∀ j j', P * Φ j j' * P = Φ j j' := by
    intro j j'
    have hl : P * Φ j j' = Φ j j' := by
      ext v u
      simp only [Φ, Matrix.mul_apply, Matrix.of_apply]
      have := congrFun (congrFun (hB.left_unit _ (cornerOrthProj_mem (B := B) (Matrix.single u j (1 : ℂ)))) v) j'
      rw [Matrix.mul_apply] at this
      exact this
    have hr : Φ j j' * P = Φ j j' := by
      ext v u
      simp only [Φ, Matrix.mul_apply, Matrix.of_apply]
      have h := congrFun (congrFun (cornerOrthProj_unit_mul hB (Matrix.single u j (1 : ℂ))) v) j'
      rw [single_mul_apply, cornerOrthProj_sum] at h
      simp only [cornerOrthProj_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
      rw [← h]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hl, hr]
  have hTΦ : ∀ j j', T * Φ j j' = Φ j j' * T := fun j j' => hcomm _ (hΦP j j') (hΦb j j')
  -- so `T Q(x) = Q(T x)` on the matrix units
  have hTQ : ∀ u j, T * cornerOrthProj B (Matrix.single u j (1 : ℂ)) = cornerOrthProj B (T * Matrix.single u j (1 : ℂ)) := by
    intro u j
    ext v j'
    have e := congrFun (congrFun (hTΦ j j') v) u
    simp only [Φ, Matrix.mul_apply, Matrix.of_apply] at e
    rw [single_mul_apply, cornerOrthProj_sum]
    simp only [cornerOrthProj_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    rw [e]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hTQall : ∀ x, T * cornerOrthProj B x = cornerOrthProj B (T * x) := by
    intro x
    rw [eq_sum_single x, cornerOrthProj_sum, Matrix.mul_sum, Matrix.mul_sum, cornerOrthProj_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [cornerOrthProj_sum, Matrix.mul_sum, Matrix.mul_sum, cornerOrthProj_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cornerOrthProj_smul, Matrix.mul_smul, Matrix.mul_smul, cornerOrthProj_smul, hTQ]
  have hTP : T * P = T := by
    rw [← hT, Matrix.mul_assoc, hB.unit_idem]
  have := hTQall P
  rw [cornerOrthProj_eq_self hB.unit_mem, hTP] at this
  rw [this]
  exact cornerOrthProj_mem _

end Corner

/-! ### Operators beside a lift, and the transport through one piece -/

section OnePiece

variable {V X X' : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] (ρ : (Λ → ℂ) →ₗ[ℂ] Matrix V V ℂ) (Q : Matrix V V ℂ)

/-- **The laws of a right action cut by a projection**: the right action `ρ` of `𝒩` on the piece has a unit, is
closed under products and adjoints, and the projection `Q = eG` of the cut piece commutes with it. -/
structure RightActLaws : Prop where
  unit : ∃ z, ρ z = 1
  mul : ∀ z z', ∃ z'', ρ z * ρ z' = ρ z''
  star : ∀ z, ∃ z', (ρ z)ᴴ = ρ z'
  Qstar : Qᴴ = Q
  Qidem : Q * Q = Q
  Qcomm : ∀ z, Q * ρ z = ρ z * Q

/-- The right action of `𝒩` on the cut piece: the operators `ρ(z) Q`. -/
def cutRange : Submodule ℂ (Matrix V V ℂ) := LinearMap.range ((LinearMap.mulRight ℂ Q) ∘ₗ ρ)

theorem mem_cutRange {b : Matrix V V ℂ} : b ∈ cutRange ρ Q ↔ ∃ z, ρ z * Q = b := by
  simp [cutRange]

variable {ρ Q}

/-- The right action on the cut piece is a star algebra with the unit `Q`. -/
theorem cutRange_corner (h : RightActLaws ρ Q) : IsCornerStarAlg (cutRange ρ Q) Q where
  unit_mem := by
    obtain ⟨z, hz⟩ := h.unit
    exact (mem_cutRange ρ Q).2 ⟨z, by rw [hz, Matrix.one_mul]⟩
  unit_star := h.Qstar
  unit_idem := h.Qidem
  mul_mem a ha b hb := by
    obtain ⟨z, rfl⟩ := (mem_cutRange ρ Q).1 ha
    obtain ⟨z', rfl⟩ := (mem_cutRange ρ Q).1 hb
    obtain ⟨z'', hz''⟩ := h.mul z z'
    refine (mem_cutRange ρ Q).2 ⟨z'', ?_⟩
    rw [← hz'', Matrix.mul_assoc (ρ z) Q, ← Matrix.mul_assoc Q (ρ z') Q, h.Qcomm, Matrix.mul_assoc (ρ z') Q Q, h.Qidem,
      Matrix.mul_assoc]
  star_mem b hb := by
    obtain ⟨z, rfl⟩ := (mem_cutRange ρ Q).1 hb
    obtain ⟨z', hz'⟩ := h.star z
    refine (mem_cutRange ρ Q).2 ⟨z', ?_⟩
    rw [Matrix.conjTranspose_mul, h.Qstar, hz', h.Qcomm]
  left_unit b hb := by
    obtain ⟨z, rfl⟩ := (mem_cutRange ρ Q).1 hb
    rw [← Matrix.mul_assoc, h.Qcomm, Matrix.mul_assoc, h.Qidem]
  right_unit b hb := by
    obtain ⟨z, rfl⟩ := (mem_cutRange ρ Q).1 hb
    rw [Matrix.mul_assoc, h.Qidem]

omit [DecidableEq V] in
/-- The block `(x', x)` of an operator from `V ⊗ X` to `V ⊗ X'`. -/
def sliceBlock (Ψ : Matrix (V × X') (V × X) ℂ) (x' : X') (x : X) : Matrix V V ℂ :=
  Matrix.of fun v w => Ψ (v, x') (w, x)

/-- An operator is the sum of its blocks. -/
theorem eq_sum_blocks (Ψ : Matrix (V × X') (V × X) ℂ) :
    Ψ = ∑ x', ∑ x, sliceBlock Ψ x' x ⊗ₖ Matrix.single x' x (1 : ℂ) := by
  ext ⟨v, y'⟩ ⟨w, y⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply, sliceBlock, Matrix.of_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem sliceBlock_kron_mul (a : Matrix V V ℂ) (Ψ : Matrix (V × X') (V × X) ℂ) (x' : X') (x : X) :
    sliceBlock ((a ⊗ₖ (1 : Matrix X' X' ℂ)) * Ψ) x' x = a * sliceBlock Ψ x' x := by
  ext v w
  simp only [sliceBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single x' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem sliceBlock_mul_kron (a : Matrix V V ℂ) (Ψ : Matrix (V × X') (V × X) ℂ) (x' : X') (x : X) :
    sliceBlock (Ψ * (a ⊗ₖ (1 : Matrix X X ℂ))) x' x = sliceBlock Ψ x' x * a := by
  ext v w
  simp only [sliceBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

variable (ρ Q) in
/-- **The operator `1 ⊗ n` beside a lift**: for a map `n` of left modules of `𝒩 ⊗ X` to `𝒩 ⊗ X'`, with the entries
`n_{x'x} ∈ 𝒩` (it is the right multiplication by them), the operator `∑ ρ(n_{x'x}) Q ⊗ E_{x'x}` of the cut piece
tensored with the lift. -/
def besideR (n : X' → X → (Λ → ℂ)) : Matrix (V × X') (V × X) ℂ :=
  ∑ x', ∑ x, (ρ (n x' x) * Q) ⊗ₖ Matrix.single x' x (1 : ℂ)

theorem sliceBlock_besideR (n : X' → X → (Λ → ℂ)) (x' : X') (x : X) :
    sliceBlock (besideR ρ Q n) x' x = ρ (n x' x) * Q := by
  ext v w
  simp only [besideR, sliceBlock, Matrix.of_apply, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x' (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **An operator on the cut piece beside a lift that commutes with the algebra of the cut piece is `1 ⊗ n`**
(Lemma 15.75, the proof, *the transport through one piece*): an operator `Ψ` of `Q V ⊗ X` to `Q V ⊗ X'` commuting
with `a ⊗ 1` for every operator `a = QaQ` that commutes with the right action is `∑ ρ(n_{x'x}) Q ⊗ E_{x'x}`. -/
theorem eq_besideR_of_comm (h : RightActLaws ρ Q) {Ψ : Matrix (V × X') (V × X) ℂ}
    (hl : (Q ⊗ₖ (1 : Matrix X' X' ℂ)) * Ψ = Ψ) (hr : Ψ * (Q ⊗ₖ (1 : Matrix X X ℂ)) = Ψ)
    (hc : ∀ a : Matrix V V ℂ, Q * a * Q = a → (∀ z, a * ρ z = ρ z * a) →
      Ψ * (a ⊗ₖ (1 : Matrix X X ℂ)) = (a ⊗ₖ (1 : Matrix X' X' ℂ)) * Ψ) :
    ∃ n : X' → X → (Λ → ℂ), Ψ = besideR ρ Q n := by
  have hB := cutRange_corner h
  have hmem : ∀ x' x, sliceBlock Ψ x' x ∈ cutRange ρ Q := by
    intro x' x
    refine corner_doubleCommutant hB ?_ fun a ha hab => ?_
    · rw [← sliceBlock_kron_mul, ← sliceBlock_mul_kron, hl, hr]
    · have hρ : ∀ z, a * ρ z = ρ z * a := by
        intro z
        have hb : ρ z * Q ∈ cutRange ρ Q := (mem_cutRange ρ Q).2 ⟨z, rfl⟩
        have e := hab _ hb
        have haQ : a * Q = a := by rw [← ha, Matrix.mul_assoc, h.Qidem]
        have hQa : Q * a = a := by rw [← ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.Qidem]
        calc a * ρ z = a * Q * ρ z := by rw [haQ]
          _ = a * (ρ z * Q) := by rw [Matrix.mul_assoc, h.Qcomm]
          _ = ρ z * Q * a := e
          _ = ρ z * a := by rw [Matrix.mul_assoc, hQa]
      rw [← sliceBlock_mul_kron, ← sliceBlock_kron_mul, hc a ha hρ]
  choose n hn using fun x' x => (mem_cutRange ρ Q).1 (hmem x' x)
  refine ⟨n, ?_⟩
  conv_lhs => rw [eq_sum_blocks Ψ]
  unfold besideR
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hn]

/-- `1 ⊗ n` is determined by its blocks `ρ(n_{x'x}) Q`. -/
theorem besideR_eq_iff (n n' : X' → X → (Λ → ℂ)) :
    besideR ρ Q n = besideR ρ Q n' ↔ ∀ x' x, ρ (n x' x) * Q = ρ (n' x' x) * Q := by
  constructor
  · intro e x' x
    rw [← sliceBlock_besideR, ← sliceBlock_besideR, e]
  · intro e
    unfold besideR
    exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => by rw [e]

theorem besideR_mul_cut (h : RightActLaws ρ Q) (n : X' → X → (Λ → ℂ)) :
    besideR ρ Q n * (Q ⊗ₖ (1 : Matrix X X ℂ)) = besideR ρ Q n := by
  unfold besideR
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, h.Qidem]

theorem cut_mul_besideR (h : RightActLaws ρ Q) (n : X' → X → (Λ → ℂ)) :
    (Q ⊗ₖ (1 : Matrix X' X' ℂ)) * besideR ρ Q n = besideR ρ Q n := by
  unfold besideR
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, h.Qcomm, Matrix.mul_assoc, h.Qidem]

variable {SX SX' : Type} [Fintype SX] [DecidableEq SX] [Fintype SX'] [DecidableEq SX']

/-- **The transport through one piece** (Lemma 15.75, the proof, (15.tpt-rule)), the matrix core. Let `R_X` and
`R_{X'}` be the passages of two lifts through the cut piece `Q = eG`, partial isometries onto `Q ⊗ 1`
(`R_X R_X^* = Q ⊗ 1`), natural for the operators `a = QaQ` of the cut piece that commute with the right action (they
act on the sources by `act_X a`, `act_{X'} a`, with `R (act a) = (a ⊗ 1) R` and `(act a) R^* = R^* (a ⊗ 1)`), and let
`g ⊗ 1` commute with these actions. Then `Ψ = R_{X'} (g ⊗ 1) R_X^*` is `1 ⊗ n` for a map `n` of left modules, and
`R_{X'} (g ⊗ 1) = (1 ⊗ n) R_X` on the cut `R_X^* R_X`. -/
theorem transport_one_piece (h : RightActLaws ρ Q) (RX : Matrix (V × X) SX ℂ) (RX' : Matrix (V × X') SX' ℂ)
    (gY : Matrix SX' SX ℂ) (actX : Matrix V V ℂ → Matrix SX SX ℂ) (actX' : Matrix V V ℂ → Matrix SX' SX' ℂ)
    (hRX : RX * RXᴴ = Q ⊗ₖ (1 : Matrix X X ℂ)) (hRX' : (Q ⊗ₖ (1 : Matrix X' X' ℂ)) * RX' = RX')
    (h1 : ∀ a : Matrix V V ℂ, Q * a * Q = a → (∀ z, a * ρ z = ρ z * a) →
      RX' * actX' a = (a ⊗ₖ (1 : Matrix X' X' ℂ)) * RX')
    (h2 : ∀ a : Matrix V V ℂ, Q * a * Q = a → (∀ z, a * ρ z = ρ z * a) →
      actX a * RXᴴ = RXᴴ * (a ⊗ₖ (1 : Matrix X X ℂ)))
    (h3 : ∀ a : Matrix V V ℂ, Q * a * Q = a → (∀ z, a * ρ z = ρ z * a) → gY * actX a = actX' a * gY) :
    ∃ n : X' → X → (Λ → ℂ), RX' * gY * RXᴴ = besideR ρ Q n ∧ RX' * gY * (RXᴴ * RX) = besideR ρ Q n * RX := by
  have hQ1 : (Q ⊗ₖ (1 : Matrix X X ℂ))ᴴ = Q ⊗ₖ (1 : Matrix X X ℂ) := by
    rw [Matrix.conjTranspose_kronecker, h.Qstar, Matrix.conjTranspose_one]
  have hRXQ : RXᴴ * (Q ⊗ₖ (1 : Matrix X X ℂ)) = RXᴴ := by
    have hq : (Q ⊗ₖ (1 : Matrix X X ℂ)) * (Q ⊗ₖ (1 : Matrix X X ℂ)) = Q ⊗ₖ (1 : Matrix X X ℂ) := by
      rw [← Matrix.mul_kronecker_mul, h.Qidem, Matrix.one_mul]
    -- `(Q ⊗ 1 - R R^*) R = 0` from `R R^* = Q ⊗ 1`; so `Q ⊗ 1` fixes `R`, and `R^*` from the right
    have hfix : (Q ⊗ₖ (1 : Matrix X X ℂ)) * RX = RX := by
      have hz : (RX - (Q ⊗ₖ (1 : Matrix X X ℂ)) * RX) * (RX - (Q ⊗ₖ (1 : Matrix X X ℂ)) * RX)ᴴ = 0 := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hQ1, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, hRX, Matrix.mul_assoc, hRX, hq, ← Matrix.mul_assoc, hRX, hq, Matrix.mul_assoc,
          ← Matrix.mul_assoc RX, hRX, hq, hq]
        abel
      have hz' : (RX - (Q ⊗ₖ (1 : Matrix X X ℂ)) * RX)ᴴᴴ * (RX - (Q ⊗ₖ (1 : Matrix X X ℂ)) * RX)ᴴ = 0 := by
        rwa [Matrix.conjTranspose_conjTranspose]
      have h0 := Matrix.conjTranspose_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz')
      exact (sub_eq_zero.mp h0).symm
    have := congrArg Matrix.conjTranspose hfix
    rwa [Matrix.conjTranspose_mul, hQ1] at this
  obtain ⟨n, hn⟩ := eq_besideR_of_comm h (Ψ := RX' * gY * RXᴴ)
    (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRX'])
    (by rw [Matrix.mul_assoc, hRXQ])
    (fun a ha hc => by
      rw [Matrix.mul_assoc, ← h2 a ha hc, ← Matrix.mul_assoc, Matrix.mul_assoc RX', h3 a ha hc,
        ← Matrix.mul_assoc, h1 a ha hc]
      simp only [Matrix.mul_assoc])
  refine ⟨n, hn, ?_⟩
  rw [← Matrix.mul_assoc, hn]

end OnePiece

/-! ### The laws of the transport through one piece -/

section Laws

variable {V X X' X'' : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype X''] [DecidableEq X''] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {ρ : (Λ → ℂ) →ₗ[ℂ] Matrix V V ℂ}
  {Q : Matrix V V ℂ} {SX SX' SX'' : Type} [Fintype SX] [DecidableEq SX] [Fintype SX'] [DecidableEq SX']
  [Fintype SX''] [DecidableEq SX'']

variable (ρ Q) in
/-- **The defining equation of the transport** (15.tpt-rule): `R_{X'} (g ⊗ 1) = (1 ⊗ n) R_X` on the cut `R_X^* R_X`
of `e X♮ ⊗ Y`. -/
def TransportRel (RX : Matrix (V × X) SX ℂ) (RX' : Matrix (V × X') SX' ℂ) (gY : Matrix SX' SX ℂ)
    (n : X' → X → (Λ → ℂ)) : Prop :=
  RX' * gY * (RXᴴ * RX) = besideR ρ Q n * RX

theorem conjTranspose_mul_cut_fix {RX : Matrix (V × X) SX ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hRX : RX * RXᴴ = Q ⊗ₖ (1 : Matrix X X ℂ)) :
    (Q ⊗ₖ (1 : Matrix X X ℂ)) * RX = RX ∧ RXᴴ * (Q ⊗ₖ (1 : Matrix X X ℂ)) = RXᴴ := by
  classical
  have hQ1 : (Q ⊗ₖ (1 : Matrix X X ℂ))ᴴ = Q ⊗ₖ (1 : Matrix X X ℂ) := by
    rw [Matrix.conjTranspose_kronecker, hQ, Matrix.conjTranspose_one]
  have hq : (Q ⊗ₖ (1 : Matrix X X ℂ)) * (Q ⊗ₖ (1 : Matrix X X ℂ)) = Q ⊗ₖ (1 : Matrix X X ℂ) := by
    rw [← Matrix.mul_kronecker_mul, hQQ, Matrix.one_mul]
  have hfix : (Q ⊗ₖ (1 : Matrix X X ℂ)) * RX = RX := by
    have hz : (RX - (Q ⊗ₖ (1 : Matrix X X ℂ)) * RX) * (RX - (Q ⊗ₖ (1 : Matrix X X ℂ)) * RX)ᴴ = 0 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hQ1, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, hRX, Matrix.mul_assoc, hRX, hq, ← Matrix.mul_assoc, hRX, hq, Matrix.mul_assoc,
        ← Matrix.mul_assoc RX, hRX, hq, hq]
      abel
    have hz' : (RX - (Q ⊗ₖ (1 : Matrix X X ℂ)) * RX)ᴴᴴ * (RX - (Q ⊗ₖ (1 : Matrix X X ℂ)) * RX)ᴴ = 0 := by
      rwa [Matrix.conjTranspose_conjTranspose]
    have h0 := Matrix.conjTranspose_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz')
    exact (sub_eq_zero.mp h0).symm
  refine ⟨hfix, ?_⟩
  have := congrArg Matrix.conjTranspose hfix
  rwa [Matrix.conjTranspose_mul, hQ1] at this

/-- On the defining equation, `1 ⊗ n` is `R_{X'} (g ⊗ 1) R_X^*`: the transport is read off the passages. -/
theorem besideR_eq_of_transportRel (h : RightActLaws ρ Q) {RX : Matrix (V × X) SX ℂ} {RX' : Matrix (V × X') SX' ℂ}
    {gY : Matrix SX' SX ℂ} {n : X' → X → (Λ → ℂ)} (hRX : RX * RXᴴ = Q ⊗ₖ (1 : Matrix X X ℂ))
    (hT : TransportRel ρ Q RX RX' gY n) : besideR ρ Q n = RX' * gY * RXᴴ := by
  have hfix := conjTranspose_mul_cut_fix h.Qstar h.Qidem hRX
  unfold TransportRel at hT
  have e : RX' * gY * (RXᴴ * RX * RXᴴ) = besideR ρ Q n * (RX * RXᴴ) := by
    have := congrArg (fun M => M * RXᴴ) hT
    simp only [Matrix.mul_assoc] at this ⊢
    exact this
  rw [hRX, besideR_mul_cut h, Matrix.mul_assoc RXᴴ, hRX, hfix.2] at e
  exact e.symm

/-- **The transport is unique** (15.tpt-rule, *the only map*): two solutions `n`, `n'` of the defining equation have
`ρ(n_{x'x}) Q = ρ(n'_{x'x}) Q`; when the right action is faithful on the cut piece below `ẽ` (`ρ(z) Q = 0` only
for `zẽ = 0`), they agree below `ẽ`. -/
theorem transportRel_unique (h : RightActLaws ρ Q) {RX : Matrix (V × X) SX ℂ} {RX' : Matrix (V × X') SX' ℂ}
    {gY : Matrix SX' SX ℂ} {n n' : X' → X → (Λ → ℂ)} (hRX : RX * RXᴴ = Q ⊗ₖ (1 : Matrix X X ℂ))
    (hT : TransportRel ρ Q RX RX' gY n) (hT' : TransportRel ρ Q RX RX' gY n')
    {cut : (Λ → ℂ) →ₗ[ℂ] (Λ → ℂ)} (hf : ∀ z, ρ z * Q = 0 → cut z = 0) :
    ∀ x' x, cut (n x' x) = cut (n' x' x) := by
  have e : besideR ρ Q n = besideR ρ Q n' := by
    rw [besideR_eq_of_transportRel h hRX hT, besideR_eq_of_transportRel h hRX hT']
  intro x' x
  have hb := (besideR_eq_iff n n').1 e x' x
  have h0 : ρ (n x' x - n' x' x) * Q = 0 := by rw [map_sub, Matrix.sub_mul, hb, sub_self]
  have := hf _ h0
  rwa [map_sub, sub_eq_zero] at this

/-- **The transport is additive.** -/
theorem transportRel_add {RX : Matrix (V × X) SX ℂ} {RX' : Matrix (V × X') SX' ℂ} {gY gY' : Matrix SX' SX ℂ}
    {n n' : X' → X → (Λ → ℂ)} (hT : TransportRel ρ Q RX RX' gY n) (hT' : TransportRel ρ Q RX RX' gY' n') :
    TransportRel ρ Q RX RX' (gY + gY') (n + n') := by
  unfold TransportRel at *
  have : besideR ρ Q (n + n') = besideR ρ Q n + besideR ρ Q n' := by
    unfold besideR
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.add_apply, Pi.add_apply, map_add, Matrix.add_mul, Matrix.add_kronecker]
  rw [this, Matrix.add_mul, ← hT, ← hT', Matrix.mul_add, Matrix.add_mul]

/-- **The transport is homogeneous.** -/
theorem transportRel_smul (c : ℂ) {RX : Matrix (V × X) SX ℂ} {RX' : Matrix (V × X') SX' ℂ} {gY : Matrix SX' SX ℂ}
    {n : X' → X → (Λ → ℂ)} (hT : TransportRel ρ Q RX RX' gY n) :
    TransportRel ρ Q RX RX' (c • gY) (c • n) := by
  unfold TransportRel at *
  have : besideR ρ Q (c • n) = c • besideR ρ Q n := by
    unfold besideR
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, Matrix.smul_mul, Matrix.smul_kronecker]
  rw [this, Matrix.smul_mul, ← hT, Matrix.mul_smul, Matrix.smul_mul]

/-- The entries of a composite of two maps of left modules: `(n' n)_{x''x} = ∑_{x'} n_{x'x} n'_{x''x'}`, the maps being
right multiplications. -/
def besideComp (A : SymPlGH.Evaluation.Odd.Record.RegAlgebra Λ ℂ) (n' : X'' → X' → (Λ → ℂ))
    (n : X' → X → (Λ → ℂ)) : X'' → X → (Λ → ℂ) :=
  fun x'' x => ∑ x', regAlgProd A (n x' x) (n' x'' x')

omit [DecidableEq V] [DecidableEq X] [DecidableEq X'] [DecidableEq X''] in
/-- The blocks of a product are the products of the blocks. -/
theorem sliceBlock_mul (Ψ' : Matrix (V × X'') (V × X') ℂ) (Ψ : Matrix (V × X') (V × X) ℂ) (x'' : X'') (x : X) :
    sliceBlock (Ψ' * Ψ) x'' x = ∑ x', sliceBlock Ψ' x'' x' * sliceBlock Ψ x' x := by
  ext v w
  simp only [sliceBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem eq_besideR_of_blocks {Ψ : Matrix (V × X') (V × X) ℂ} {n : X' → X → (Λ → ℂ)}
    (hb : ∀ x' x, sliceBlock Ψ x' x = ρ (n x' x) * Q) : Ψ = besideR ρ Q n := by
  conv_lhs => rw [eq_sum_blocks Ψ]
  unfold besideR
  exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => by rw [hb]

/-- **`1 ⊗ n` respects composition**, for a right action reversing products. -/
theorem besideR_mul (h : RightActLaws ρ Q) (A : SymPlGH.Evaluation.Odd.Record.RegAlgebra Λ ℂ)
    (hmul : ∀ a b, ρ (regAlgProd A a b) = ρ b * ρ a) (n' : X'' → X' → (Λ → ℂ)) (n : X' → X → (Λ → ℂ)) :
    besideR ρ Q n' * besideR ρ Q n = besideR ρ Q (besideComp A n' n) := by
  refine eq_besideR_of_blocks fun x'' x => ?_
  rw [sliceBlock_mul]
  simp only [sliceBlock_besideR, besideComp, map_sum, Matrix.sum_mul, hmul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, h.Qcomm, Matrix.mul_assoc, h.Qidem, Matrix.mul_assoc]

/-- **The transport respects composition** (Lemma 15.75 (T2b); the proof, (i)): when `g ⊗ 1` keeps the cut parts
(`Π_{X'} (g ⊗ 1) Π_X = (g ⊗ 1) Π_X`), the transport of `g' g` is `tp(g') tp(g)`. -/
theorem transportRel_comp (h : RightActLaws ρ Q) (A : SymPlGH.Evaluation.Odd.Record.RegAlgebra Λ ℂ)
    (hmul : ∀ a b, ρ (regAlgProd A a b) = ρ b * ρ a) {RX : Matrix (V × X) SX ℂ} {RX' : Matrix (V × X') SX' ℂ}
    {RX'' : Matrix (V × X'') SX'' ℂ} {gY : Matrix SX' SX ℂ} {gY' : Matrix SX'' SX' ℂ} {n : X' → X → (Λ → ℂ)}
    {n' : X'' → X' → (Λ → ℂ)} (hkeep : (RX'ᴴ * RX') * gY * (RXᴴ * RX) = gY * (RXᴴ * RX))
    (hT : TransportRel ρ Q RX RX' gY n) (hT' : TransportRel ρ Q RX' RX'' gY' n') :
    TransportRel ρ Q RX RX'' (gY' * gY) (besideComp A n' n) := by
  unfold TransportRel at *
  rw [← besideR_mul h A hmul, Matrix.mul_assoc (besideR ρ Q n'), ← hT]
  calc RX'' * (gY' * gY) * (RXᴴ * RX) = RX'' * gY' * ((RX'ᴴ * RX') * gY * (RXᴴ * RX)) := by
        rw [hkeep]; simp only [Matrix.mul_assoc]
    _ = (RX'' * gY' * (RX'ᴴ * RX')) * gY * (RXᴴ * RX) := by simp only [Matrix.mul_assoc]
    _ = besideR ρ Q n' * (RX' * gY * (RXᴴ * RX)) := by rw [hT']; simp only [Matrix.mul_assoc]

/-- **`1 ⊗ n` respects adjoints**: for a right action with `ρ(z)^* = ρ(z^♯)`, `(1 ⊗ n)^* = 1 ⊗ n^♯` with
`n^♯_{x x'} = (n_{x'x})^♯`. -/
theorem besideR_conjTranspose (h : RightActLaws ρ Q) (st : (Λ → ℂ) → (Λ → ℂ)) (hst : ∀ z, (ρ z)ᴴ = ρ (st z))
    (n : X' → X → (Λ → ℂ)) : (besideR ρ Q n)ᴴ = besideR ρ Q (fun x x' => st (n x' x)) := by
  unfold besideR
  rw [Matrix.conjTranspose_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul, h.Qstar, hst, h.Qcomm,
    Matrix.conjTranspose_single, star_one]

/-- **The transport respects adjoints** (Lemma 15.75 (T2b); the proof, (i)), the passages being partial isometries
onto the cut piece. -/
theorem transportRel_adjoint (h : RightActLaws ρ Q) (st : (Λ → ℂ) → (Λ → ℂ)) (hst : ∀ z, (ρ z)ᴴ = ρ (st z))
    {RX : Matrix (V × X) SX ℂ} {RX' : Matrix (V × X') SX' ℂ} {gY : Matrix SX' SX ℂ} {n : X' → X → (Λ → ℂ)}
    (hRX : RX * RXᴴ = Q ⊗ₖ (1 : Matrix X X ℂ)) (hT : TransportRel ρ Q RX RX' gY n) :
    TransportRel ρ Q RX' RX gYᴴ (fun x x' => st (n x' x)) := by
  have e := besideR_eq_of_transportRel h hRX hT
  unfold TransportRel
  rw [← besideR_conjTranspose h st hst, e]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end Laws

/-! ### Strings with a transparent map (Lemma 15.75 (T2d)) -/

section Transparent

variable {V X X' : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] {ρ : (Λ → ℂ) →ₗ[ℂ] Matrix V V ℂ} {Q : Matrix V V ℂ}
  {SX SX' : Type} [Fintype SX] [DecidableEq SX] [Fintype SX'] [DecidableEq SX']
  (A : SymPlGH.Evaluation.Odd.Record.RegAlgebra Λ ℂ)

/-- **The map of left modules of `𝒩 ⊗ X` to `𝒩 ⊗ X′` with the entries `n_{x'x}`**: the right multiplications,
`∑ R_{n_{x'x}} ⊗ E_{x'x}`. -/
def rightMulMat (n : X' → X → (Λ → ℂ)) : Matrix (Λ × X') (Λ × X) ℂ :=
  ∑ x', ∑ x, SymPlGH.Evaluation.Odd.Record.rightMulR A (n x' x) ⊗ₖ Matrix.single x' x (1 : ℂ)

/-- `(1 ⊗ n)(ξ ⊗ 1) = (ξ ⊗ 1) n` for a map `ξ` of right modules from `𝒩` into the piece. -/
theorem besideR_mul_kron (h : RightActLaws ρ Q) {ξ : Matrix V Λ ℂ} (hQξ : Q * ξ = ξ)
    (hξ : ∀ w, ρ w * ξ = ξ * SymPlGH.Evaluation.Odd.Record.rightMulR A w) (n : X' → X → (Λ → ℂ)) :
    besideR ρ Q n * (ξ ⊗ₖ (1 : Matrix X X ℂ)) = (ξ ⊗ₖ (1 : Matrix X' X' ℂ)) * rightMulMat A n := by
  unfold besideR rightMulMat
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
    hQξ, hξ]

/-- **The transport along a string with a transparent map is the identity** (Lemma 15.75 (T2d); the proof, *strings
with a transparent map*): let `ξ` be a map of right modules from `𝒩` into the cut string (`Qξ = ξ`), passed unchanged
by the lifts, `R_X (1 ⊗ ξ) = ξ ⊗ 1` (with `1 ⊗ ξ = Ξ_X` in the cut part), with `ξ^* ξ = c L_e`, `c ≠ 0`. Then the
transport `n` of a map `g` that commutes with `1 ⊗ ξ` agrees with `g` on the cut: `(L_e ⊗ 1) n = (L_e ⊗ 1) g`. -/
theorem transport_eq_self_of_transparent (h : RightActLaws ρ Q) {ξ : Matrix V Λ ℂ} (hQξ : Q * ξ = ξ)
    (hξ : ∀ w, ρ w * ξ = ξ * SymPlGH.Evaluation.Odd.Record.rightMulR A w) {e : Λ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hξξ : ξᴴ * ξ = c • SymPlGH.Evaluation.Odd.Record.leftMulR A e)
    {RX : Matrix (V × X) SX ℂ} {RX' : Matrix (V × X') SX' ℂ} {gY : Matrix SX' SX ℂ}
    {ΞX : Matrix SX (Λ × X) ℂ} {ΞX' : Matrix SX' (Λ × X') ℂ} {g : Matrix (Λ × X') (Λ × X) ℂ}
    (hRΞ : RX * ΞX = ξ ⊗ₖ (1 : Matrix X X ℂ)) (hRΞ' : RX' * ΞX' = ξ ⊗ₖ (1 : Matrix X' X' ℂ))
    (hPi : (RXᴴ * RX) * ΞX = ΞX) (hg : gY * ΞX = ΞX' * g)
    {n : X' → X → (Λ → ℂ)} (hT : TransportRel ρ Q RX RX' gY n) :
    (SymPlGH.Evaluation.Odd.Record.leftMulR A e ⊗ₖ (1 : Matrix X' X' ℂ)) * rightMulMat A n = (SymPlGH.Evaluation.Odd.Record.leftMulR A e ⊗ₖ (1 : Matrix X' X' ℂ)) * g := by
  have key : (ξ ⊗ₖ (1 : Matrix X' X' ℂ)) * rightMulMat A n = (ξ ⊗ₖ (1 : Matrix X' X' ℂ)) * g := by
    rw [← besideR_mul_kron A h hQξ hξ, ← hRΞ, ← Matrix.mul_assoc, ← hT, Matrix.mul_assoc, hPi, Matrix.mul_assoc,
      hg, ← Matrix.mul_assoc, hRΞ']
  have e2 := congrArg (fun M => (ξᴴ ⊗ₖ (1 : Matrix X' X' ℂ)) * M) key
  simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hξξ, Matrix.smul_kronecker,
    Matrix.smul_mul] at e2
  exact smul_right_injective _ hc e2

end Transparent

end SymPlGH.Paper.Section15Steps
