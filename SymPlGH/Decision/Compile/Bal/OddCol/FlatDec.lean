module

public import SymPlGH.Decision.Compile.Bal.OddCol.FlatEnc

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram matrix of the encodings and the decoding of the tested word

Section 43 (`J_X = j_{X₁} ⋆ ⋯ ⋆ j_{X_r}`, with `j(p) ⋆ j(q) = j(p ⊗ q)` and, in right-free coordinates,
`j(e_i) = e_i ⊗ η`, so `⟨j(e_i), j(e_k)⟩_K = δ_ik`) and Theorems 44.2 and 44.4 (the unit and its adjoint,
the free presentations and the decoding are native). The inner product of two balanced classes pairs the first
factors through the right action and the second through the left action of the basis of the reference
(`dot_balancedVec`); for encodings orthonormal over the reference from the right this gives
`⟨j(e_j) ⋆ w, j(e_i) ⋆ w'⟩ = δ_ij ⟨w, w'⟩` (`dot_bal_enc`), and by induction over the word the encoded literal vectors
have the Gram matrix of the literal columns times `|η|²` (`encVec_dot`). Since the flat columns are isometric
(`flat_dot`), the encoding `J_T` of a carrier word in the column form has the Gram matrix `J_T^† J_T = |η|² · 1`
(`gram_encL`), and the decoding `|η|⁻² (J_T Π)^†` is a left inverse of `J_T Π` for an isometric pull back `Π`
(`dec_left_of_gram`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Compile.Bal.OddPal
open scoped ComplexOrder

/-! ### Maps of bimodules -/

section Bim

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The adjoint of `c • f` is `star c • adj f`. -/
theorem adj_smul_bim {M N : BimCat F} (c : ℂ) (f : M ⟶ N) : adj (c • f) = star c • adj f := by
  apply mat_injective
  rw [mat_adj, mat_smul, mat_smul, mat_adj, Matrix.conjTranspose_smul]

/-- The squared norm `|η|²` of the unit of the reference. -/
def etaN (F : RefFrobenius K) : ℂ := star (unitVec F) ⬝ᵥ unitVec F

/-- **The unit of a nonzero reference is nonzero.** -/
theorem etaN_ne_zero (hk : 0 < F.k) : etaN F ≠ 0 := by
  intro h
  have hv : unitVec F = 0 := dotProduct_star_self_eq_zero.1 h
  have h1 : (1 : K) = 0 := by
    rw [← F.expand 1]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : F.τ (F.b i) = 0 := congrFun hv i
    rw [mul_one, hi, zero_smul]
  have h2 := F.orthonormal ⟨0, hk⟩ ⟨0, hk⟩
  rw [ite_eq_left rfl, ← mul_one (F.b ⟨0, hk⟩ * F.b ⟨0, hk⟩), h1, mul_zero, map_zero] at h2
  exact zero_ne_one h2

/-- **Isometries preserve the inner products of vectors.** -/
theorem dot_mulVec_iso {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) (hM : Mᴴ * M = 1)
    (x y : n → ℂ) : star (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]

end Bim

/-! ### Inner products of balanced classes -/

section Balanced

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The inner product of `Eᴴ u` and `Eᴴ u'` is the inner product of `u` and `E Eᴴ u'`. -/
theorem dot_conj_mulVec {m n : Type*} [Fintype m] [Fintype n] (E : Matrix m n ℂ) (u u' : m → ℂ) :
    star (Eᴴ *ᵥ u) ⬝ᵥ (Eᴴ *ᵥ u') = star u ⬝ᵥ ((E * Eᴴ) *ᵥ u') := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.conjTranspose_conjTranspose]

/-- **The inner product of two balanced classes**: the first factors paired through the right action, the second
through the left action of the basis of the reference. -/
theorem dot_balancedVec {M N : BimCat F} (v v' : M.bim.ι → ℂ) (w w' : N.bim.ι → ℂ) :
    star (balancedVec v w) ⬝ᵥ balancedVec v' w' =
      ∑ i, (star v ⬝ᵥ (M.bim.right (MulOpposite.op (F.b i)) *ᵥ v')) * (star w ⬝ᵥ (N.bim.left (F.b i) *ᵥ w')) := by
  unfold balancedVec
  refine (dot_conj_mulVec (bc M N).E _ _).trans ?_
  rw [(bc M N).range]
  simp only [RefBimodule.balancing, Matrix.sum_mulVec, dotProduct_sum, kronecker_mulVec_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul', Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  change star (v a) * star (w c) * ((M.bim.right (MulOpposite.op (F.b i)) *ᵥ v') a * (N.bim.left (F.b i) *ᵥ w') c) =
    _
  ring

/-- The pairing of the unit of the reference with its right translate is the trace. -/
theorem dot_unit_rightMat (x : K) : star (unitVec F) ⬝ᵥ (F.rightMat (MulOpposite.op x) *ᵥ unitVec F) = F.τ x := by
  rw [rightMat_unitVec]
  have hs : ∀ i, star (unitVec F i) = F.τ (F.b i) := fun i => by
    show star (F.τ (F.b i)) = F.τ (F.b i)
    rw [← F.trace_star, F.sa]
  simp only [dotProduct, Pi.star_apply, hs]
  have h1 : ∑ i, F.τ (F.b i) • F.b i = (1 : K) := by
    have := F.expand 1
    simpa only [mul_one] using this
  calc ∑ i, F.τ (F.b i) * F.τ (F.b i * x) = F.τ (∑ i, F.τ (F.b i) • (F.b i * x)) := by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul]
    _ = F.τ ((∑ i, F.τ (F.b i) • F.b i) * x) := by
        rw [Finset.sum_mul]
        simp only [smul_mul_assoc]
    _ = F.τ x := by rw [h1, one_mul]

/-- The unit vector paired with the right action of `x` on it gives the trace `τ x`. -/
theorem dot_unit_right (x : K) :
    star (unitVec F) ⬝ᵥ ((unitObj F).bim.right (MulOpposite.op x) *ᵥ unitVec F) = F.τ x :=
  dot_unit_rightMat x

/-- The left action of the trace-weighted basis is the identity. -/
theorem sum_tau_left {N : BimCat F} :
    ∑ i, F.τ (F.b i) • N.bim.left (F.b i) = (1 : Matrix N.bim.ι N.bim.ι ℂ) := by
  have h1 : ∑ i, F.τ (F.b i) • F.b i = (1 : K) := by
    have := F.expand 1
    simpa only [mul_one] using this
  rw [← map_one N.bim.left, ← h1, map_sum]
  simp only [map_smul]

end Balanced

/-! ### The Gram matrix of the encoded literal vectors -/

section EncGram

universe u v

variable {Db : BalData} {Cw : Type u} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
  {D : ChainData dw act} {Gw : BimFunctor dw Db.F} {q : ℕ}
  (enc : ∀ b, Fin q → (Gw.obj (D.letter b)).bim.ι → ℂ)

/-- **Encodings orthonormal over the reference from the right** (Section 43: `⟨j(e_i), j(e_k)⟩_K = δ_ik`). -/
def ROrth : Prop :=
  ∀ b i j (x : Db.K), star (enc b j) ⬝ᵥ ((Gw.obj (D.letter b)).bim.right (MulOpposite.op x) *ᵥ enc b i) =
    if i = j then star (unitVec Db.F) ⬝ᵥ ((unitObj Db.F).bim.right (MulOpposite.op x) *ᵥ unitVec Db.F) else 0

variable {enc}

/-- **A balanced class with an encoding as its first factor** pairs as its second factor, for orthonormal
encodings. -/
theorem dot_bal_enc (hr : ROrth enc) (b : Bool) (i j : Fin q) {N : BimCat Db.F} (w w' : N.bim.ι → ℂ) :
    star (balancedVec (enc b j) w) ⬝ᵥ balancedVec (enc b i) w' = if i = j then star w ⬝ᵥ w' else 0 := by
  rw [dot_balancedVec]
  simp only [hr b i j]
  split_ifs with hij
  · simp only [dot_unit_rightMat]
    calc ∑ m, Db.F.τ (Db.F.b m) * (star w ⬝ᵥ (N.bim.left (Db.F.b m) *ᵥ w'))
        = star w ⬝ᵥ ((∑ m, Db.F.τ (Db.F.b m) • N.bim.left (Db.F.b m)) *ᵥ w') := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
          simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ = star w ⬝ᵥ w' := by rw [sum_tau_left, Matrix.one_mulVec]
  · simp

/-- **The Gram matrix of the encoded literal vectors** (Section 43): that of the literal columns times `|η|²`. -/
theorem encVec_dot (hr : ROrth enc) : ∀ (T : List Bool) (σ σ' : FM),
    star (encVec Gw D enc T σ) ⬝ᵥ encVec Gw D enc T σ' =
      (∑ x ∈ Finset.range (q ^ T.length), star (σ x 0) * σ' x 0) * etaN Db.F
  | [], σ, σ' => by
    rw [encVec_nil, encVec_nil]
    have hε : (mat Gw.ε.hom)ᴴ * mat Gw.ε.hom = 1 := by
      rw [← mat_adj, Gw.ε_unitary, ← mat_comp, Iso.hom_inv_id, mat_id]
    show star (σ 0 0 • (mat Gw.ε.hom *ᵥ unitVec Db.F)) ⬝ᵥ (σ' 0 0 • (mat Gw.ε.hom *ᵥ unitVec Db.F)) = _
    rw [star_smul, smul_dotProduct, dotProduct_smul, dot_mulVec_iso (mat Gw.ε.hom) hε]
    simp only [List.length_nil, pow_zero, Finset.sum_range_one, smul_eq_mul, etaN]
    ring
  | b :: T, σ, σ' => by
    rw [encVec_cons, encVec_cons]
    have hμ : (mat (Gw.μ (D.letter b) (D.wordObj T)).hom)ᴴ * mat (Gw.μ (D.letter b) (D.wordObj T)).hom = 1 := by
      rw [← mat_adj, Gw.μ_unitary, ← mat_comp, Iso.hom_inv_id, mat_id]
    refine (dot_mulVec_iso _ hμ _ _).trans ?_
    rw [star_sum, sum_dotProduct]
    simp only [dotProduct_sum, dot_bal_enc hr, Finset.sum_ite_eq', Finset.mem_univ, ite_true, encVec_dot hr T]
    rw [← Finset.sum_mul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ x ∈ Finset.range (q ^ T.length), star (fblk (q ^ T.length) σ i x 0) *
      fblk (q ^ T.length) σ' i x 0), show q ^ (b :: T).length = q * q ^ T.length by
        simp only [List.length_cons, pow_succ]; ring, sum_range_mul]
    rfl

end EncGram

/-! ### The Gram matrix of the encodings of the column form -/

section Gram

universe u v

variable {Db : BalData} {Cw : Type u} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
  {D : ChainData dw act} {Gw : BimFunctor dw Db.F} (L : CarrierLetters Db D Gw) {q : ℕ}
  (enc : ∀ b, Fin q → (Gw.obj (D.letter b)).bim.ι → ℂ)

/-- The inner product of two flat columns numbered along `e` is the inner product of the vectors. -/
theorem colE_dot {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ} (e : β ≃ Fin n) (v w : β → ℂ) :
    ∑ a ∈ Finset.range n, star (colE e v a 0) * colE e w a 0 = star v ⬝ᵥ w := by
  rw [Finset.sum_range (fun a => star (colE e v a 0) * colE e w a 0)]
  have h : ∀ a : Fin n, star (colE e v a 0) * colE e w a 0 = star (v (e.symm a)) * w (e.symm a) := fun a => by
    rw [colE_apply _ _ a.isLt, colE_apply _ _ a.isLt]
  rw [Finset.sum_congr rfl fun a _ => h a, ← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  rfl

namespace CarrierLetters

/-- **The flat columns are isometric.** -/
theorem flat_dot (T : List Bool) (v w : (Gw.obj (D.wordObj T)).bim.ι → ℂ) :
    ∑ a ∈ Finset.range (szL Db.flatCat.dim (olc (L.codes T))), star (L.flat T v a 0) * L.flat T w a 0 =
      star v ⬝ᵥ w := by
  have hs : szL Db.flatCat.dim (olc (L.codes T)) = szL Db.dimU (wflatU (L.bw T).word) := by
    show szL Db.dimU (olc (L.codes T)) = _
    rw [← L.osz_bw]; rfl
  rw [hs]
  unfold flat flatX
  rw [colE_dot, dot_mulVec_iso _ (BalObj.bQ_iso _)]
  apply dot_mulVec_iso
  rw [← mat_adj, L.tau_unitary, ← mat_comp, Iso.hom_inv_id, mat_id]

/-- **The Gram matrix of the encodings of the column form**: `J_T^† J_T = |η|² · 1`. -/
theorem gram_encL (hr : ROrth enc) (T : List Bool) :
    fmul (q ^ T.length) (szL Db.flatCat.dim (olc (L.codes T))) (q ^ T.length)
      (fadj (szL Db.flatCat.dim (olc (L.codes T))) (q ^ T.length)
        (encL Db.flatCat L.cL (L.encF enc) q (etaV Db.F) T))
      (encL Db.flatCat L.cL (L.encF enc) q (etaV Db.F) T) = etaN Db.F • fid (q ^ T.length) := by
  have hcol : ∀ x < q ^ T.length, ∀ a < szL Db.flatCat.dim (olc (L.codes T)),
      encL Db.flatCat L.cL (L.encF enc) q (etaV Db.F) T a x = L.flat T (encVec Gw D enc T (ecol x)) a 0 := by
    intro x hx a ha
    rw [L.flat_encVec enc T (ecol x), fmul_ecol_apply hx ha]
  refine Boxed.ext (boxed_fmul _ _ _ _ _) (Boxed.smul _ (boxed_fid _)) fun x hx y hy => ?_
  simp only [fmul, fadj, ite_eq_left (And.intro hx hy), Pi.smul_apply, smul_eq_mul]
  have e : ∀ a ∈ Finset.range (szL Db.flatCat.dim (olc (L.codes T))),
      (if x < q ^ T.length ∧ a < szL Db.flatCat.dim (olc (L.codes T)) then
        star (encL Db.flatCat L.cL (L.encF enc) q (etaV Db.F) T a x) else 0) *
        encL Db.flatCat L.cL (L.encF enc) q (etaV Db.F) T a y =
      star (L.flat T (encVec Gw D enc T (ecol x)) a 0) * L.flat T (encVec Gw D enc T (ecol y)) a 0 := by
    intro a ha
    have ha' := Finset.mem_range.1 ha
    rw [ite_eq_left ⟨hx, ha'⟩, hcol x hx a ha', hcol y hy a ha']
  rw [Finset.sum_congr rfl e, L.flat_dot, encVec_dot hr T]
  have hs : ∑ z ∈ Finset.range (q ^ T.length), star (ecol x z 0) * ecol y z 0 = if x = y then 1 else 0 := by
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; simp [ecol]
      · simp [ecol, hxy]
    · intro z _ hz; simp [ecol, hz]
    · intro h; exact absurd (Finset.mem_range.2 hx) h
  rw [hs, fid]
  by_cases hxy : x = y
  · subst hxy; simp [hx]
  · simp [hxy]

end CarrierLetters

/-- **A left inverse from a Gram matrix**: if `J^† J = c · 1` with `c ≠ 0` and `Π^† Π = 1`, then `c⁻¹ (J Π)^†` is a
left inverse of `J Π`. -/
theorem dec_left_of_gram {r n m : ℕ} {J Pi : FM} {c : ℂ} (hc : c ≠ 0) (hPi : Boxed n m Pi)
    (hg : fmul n r n (fadj r n J) J = c • fid n) (hiso : fmul m n m (fadj n m Pi) Pi = fid m) :
    fmul m r m (c⁻¹ • fadj r m (fmul r n m J Pi)) (fmul r n m J Pi) = fid m := by
  rw [fmul_smul_left, fadj_fmul, fmul_assoc, ← fmul_assoc n r n m, hg, fmul_smul_left, fmul_smul_right,
    fmul_fid_left hPi, hiso, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Gram

end SymPlGH.Decision.Compile.Bal.OddCol
