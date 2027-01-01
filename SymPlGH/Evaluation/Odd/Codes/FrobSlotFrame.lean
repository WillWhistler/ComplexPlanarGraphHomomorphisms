module

public import SymPlGH.Evaluation.Odd.Codes.FrobSlotResolve
public import SymPlGH.Evaluation.Frames.ResolvedFrame

/-!
# The resolved frame of a resolution of the regular frame

Section 13 (the regular part `K` of the frame is a special dagger Frobenius algebra, cut from the full
frame by a projection central for the slotwise product), Lemma 13.27 (the slot permutations act on `K` by unitary
algebra automorphisms `α_g` with `α_g γ_i = γ_(g_s(i))`, and `π_g = m(I ⊗ α_g)` resolves `E = K ⊗ K`).

* `FrobCodeFamily.idRight_injProj_wordMul`, `FrobCodeFamily.idLeft_injProj_wordMul`: the regular projection is
  central for the slotwise product of a word, on either factor; on the pairs of points
  `wordPairMul_mul_injProj_kronecker_one`, `wordPairMul_mul_one_kronecker_injProj`; for the full product `fullMul` and
  unit `fullUnit` of the frame word `Coords.fullMul_mul_P_kronecker_one`, `Coords.fullMul_mul_one_kronecker_P`, and
  in the coordinates of a resolution `FrameResolution.compMul_eq_fullMul`, `FrameResolution.compUnit_eq_fullUnit`.
* `Coords.frameEmb_slotExch`, `Coords.exchMat_mul_gmat`: the slot exchange of a slot permutation carries the slot
  embedding at the place of a point to the slot embedding at the place of its image; in the coordinates of a
  resolution `FrameResolution.α_mul_conjTranspose_ι_mul_gmat`.
* `FrameResolution.slotPi`: `π_g = m (I ⊗ α_g)` in the coordinates of a resolution, with `π_g π_hᴴ = [g = h]`
  (`slotPi_mul_conjTranspose_slotPi`) and `∑_g π_gᴴ π_g = 1` (`sum_conjTranspose_slotPi_mul_slotPi`).
* `FrameResolution.toResolvedFrame`: the resolved frame (`Frames.ResolvedFrame`) of the slot permutations, with the
  product, the unit and the slot action of the resolution; `toSlotFrame`: the same with the slots of each sort
  numbered.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Frames (framePi ResolvedFrame typedSlotPerm)
open scoped Matrix Kronecker

/-- **`π_g = m (I ⊗ α_g)` as a product of matrices.** -/
theorem framePi_eq_mul_kronecker {k : ℕ} {Γ : Type} (mul : Matrix (Fin k) (Fin k × Fin k) ℂ)
    (α : Γ → Matrix (Fin k) (Fin k) ℂ) (g : Γ) :
    framePi mul α g = mul * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ α g) := by
  ext i ⟨a, b⟩
  simp only [framePi, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}

/-- **The regular projection is central for the slotwise product, on the first factor** (Section 13): projecting the
first factor of the slotwise product of a word to its regular points projects the product. -/
theorem idRight_injProj_wordMul (w : List σ) :
    F.idRight (F.injProj w) w ≫ F.wordMul w = F.wordMul w ≫ F.injProj w := by
  obtain ⟨C⟩ := F.nonempty_coords
  refine C.read_injective _ _ ?_
  rw [C.read_comp, C.read_comp, C.read_idRight, C.read_injProj, C.read_wordMul, wordKron, submatrix_mul_equiv,
    copyProduct_mul_dInd_kronecker_one]
  rfl

/-- **The regular projection is central for the slotwise product, on the second factor.** -/
theorem idLeft_injProj_wordMul (w : List σ) :
    F.idLeft w (F.injProj w) ≫ F.wordMul w = F.wordMul w ≫ F.injProj w := by
  obtain ⟨C⟩ := F.nonempty_coords
  refine C.read_injective _ _ ?_
  rw [C.read_comp, C.read_comp, C.read_idLeft, C.read_injProj, C.read_wordMul, wordKron, submatrix_mul_equiv,
    copyProduct_mul_one_kronecker_dInd]
  rfl

/-- **The regular projection is central for the slotwise product on the pairs of points, on the first factor.** -/
theorem wordPairMul_mul_injProj_kronecker_one (w : List σ) :
    wordPairMul (mat (F.wordMul w)) * (mat (F.injProj w) ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) =
      mat (F.injProj w) * wordPairMul (mat (F.wordMul w)) := by
  have d : mat (F.wordMul w) * wordKron (mat (F.injProj w)) (F.wordProj w) =
      mat (F.injProj w) * mat (F.wordMul w) :=
    congrArg mat (F.idRight_injProj_wordMul w)
  have a : mat (F.wordMul w) * wordKron (mat (F.injProj w)) (1 : Matrix (F.word w) (F.word w) ℂ) =
      mat (F.wordMul w) * wordKron (mat (F.injProj w)) (F.wordProj w) := by
    conv_lhs => rw [← F.mul_wordProj (mat_isDiagram (F.wordMul w)), F.wordProj_append, Matrix.mul_assoc,
      wordKron_mul, F.wordProj_mul (mat_isDiagram (F.injProj w)), Matrix.mul_one]
  rw [wordPairMul_mul_kronecker, a, d]
  rfl

/-- **The regular projection is central for the slotwise product on the pairs of points, on the second factor.** -/
theorem wordPairMul_mul_one_kronecker_injProj (w : List σ) :
    wordPairMul (mat (F.wordMul w)) * ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ mat (F.injProj w)) =
      mat (F.injProj w) * wordPairMul (mat (F.wordMul w)) := by
  have d : mat (F.wordMul w) * wordKron (F.wordProj w) (mat (F.injProj w)) =
      mat (F.injProj w) * mat (F.wordMul w) :=
    congrArg mat (F.idLeft_injProj_wordMul w)
  have a : mat (F.wordMul w) * wordKron (1 : Matrix (F.word w) (F.word w) ℂ) (mat (F.injProj w)) =
      mat (F.wordMul w) * wordKron (F.wordProj w) (mat (F.injProj w)) := by
    conv_lhs => rw [← F.mul_wordProj (mat_isDiagram (F.wordMul w)), F.wordProj_append, Matrix.mul_assoc,
      wordKron_mul, Matrix.mul_one, F.wordProj_mul (mat_isDiagram (F.injProj w))]
  rw [wordPairMul_mul_kronecker, a, d]
  rfl

namespace Coords

variable (C : F.Coords)

/-- **The slot exchange moves the slot embeddings** (Lemma 13.27, `α_g γ_i = γ_(g_s(i))`): the slot embedding at the
place of a point, then the exchange of a slot permutation, is the slot embedding at the place of the image of the
point. -/
theorem frameEmb_slotExch (g : C.SlotPerm) (s : σ) (x : C.X s) :
    C.frameEmb s x ≫ slotExch C g = C.frameEmb s (g s x) := by
  have hp : C.slotPlaces g (C.framePos ⟨s, x⟩) = C.framePos ⟨s, g s x⟩ := by
    simp [slotPlaces]
  have hE : ∀ v, permEquiv C.X C.frameWord C.frameWord (C.slotPlaces g).symm (C.frameWord_get_slotPlaces_symm g)
      ((C.slotEquiv g).symm v) = v := fun v => (C.slotEquiv g).apply_symm_apply v
  have hval : ∀ v, C.slotVal (s := s) (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) ((C.slotEquiv g).symm v) =
      C.slotVal (s := s) (C.framePos ⟨s, g s x⟩) (C.frameWord_get ⟨s, g s x⟩) v := fun v => by
    have e := entry_permEquiv C.X C.frameWord C.frameWord (C.slotPlaces g).symm (C.frameWord_get_slotPlaces_symm g)
      ((C.slotEquiv g).symm v) (C.slotPlaces g (C.framePos ⟨s, x⟩))
    rw [Equiv.symm_apply_apply, hp, hE, C.entry_eq_slotVal (s := s) _ (C.frameWord_get ⟨s, g s x⟩),
      C.entry_eq_slotVal (s := s) _ (C.frameWord_get ⟨s, x⟩)] at e
    exact (sigma_mk_injective e).symm
  have hR : ∀ v, Regular C.X C.frameWord ((C.slotEquiv g).symm v) ↔ Regular C.X C.frameWord v := fun v => by
    have e := regular_permEquiv C.X C.frameWord C.frameWord (C.slotPlaces g).symm (C.frameWord_get_slotPlaces_symm g)
      ((C.slotEquiv g).symm v)
    rw [hE] at e
    exact e.symm
  refine C.read_injective _ _ ?_
  rw [C.read_comp, read_slotExch, frameEmb, frameEmb, read_slotEmb, read_slotEmb,
    SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul]
  ext v c
  simp only [submatrix_apply, id_eq, diagonal_mul, graphMat, of_apply, hval]
  by_cases hv : Regular C.X C.frameWord v
  · simp [hv, (hR v).2 hv]
  · simp [hv, mt (hR v).1 hv]

/-- **The matrix of a slot exchange moves the slot embeddings**: the slot embedding at the place of a point, then the
exchange, is the slot embedding at the place of the image of the point. -/
theorem exchMat_mul_gmat (g : C.SlotPerm) (s : σ) (x : C.X s) : C.exchMat g * C.gmat s x = C.gmat s (g s x) := by
  show mat (slotExch C g) * (mat (C.frameEmb s x)).submatrix id (wordOne (fun t => (F.code t).H) s).symm =
    (mat (C.frameEmb s (g s x))).submatrix id (wordOne (fun t => (F.code t).H) s).symm
  rw [← C.frameEmb_slotExch g s x, mat_comp]
  rfl

/-- **The full slotwise product of the frame word** (for Lemma 15.17), on the pairs of points of the frame code. -/
def fullMul : Matrix C.frameCode.H (C.frameCode.H × C.frameCode.H) ℂ := wordPairMul (mat (F.wordMul C.frameWord))

/-- **The unit of the full frame word.** -/
def fullUnit : Matrix C.frameCode.H Unit ℂ := mat (F.wordUnit C.frameWord)

/-- The product of the regular frame is the regular projection of the full product. -/
theorem m_eq_P_mul_fullMul : C.frameCode.m = C.frameCode.P * C.fullMul := rfl

/-- The unit of the regular frame is the regular projection of the full unit. -/
theorem η_eq_P_mul_fullUnit : C.frameCode.η = C.frameCode.P * C.fullUnit := rfl

/-- **The regular projection is central for the full product of the frame**, on the first factor (Section 13). -/
theorem fullMul_mul_P_kronecker_one :
    C.fullMul * (C.frameCode.P ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) = C.frameCode.P * C.fullMul :=
  F.wordPairMul_mul_injProj_kronecker_one C.frameWord

/-- **The regular projection is central for the full product of the frame**, on the second factor. -/
theorem fullMul_mul_one_kronecker_P :
    C.fullMul * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ C.frameCode.P) = C.frameCode.P * C.fullMul :=
  F.wordPairMul_mul_one_kronecker_injProj C.frameWord

namespace FrameResolution

variable {C} {k : ℕ} (R : C.FrameResolution k)

/-- The action of a slot permutation is its slot exchange compressed to the coordinates of the resolution. -/
theorem α_eq (g : C.SlotPerm) : R.α g = R.ιᴴ * C.exchMat g * R.ι := rfl

/-- **The slot exchanges commute with the regular projection**, written in the coordinates of the resolution. -/
theorem exchMat_mul_ι_mul_conjTranspose (g : C.SlotPerm) :
    C.exchMat g * (R.ι * R.ιᴴ) = R.ι * R.ιᴴ * C.exchMat g := by
  rw [R.range]
  exact (C.P_mul_exchMat g).symm

/-- **The projection onto the coordinates of the resolution is central for the full product**, on the first
factor. -/
theorem fullMul_mul_range_kronecker_one :
    C.fullMul * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) = R.ι * R.ιᴴ * C.fullMul := by
  rw [R.range]
  exact C.fullMul_mul_P_kronecker_one

/-- **The projection onto the coordinates of the resolution is central for the full product**, on the second
factor. -/
theorem fullMul_mul_one_kronecker_range :
    C.fullMul * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ (R.ι * R.ιᴴ)) = R.ι * R.ιᴴ * C.fullMul := by
  rw [R.range]
  exact C.fullMul_mul_one_kronecker_P

/-- The product of the frame in the coordinates of the resolution is the compressed full product. -/
theorem compMul_eq_fullMul : C.compMul R.ι = R.ιᴴ * C.fullMul * (R.ι ⊗ₖ R.ι) := by
  rw [compMul, m_eq_P_mul_fullMul, ← Matrix.mul_assoc, conjTranspose_ι_mul_P]

/-- The unit of the frame in the coordinates of the resolution is the compressed full unit. -/
theorem compUnit_eq_fullUnit : C.compUnit R.ι = R.ιᴴ * C.fullUnit := by
  rw [compUnit, η_eq_P_mul_fullUnit, ← Matrix.mul_assoc, conjTranspose_ι_mul_P]

/-- **The slot action moves the slot embeddings** (Lemma 13.27, `α_g γ_i = γ_(g_s(i))`), in the coordinates of the
resolution. -/
theorem α_mul_conjTranspose_ι_mul_gmat (g : C.SlotPerm) (s : σ) (x : C.X s) :
    R.α g * (R.ιᴴ * C.gmat s x) = R.ιᴴ * C.gmat s (g s x) :=
  calc R.α g * (R.ιᴴ * C.gmat s x) = R.ιᴴ * (C.exchMat g * (R.ι * R.ιᴴ)) * C.gmat s x := by
        rw [α]
        simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * C.gmat s (g s x) := by
        rw [R.range, ← P_mul_exchMat, ← Matrix.mul_assoc, conjTranspose_ι_mul_P, Matrix.mul_assoc, exchMat_mul_gmat]

/-! ### The laws of the frame in the coordinates of the resolution -/

/-- The compressed multiplication of the resolution is associative, entrywise. -/
theorem compMul_assoc (i a b c : Fin k) :
    ∑ t, C.compMul R.ι i (t, c) * C.compMul R.ι t (a, b) = ∑ t, C.compMul R.ι i (a, t) * C.compMul R.ι t (b, c) := by
  have h := congrFun (congrFun R.frobenius.assoc i) (a, (b, c))
  simp only [Matrix.mul_apply, multiplyFirstPair, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [Finset.sum_comm] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

/-- The compressed unit is a left unit, entrywise. -/
theorem compUnit_mul (i b : Fin k) :
    ∑ a, C.compUnit R.ι a () * C.compMul R.ι i (a, b) = if i = b then 1 else 0 := by
  have h := congrFun (congrFun R.frobenius.leftUnit i) b
  simp only [Matrix.mul_apply, insertLeftUnit, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simpa only [mul_comm] using h

/-- The compressed unit is a right unit, entrywise. -/
theorem mul_compUnit (i a : Fin k) :
    ∑ b, C.compUnit R.ι b () * C.compMul R.ι i (a, b) = if i = a then 1 else 0 := by
  have h := congrFun (congrFun R.frobenius.rightUnit i) a
  simp only [Matrix.mul_apply, insertRightUnit, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul] at h
  rw [Finset.sum_comm] at h
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simpa only [mul_comm] using h

/-- The compressed multiplication satisfies the Frobenius law, entrywise. -/
theorem compMul_frobenius (i j a b : Fin k) :
    ∑ t, C.compMul R.ι i (a, t) * (C.compMul R.ι)ᴴ (t, j) b =
      ∑ t, (C.compMul R.ι)ᴴ (i, j) t * C.compMul R.ι t (a, b) := by
  have h := congrFun (congrFun R.frobenius.frobenius (i, j)) (a, b)
  simp only [Matrix.mul_apply, multiplyFirstPair, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    conjTranspose_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, star_zero, apply_ite star, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at h
  rw [Finset.sum_comm] at h
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  simp only [conjTranspose_apply]
  exact h.symm

/-- The slot permutations act by algebra automorphisms, entry by entry. -/
theorem α_mul_hom_apply (g : C.SlotPerm) (i a b : Fin k) :
    ∑ t, R.α g i t * C.compMul R.ι t (a, b) = ∑ s, ∑ s', C.compMul R.ι i (s, s') * R.α g s a * R.α g s' b := by
  have h := congrFun (congrFun (R.α_mul_compMul g) i) (a, b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply] at h
  simpa only [mul_assoc] using h

/-- The slot permutations keep the unit, as a vector. -/
theorem α_mulVec_compUnit (g : C.SlotPerm) :
    R.α g *ᵥ (fun i => C.compUnit R.ι i ()) = fun i => C.compUnit R.ι i () := by
  funext i
  have h := congrFun (congrFun (R.α_mul_compUnit g) i) ()
  simpa only [Matrix.mul_apply, mulVec, dotProduct] using h

/-! ### The resolution of the doubled frame -/

/-- **`π_g = m (I ⊗ α_g)`** (Lemma 13.27) in the coordinates of the resolution. -/
def slotPi (g : C.SlotPerm) : Matrix (Fin k) (Fin k × Fin k) ℂ :=
  C.compMul R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g)

/-- The frame slot projection is the slot projection of the resolution. -/
theorem framePi_eq_slotPi (g : C.SlotPerm) : framePi (C.compMul R.ι) R.α g = R.slotPi g :=
  framePi_eq_mul_kronecker _ _ g

/-- The frame product with its second factor moved by a slot permutation, against the frame product: the identity at
the identity permutation, zero elsewhere. -/
theorem compMul_mul_kronecker_α_mul (c : C.SlotPerm) :
    C.compMul R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α c) * (C.compMul R.ι)ᴴ = if c = 1 then 1 else 0 := by
  have hk : (R.ι ⊗ₖ R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α c) * (R.ι ⊗ₖ R.ι)ᴴ =
      C.frameCode.P ⊗ₖ (C.frameCode.P * C.exchMat c) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ι_mul_α, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, R.range, Matrix.mul_assoc, R.range, ← P_mul_exchMat]
  calc C.compMul R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α c) * (C.compMul R.ι)ᴴ
      = R.ιᴴ * (C.frameCode.m * ((R.ι ⊗ₖ R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α c) * (R.ι ⊗ₖ R.ι)ᴴ) *
          C.frameCode.mᴴ) * R.ι := by
        simp only [compMul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = if c = 1 then 1 else 0 := by
        rw [hk, m_mul_kronecker_exchMat_mul]
        split_ifs
        · rw [conjTranspose_ι_mul_P, R.iso]
        · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- **The resolution of the doubled frame is orthogonal** (Lemma 13.27: `π_g π_hᴴ = [g = h] I`). -/
theorem slotPi_mul_conjTranspose_slotPi (g h : C.SlotPerm) :
    R.slotPi g * (R.slotPi h)ᴴ = if g = h then 1 else 0 := by
  have e : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α h)ᴴ =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α (g * h⁻¹) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      conjTranspose_α, ← α_mul]
  rw [slotPi, slotPi, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (C.compMul R.ι), e,
    compMul_mul_kronecker_α_mul]
  exact if_congr mul_inv_eq_one rfl rfl

/-- The Kronecker square of the resolution isometry intertwines the slot action with the exchange. -/
theorem kronecker_mul_one_kronecker_α (g : C.SlotPerm) :
    (R.ι ⊗ₖ R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) = (C.frameCode.P ⊗ₖ C.exchMat g) * (R.ι ⊗ₖ R.ι) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ι_mul_α, P_mul_ι]

/-- **The resolution of the doubled frame is complete** (Lemma 13.27: `∑_g π_gᴴ π_g = I`). -/
theorem sum_conjTranspose_slotPi_mul_slotPi : ∑ g, (R.slotPi g)ᴴ * R.slotPi g = 1 := by
  have hterm : ∀ g, (R.slotPi g)ᴴ * R.slotPi g = (R.ι ⊗ₖ R.ι)ᴴ * ((C.frameCode.P ⊗ₖ C.exchMat g)ᴴ *
      C.frameCode.mᴴ * C.frameCode.m * (C.frameCode.P ⊗ₖ C.exchMat g)) * (R.ι ⊗ₖ R.ι) := by
    intro g
    have hm : C.frameCode.mᴴ * R.ι * R.ιᴴ * C.frameCode.m = C.frameCode.mᴴ * C.frameCode.m := by
      rw [Matrix.mul_assoc _ R.ι, R.range, Matrix.mul_assoc, C.frameCode.supp.output]
    calc (R.slotPi g)ᴴ * R.slotPi g
        = ((R.ι ⊗ₖ R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g))ᴴ *
            (C.frameCode.mᴴ * R.ι * R.ιᴴ * C.frameCode.m) *
              ((R.ι ⊗ₖ R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g)) := by
          simp only [slotPi, compMul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by
          rw [hm, kronecker_mul_one_kronecker_α, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun g _ => hterm g, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_kronecker_exchMat_complete,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, conjTranspose_ι_mul_P,
    R.iso, Matrix.one_kronecker_one]

/-! ### The resolved frame -/

/-- **The resolved frame of a resolution of the regular frame** (Section 13): the product and the unit of the
regular frame in the coordinates of the resolution, with the action of the slot permutations. -/
def toResolvedFrame : ResolvedFrame C.SlotPerm k where
  mul := C.compMul R.ι
  unit i := C.compUnit R.ι i ()
  α := R.α
  mul_assoc := R.compMul_assoc
  unit_mul := R.compUnit_mul
  mul_unit := R.mul_compUnit
  special := R.frobenius.special
  frobenius := R.compMul_frobenius
  α_one := R.α_one
  α_mul := R.α_mul
  α_unitary := R.α_unitary
  α_mul_hom := R.α_mul_hom_apply
  α_unit := R.α_mulVec_compUnit
  pi_orth g h := by
    rw [R.framePi_eq_slotPi, R.framePi_eq_slotPi]
    exact R.slotPi_mul_conjTranspose_slotPi g h
  pi_complete := by
    simp only [R.framePi_eq_slotPi]
    exact R.sum_conjTranspose_slotPi_mul_slotPi

/-- **The resolved frame with the slots of each sort numbered** (Section 13: one slot of each sort for each point of
its code), read through the numberings of the points. -/
def toSlotFrame : ResolvedFrame (SymPlGH.Evaluation.Frames.SlotPerm fun s => Fintype.card (C.X s)) k :=
  R.toResolvedFrame.comap (typedSlotPerm C.X fun s => Fintype.equivFin (C.X s))

/-- The slot action of the slot frame of a resolution is the typed slot action. -/
theorem toSlotFrame_α (g : SymPlGH.Evaluation.Frames.SlotPerm fun s => Fintype.card (C.X s)) :
    R.toSlotFrame.α g = R.α (typedSlotPerm C.X (fun s => Fintype.equivFin (C.X s)) g) := rfl

end FrameResolution

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
