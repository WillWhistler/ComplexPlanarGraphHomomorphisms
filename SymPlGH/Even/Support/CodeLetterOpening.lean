module

public import SymPlGH.Even.Support.CodeReaderRight
public import SymPlGH.Even.Support.OpeningCoherence

/-!
# The passage of left multiplications through a letter

See Lemma 13.19.

For the passage `c` of the code word of the regular frame through a letter (`CodeLetters.cable`), the product law
`c (m ⊗ 1) = (1 ⊗ m) c_{HH}` follows from the naturality of `c` for the cable COPY and the regular projection
(`CodeLetters.cable_prod`). Consequently the passage carries a left multiplication to a sum of operators
`B_u ⊗ L(e_u)`, `B_u` the blocks of the passage of the factor through the letter (`CodeLetters.cable_leftMul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair Matrix NativeObject Equiv
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace PlacedCode

/-- The merge of a code wire into the slot `i`, in the chart of the regular range. -/
def mergeK (Q : PlacedCode R) (i : Fin (Q.slots + 2)) : Matrix Q.regularFrame.X (Q.regularFrame.X × CodeWordIndex Q.C 1) ℂ :=
  (Q.frameIncl)ᴴ * Q.mergeMat i * (Q.frameIncl ⊗ₖ (1 : Matrix (CodeWordIndex Q.C 1) (CodeWordIndex Q.C 1) ℂ))

/-- The merge is a native map. -/
theorem mergeK_mem (Q : PlacedCode R) (i : Fin (Q.slots + 2)) :
    Q.mergeK i ∈ (Q.regularFrame.tensor (Q.codeObj 1)).Hom Q.regularFrame :=
  comp_mem (tensor_mem Q.frameIncl_mem (Q.codeObj 1).one_mem) (comp_mem (Q.merge_mem i) Q.frameProj_mem)

/-- The entries of the merge are those of the right point maps. -/
theorem mergeK_apply (Q : PlacedCode R) (i : Fin (Q.slots + 2)) (k' k : Q.regularFrame.X) (w : CodeWordIndex Q.C 1) :
    Q.mergeK i k' (k, w) = Q.rightK (w 0) i k' k := by
  have hw : (fun _ : Fin 1 => w 0) = w := by funext j; fin_cases j; rfl
  have hm : ∀ a c, Q.mergeMat i a (c, w) = Q.rightPt (w 0) i a c := by
    intro a c
    show (Q.prod * ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ Q.slotMap i)) a (c, w) = (Q.prod * insertRightUnit (Q.slotPt (w 0) i)) a c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun st _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    simp only [Matrix.kroneckerMap_apply, insertRightUnit, Matrix.submatrix_apply, slotPt, physicalRegularSlotPoint,
      Matrix.mul_apply, oneWireBasisPoint, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, slotMap, id]
    rw [hw]
  unfold mergeK rightK
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single w (fun w' _ hw' => by simp [Matrix.kroneckerMap_apply, hw']) (by simp)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  refine congrArg (fun t => t * _) ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hm]

end PlacedCode

namespace CodeLetters

variable {Q : PlacedCode R} {β : Type} {M : β → NativeObject R} (L : CodeLetters Q M)

/-- The basis column of a tuple. -/
def basisCol (u : Q.Tup) : Matrix Q.Tup Unit ℂ := Matrix.of fun x _ => if x = u then 1 else 0

/-- The blocks of the passage of a vector of the frame through the letter. -/
def leftBlocks (b : β) (a : Matrix Q.Tup Unit ℂ) (u : Q.Tup) : Matrix (M b).X (M b).X ℂ :=
  ∑ u', a u' () • passageBlock (L.cable b) u u'

/-- The passage of a vector inserted before the factor. -/
def leftPass (b : β) (a : Matrix Q.Tup Unit ℂ) : Matrix ((M b).X × (Q.Tup × Q.Tup)) ((M b).X × Q.Tup) ℂ :=
  Matrix.of fun p q => L.leftBlocks b a p.2.1 p.1 q.1 * (if p.2.2 = q.2 then 1 else 0)

/-- The successive cable passage takes the inserted left unit to the left pass. -/
theorem succ_insertLeftUnit (b : β) (a : Matrix Q.Tup Unit ℂ) :
    successiveCablePassage (L.cable b) (L.cable b) * (insertLeftUnit a ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) =
      L.leftPass b a * L.cable b := by
  ext ⟨y, u, s⟩ ⟨s', y'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, insertLeftUnit, Matrix.submatrix_apply, id,
    Matrix.one_apply, successiveCablePassage, leftPass, Matrix.of_apply, leftBlocks]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, passageBlock, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- The product passes the left pass as a sum of left blocks. -/
theorem one_kron_prod_leftPass (b : β) (a : Matrix Q.Tup Unit ℂ) :
    ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.prod) * L.leftPass b a =
      ∑ u, L.leftBlocks b a u ⊗ₖ Q.leftMul (basisCol u) := by
  ext ⟨y, v⟩ ⟨y', s'⟩
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, leftPass, Matrix.of_apply,
    PlacedCode.leftMul, Matrix.mul_apply, insertLeftUnit, Matrix.submatrix_apply, id, basisCol]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **The product law** (Lemma 13.19): the passage carries the product of the frame to the product after the
successive passage of the two factors. -/
theorem cable_prod (b : β) :
    L.cable b * (Q.prod ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.prod) * successiveCablePassage (L.cable b) (L.cable b) := by
  have u := L.cable_unitary b
  have succ := successiveCablePassage_unitary (L.cable b) (L.cable b) u.1 u.2 u.1 u.2
  have copyAdj := (L.cable_copy b).adjoint u.2 succ.1
  have hcopy : L.cable b * ((physicalCableCopy (n := Q.slots) Q.S.exchange Q.square Q.braid)ᴴ ⊗ₖ
      (1 : Matrix (M b).X (M b).X ℂ)) = ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ
        (physicalCableCopy (n := Q.slots) Q.S.exchange Q.square Q.braid)ᴴ) *
      successiveCablePassage (L.cable b) (L.cable b) := copyAdj
  have hsupp : L.cable b * (Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.proj) * L.cable b := L.cable_support b
  have hprod : Q.prod = Q.proj * (physicalCableCopy (n := Q.slots) Q.S.exchange Q.square Q.braid)ᴴ := rfl
  rw [hprod, ← kronecker_one_mul_kronecker_one, ← Matrix.mul_assoc, hsupp, Matrix.mul_assoc, hcopy,
    ← Matrix.mul_assoc, one_kronecker_mul_one_kronecker]

/-- **The passage of a left multiplication** (Lemma 13.19): `c (L(a) ⊗ 1) = (Σ_u B_u ⊗ L(e_u)) c`. -/
theorem cable_leftMul (b : β) (a : Matrix Q.Tup Unit ℂ) :
    L.cable b * (Q.leftMul a ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) =
      (∑ u, L.leftBlocks b a u ⊗ₖ Q.leftMul (basisCol u)) * L.cable b := by
  unfold PlacedCode.leftMul
  rw [← kronecker_one_mul_kronecker_one, ← Matrix.mul_assoc, L.cable_prod b, Matrix.mul_assoc,
    L.succ_insertLeftUnit b a, ← Matrix.mul_assoc, L.one_kron_prod_leftPass b a]

/-- **The passage of the frame through a letter** (Lemma 13.19, `c_Y : K Y → Y K`) in the chart of the regular
range. -/
def passK (b : β) : Matrix ((M b).X × Q.regularFrame.X) (Q.regularFrame.X × (M b).X) ℂ :=
  ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) * L.cable b * (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))

/-- The pass is a native map. -/
theorem passK_mem (b : β) : L.passK b ∈ (Q.regularFrame.tensor (M b)).Hom ((M b).tensor Q.regularFrame) :=
  comp_mem (tensor_mem Q.frameIncl_mem (M b).one_mem)
    (comp_mem (L.cable_mem b) (tensor_mem (M b).one_mem Q.frameProj_mem))

/-- The projection commutes with the adjoint cable. -/
theorem proj_cable_adj (b : β) : (Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (L.cable b)ᴴ =
    (L.cable b)ᴴ * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.proj) := by
  have u := L.cable_unitary b
  have hs : L.cable b * (Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.proj) * L.cable b := L.cable_support b
  calc (Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (L.cable b)ᴴ
      = (L.cable b)ᴴ * (L.cable b * (Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) * (L.cable b)ᴴ := by
        rw [← Matrix.mul_assoc, u.1, Matrix.one_mul]
    _ = _ := by rw [hs, Matrix.mul_assoc, Matrix.mul_assoc, u.2, Matrix.mul_one]

/-- The pass is an isometry. -/
theorem passK_iso (b : β) : (L.passK b)ᴴ * L.passK b = 1 := by
  have u := L.cable_unitary b
  have hs : L.cable b * (Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.proj) * L.cable b := L.cable_support b
  unfold passK
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose]
  calc (Q.frameInclᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * ((L.cable b)ᴴ *
        ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.frameIncl)) *
        (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) * L.cable b * (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)))
      = (Q.frameInclᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (L.cable b)ᴴ *
        (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.frameIncl) * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
        L.cable b * (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) := by simp only [Matrix.mul_assoc]
    _ = (Q.frameInclᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * ((L.cable b)ᴴ * L.cable b) *
        ((Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) := by
        rw [one_kronecker_mul_one_kronecker, Q.frameIncl_range, Matrix.mul_assoc _ _ (L.cable b), ← hs]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [u.1, Matrix.mul_one, kronecker_one_mul_kronecker_one, Q.proj_frameIncl, kronecker_one_mul_kronecker_one,
          Q.frameIncl_iso, Matrix.one_kronecker_one]

/-- The pass is a coisometry. -/
theorem passK_coiso (b : β) : L.passK b * (L.passK b)ᴴ = 1 := by
  have u := L.cable_unitary b
  unfold passK
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose]
  calc ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) * L.cable b * (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
        ((Q.frameInclᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * ((L.cable b)ᴴ *
          ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.frameIncl)))
      = ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) * L.cable b *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (Q.frameInclᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) *
        (L.cable b)ᴴ * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.frameIncl) := by simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) * (L.cable b * (L.cable b)ᴴ) *
        (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.proj) * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.frameIncl)) := by
        rw [kronecker_one_mul_kronecker_one, Q.frameIncl_range, Matrix.mul_assoc _ _ (L.cable b)ᴴ,
          L.proj_cable_adj b]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [u.2, Matrix.mul_one, one_kronecker_mul_one_kronecker, Q.proj_frameIncl, one_kronecker_mul_one_kronecker,
          Q.frameIncl_iso, Matrix.one_kronecker_one]

/-- The passage of a left multiplication, in the chart of the regular range. -/
theorem passK_leftK (b : β) (k : Matrix Q.regularFrame.X Unit ℂ) :
    L.passK b * (Q.leftK k ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (L.passK b)ᴴ =
      ∑ u, L.leftBlocks b (Q.frameIncl * k) u ⊗ₖ Q.leftK ((Q.frameIncl)ᴴ * basisCol u) := by
  have u0 := L.cable_unitary b
  have hl := L.cable_leftMul b (Q.frameIncl * k)
  have hs : L.cable b * (Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.proj) * L.cable b := L.cable_support b
  have hP : Q.proj * Q.leftMul (Q.frameIncl * k) = Q.leftMul (Q.frameIncl * k) := by
    unfold PlacedCode.leftMul; rw [← Matrix.mul_assoc, Q.proj_prod]
  have hK : ∀ v, Q.leftK ((Q.frameIncl)ᴴ * basisCol v) =
      (Q.frameIncl)ᴴ * Q.leftMul (basisCol v) * Q.frameIncl := by
    intro v
    show (Q.frameIncl)ᴴ * Q.leftMul (Q.frameIncl * ((Q.frameIncl)ᴴ * basisCol v)) * Q.frameIncl = _
    rw [← Matrix.mul_assoc Q.frameIncl, Q.frameIncl_range, Q.leftMul_proj]
  have h1 : (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (Q.leftK k ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
      (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))ᴴ =
      (Q.leftMul (Q.frameIncl * k) * Q.proj) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ) := by
    rw [kron_one_mul_mul]
    congr 1
    unfold PlacedCode.leftK
    calc Q.frameIncl * ((Q.frameIncl)ᴴ * Q.leftMul (Q.frameIncl * k) * Q.frameIncl) * (Q.frameIncl)ᴴ
        = (Q.frameIncl * (Q.frameIncl)ᴴ) * Q.leftMul (Q.frameIncl * k) * (Q.frameIncl * (Q.frameIncl)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Q.frameIncl_range, hP]
  have h2 : L.cable b * ((Q.leftMul (Q.frameIncl * k) * Q.proj) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
      (L.cable b)ᴴ = (∑ u, L.leftBlocks b (Q.frameIncl * k) u ⊗ₖ Q.leftMul (basisCol u)) *
        ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.proj) := by
    rw [← kronecker_one_mul_kronecker_one, ← Matrix.mul_assoc, hl, Matrix.mul_assoc _ (L.cable b), hs,
      Matrix.mul_assoc, Matrix.mul_assoc, u0.2, Matrix.mul_one]
  have h3 : ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) *
      ((∑ u, L.leftBlocks b (Q.frameIncl * k) u ⊗ₖ Q.leftMul (basisCol u)) *
        ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.proj)) * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)ᴴ =
      ∑ u, L.leftBlocks b (Q.frameIncl * k) u ⊗ₖ Q.leftK ((Q.frameIncl)ᴴ * basisCol u) := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one, hK v,
      Matrix.mul_assoc ((Q.frameIncl)ᴴ) (Q.leftMul (basisCol v) * Q.proj) Q.frameIncl,
      Matrix.mul_assoc (Q.leftMul (basisCol v)) Q.proj Q.frameIncl, Q.proj_frameIncl, ← Matrix.mul_assoc]
  unfold passK
  rw [conjTranspose_mul, conjTranspose_mul]
  calc ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) * L.cable b *
        (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (Q.leftK k ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))ᴴ * ((L.cable b)ᴴ *
          ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)ᴴ))
      = ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) * (L.cable b *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (Q.leftK k ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
          (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))ᴴ) * (L.cable b)ᴴ) *
        ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2, h3]

/-- **The passage of a left multiplication** in the chart of the regular range lies in `leftTensor`. -/
theorem passK_left (b : β) {ℓ : Matrix Q.regularFrame.X Q.regularFrame.X ℂ} (hℓ : ℓ ∈ Q.leftSpan) :
    L.passK b * (ℓ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (L.passK b)ᴴ ∈ leftTensor (M b).X Q.leftSpan := by
  let S := leftTensor (M b).X Q.leftSpan
  refine Submodule.span_induction (p := fun ℓ _ => L.passK b * (ℓ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
    (L.passK b)ᴴ ∈ S) ?_ ?_ ?_ ?_ hℓ
  · rintro _ ⟨k, rfl⟩
    rw [L.passK_leftK b k]
    exact Submodule.sum_mem _ fun v _ => Submodule.subset_span ⟨_, _, Q.leftK_mem_leftSpan _, rfl⟩
  · rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]; exact S.zero_mem
  · intro x y _ _ hx hy
    rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]; exact S.add_mem hx hy
  · intro c x _ hx
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]; exact S.smul_mem c hx

/-- **The copy projection of the opened letter at the copy `i`** (Lemma 13.19; Theorem 42.2, the projections
`θ_{X,i}=Σ_a R_K(γ_i e_a)⊗λ_X(a)`): the opened reader `Θ_i = ∑ₓ R(h_(i,x)) ⊗ λₓ`.
-/
def thetaK (b : β) (i : Fin (Q.slots + 2)) : Matrix (Q.regularFrame.X × (M b).X) (Q.regularFrame.X × (M b).X) ℂ :=
  ∑ x, Q.rightK x i ⊗ₖ L.reader b x

/-- The opened idempotents are hermitian. -/
theorem thetaK_herm (b : β) (i : Fin (Q.slots + 2)) : (L.thetaK b i)ᴴ = L.thetaK b i := by
  unfold thetaK
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_kronecker, Q.rightK_herm, L.reader_herm]

/-- The opened idempotents are orthogonal. -/
theorem thetaK_mul (b : β) (i j : Fin (Q.slots + 2)) :
    L.thetaK b i * L.thetaK b j = if i = j then L.thetaK b i else 0 := by
  unfold thetaK
  rw [Finset.sum_mul_sum]
  have e : ∀ x x', (Q.rightK x i ⊗ₖ L.reader b x) * (Q.rightK x' j ⊗ₖ L.reader b x') =
      if x = x' then (Q.rightK x i * Q.rightK x j) ⊗ₖ L.reader b x else 0 := by
    intro x x'
    rw [← Matrix.mul_kronecker_mul, L.reader_orth]
    split_ifs with h
    · subst h; rfl
    · rw [Matrix.kronecker_zero]
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Q.rightK_mul]
  split_ifs
  · rfl
  · simp only [Matrix.zero_kronecker, Finset.sum_const_zero]

/-- The opened idempotents sum to one. -/
theorem thetaK_sum (b : β) : ∑ i, L.thetaK b i = 1 := by
  unfold thetaK
  rw [Finset.sum_comm]
  have e : ∀ x, ∑ i, Q.rightK x i ⊗ₖ L.reader b x = (1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ) ⊗ₖ L.reader b x := by
    intro x
    rw [← Q.rightK_sum x]
    ext ⟨a, c⟩ ⟨a', c'⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  simp only [e]
  rw [one_kronecker_sum, L.reader_sum, Matrix.one_kronecker_one]

/-- The opened idempotents commute with the left span. -/
theorem thetaK_left (b : β) (i : Fin (Q.slots + 2)) {ℓ : Matrix Q.regularFrame.X Q.regularFrame.X ℂ}
    (hℓ : ℓ ∈ Q.leftSpan) :
    L.thetaK b i * (ℓ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) = (ℓ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * L.thetaK b i := by
  unfold thetaK
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Q.rightK_comm_leftSpan x i hℓ]

/-- The opened reader in the tuple coordinates. -/
theorem thetaK_eq (b : β) (i : Fin (Q.slots + 2)) :
    L.thetaK b i = ((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
      (∑ x, Q.rightPt x i ⊗ₖ L.reader b x) * (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) := by
  unfold thetaK
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rfl

/-- **The passage carries the opened reader to a sum of operators `B ⊗ L(e_u)`** (Lemma 13.23): the right linearity
of the opened reader. -/
theorem passK_thetaK (b : β) (i : Fin (Q.slots + 2)) :
    L.passK b * L.thetaK b i * (L.passK b)ᴴ =
      ∑ x, ∑ u, (L.leftBlocks b (Q.slotPt x i) u * L.reader b x) ⊗ₖ Q.leftK ((Q.frameIncl)ᴴ * basisCol u) := by
  have u0 := L.cable_unitary b
  have hs : L.cable b * (Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.proj) * L.cable b := L.cable_support b
  set Θ := ∑ x, Q.rightPt x i ⊗ₖ L.reader b x with hΘ
  have hPΘ : (Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * Θ = Θ := by
    rw [hΘ, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Q.proj_rightPt]
  have hΘP : Θ * (Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) = Θ := by
    rw [hΘ, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Q.rightPt_proj]
  have hII : (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
      ((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) = Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ) := by
    rw [kronecker_one_mul_kronecker_one, Q.frameIncl_range]
  have hinner : (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * L.thetaK b i *
      ((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) = Θ := by
    rw [L.thetaK_eq b i]
    calc (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
          (((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * Θ * (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) *
          ((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))
        = ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * ((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) *
          Θ * ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
            ((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) := by simp only [Matrix.mul_assoc]
      _ = Θ := by rw [hII, hPΘ, hΘP]
  have hcarried : L.cable b * Θ * (L.cable b)ᴴ =
      ∑ x, ∑ u, (L.leftBlocks b (Q.slotPt x i) u * L.reader b x) ⊗ₖ Q.leftMul (basisCol u) := by
    rw [Matrix.mul_assoc, hΘ, L.opened_inverse b i, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hl := L.cable_leftMul b (Q.slotPt x i)
    have e : L.cable b * (Q.leftPt x i ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (L.cable b)ᴴ =
        ∑ u, L.leftBlocks b (Q.slotPt x i) u ⊗ₖ Q.leftMul (basisCol u) := by
      change L.cable b * (Q.leftMul (Q.slotPt x i) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (L.cable b)ᴴ = _
      rw [hl, Matrix.mul_assoc, u0.2, Matrix.mul_one]
    calc L.cable b * ((Q.leftPt x i ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (L.cable b)ᴴ *
          (L.reader b x ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)))
        = (L.cable b * (Q.leftPt x i ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (L.cable b)ᴴ) *
          (L.reader b x ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [e, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  unfold passK
  rw [conjTranspose_mul, conjTranspose_mul]
  calc ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) * L.cable b *
        (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * L.thetaK b i *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))ᴴ * ((L.cable b)ᴴ *
          ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)ᴴ))
      = ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) * (L.cable b *
          ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * L.thetaK b i *
            ((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) * (L.cable b)ᴴ) *
          ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.frameIncl) := by
        rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_kronecker, conjTranspose_one,
          conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) * (L.cable b * Θ * (L.cable b)ᴴ) *
          ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.frameIncl) := by rw [hinner]
    _ = _ := by
        rw [hcarried, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Q.leftK_basis]

/-- **The opened reader is native**: it is the merge into the slot `i` after the adjoint of the action of the
reader. -/
theorem thetaK_mem (b : β) (i : Fin (Q.slots + 2)) :
    L.thetaK b i ∈ (Q.regularFrame.tensor (M b)).Hom (Q.regularFrame.tensor (M b)) := by
  have e : L.thetaK b i = (Q.mergeK i ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
      (assocMat Q.regularFrame (Q.codeObj 1) (M b))ᴴ *
      ((1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ) ⊗ₖ (readerAction (L.reader b))ᴴ) := by
    have hA : ∀ (k' : Q.regularFrame.X) (y' : (M b).X) (k₂ : Q.regularFrame.X) (w₂ : CodeWordIndex Q.C 1)
        (y₂ : (M b).X), ((Q.mergeK i ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
          (assocMat Q.regularFrame (Q.codeObj 1) (M b))ᴴ) (k', y') (k₂, (w₂, y₂)) =
          Q.rightK (w₂ 0) i k' k₂ * (if y' = y₂ then 1 else 0) := by
      intro k' y' k₂ w₂ y₂
      rw [Matrix.mul_apply, Finset.sum_eq_single ((k₂, w₂), y₂)]
      · simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, assocMat, Matrix.submatrix_apply,
          Matrix.one_apply, id, PlacedCode.mergeK_apply, Matrix.one_apply]
        simp
      · rintro ⟨⟨k₁, w₁⟩, y₁⟩ _ hne
        have hne' : ((k₂, w₂), y₂) ≠ ((k₁, w₁), y₁) := fun h => hne h.symm
        simp [Matrix.conjTranspose_apply, assocMat, Matrix.submatrix_apply, Matrix.one_apply, hne']
      · simp
    ext ⟨k', y'⟩ ⟨k, y⟩
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, hA, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      readerAction, Matrix.of_apply]
    unfold thetaK
    rw [Matrix.sum_apply]
    rw [Finset.sum_eq_single k (fun k₂ _ hk => by simp [hk]) (by simp)]
    simp only [ite_true, one_mul]
    refine (Fintype.sum_equiv (oneCodeIndex Q.C) _ _ (fun w => ?_)).symm
    rw [Finset.sum_eq_single y' (fun y₂ _ hy => by simp [Ne.symm hy]) (by simp)]
    have hr := congrFun (congrFun (L.reader_herm b (w 0)) y') y
    rw [Matrix.conjTranspose_apply] at hr
    simp only [ite_true, mul_one, Matrix.kroneckerMap_apply, hr]
    rfl
  rw [e]
  exact comp_mem (tensor_mem (Q.regularFrame.one_mem) (adjoint_mem Q.mirrorData (L.action_mem b)))
    (comp_mem (adjoint_mem Q.mirrorData (assocMat_mem Q.regularFrame (Q.codeObj 1) (M b)))
      (tensor_mem (Q.mergeK_mem i) (M b).one_mem))

/-- **The opening of the letters by the regular frame of the code** (Theorem 42.2 and Lemma 13.19). -/
def letterOpening (Mi : MirrorData R) : LetterOpening Mi M where
  K := Q.regularFrame
  r := Q.slots + 2
  unit := Q.frameUnit
  unit_mem := Q.frameUnit_mem
  unit_iso := Q.frameUnit_iso
  left := Q.leftSpan
  pass := L.passK
  pass_mem := L.passK_mem
  pass_iso := L.passK_iso
  pass_coiso := L.passK_coiso
  pass_left b ℓ hℓ := L.passK_left b hℓ
  theta := L.thetaK
  theta_mem := L.thetaK_mem
  theta_herm := L.thetaK_herm
  theta_mul := L.thetaK_mul
  theta_sum := L.thetaK_sum
  theta_left b i ℓ hℓ := L.thetaK_left b i hℓ
  theta_carried b i := by
    rw [L.passK_thetaK b i]
    exact Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun u _ =>
      Submodule.subset_span ⟨_, _, Q.leftK_mem_leftSpan _, rfl⟩

end CodeLetters

end SymPlGH.Even.Support
