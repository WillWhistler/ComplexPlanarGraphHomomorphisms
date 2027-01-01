module

public import SymPlGH.Evaluation.Frames.MergedFrameLaws

/-!
# Rule 3 of Lemma 13.27 from the laws of the merges

See Lemma 13.27: in code coordinates `d_i(β_j^* ⊗ I_E)` multiplies by `[u_s(j) = v_s(i)]`. Thus on
`K` it is `Σ_(g : g_s(i) = j) π_g^* π_g`. See also Lemma 13.19: the merges `β_j = m(I ⊗ γ_j)` into two places are
orthogonal and carry the star of the codes.

For a resolved frame `Fr` with product `m`, unit `η` and slot action `α`, and images `γ_j(c)` of the line coordinates
at the places, with the right merges `R_(c,j) = m(· ⊗ γ_j(c))` (`mergeRight`) and the left merges
`L_(c,i) = m(γ_i(c) ⊗ ·)` (`mergeLeft`):

* `ResolvedFrame.mul_unitCol_left`, `ResolvedFrame.mul_columnTensor_assoc`, `ResolvedFrame.α_mul_columnTensor`,
  `ResolvedFrame.framePi_mul_columnTensor`: the unit and the associativity of `m` on vectors, the slot action by
  algebra automorphisms, and `π_g(x ⊗ y) = m(x ⊗ α_g y)`.
* `cup_images_eq`: **the cup of the codes merged into two places reads the equality of the places**,
  `Σ_(c,c') cup(c, c') m(γ_j(c) ⊗ γ_(j')(c')) = [j = j'] η`, from the orthogonality of the merges and their adjoint
  law, when the star of the codes is the transposed cup `κ(c, c') = cup(c', c)`.
* `framePi_mul_pairCup`: `π_g T(j, i) = [g i = j] π_g` for the pair test
  `T(j, i) = Σ_(c,c') cup(c, c') R_(c,j) ⊗ L_(c',i)`, when the slot action moves the images (`α_g γ_i = γ_(g i)`).
* `pairTest_of_laws`: **rule 3**, `T(j, i) = Σ_(g : g i = j) π_gᴴ π_g`, by the completeness `Σ_g π_gᴴ π_g = 1`, for
  merges that are orthogonal, whose star of the codes is the transposed cup, and whose images are moved by the slot
  action; on a merged frame `MergedFrame.pairTest` (from the fields `merges_orth`, `frobLaws`, `adj_cup`,
  `image_move`) and `MergedFrame.pairTest'` in the notation of the merged frame.

In the plane: the code line carrying the cup runs between the two frames, merged into the place `j` of the first frame
on its right side and into the place `i` of the second frame on its left side; moving the second frame by `g` brings
the place `i` next to the place `g i` of the first, and the cup merged into two places of one frame is the unit at
equal places and zero otherwise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Matrix Kronecker

/-- Two maps agreeing on all tensors of two columns are equal. -/
theorem ext_columnTensor {I A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {M N : Matrix I (A × B) ℂ} (h : ∀ x : Matrix A Unit ℂ, ∀ y : Matrix B Unit ℂ,
      M * columnTensor x y = N * columnTensor x y) : M = N := by
  ext r ⟨a, b⟩
  have e := congrFun (congrFun (h (basisCol a) (basisCol b)) r) ()
  rw [MergedFrame.mul_colTensor_basis, MergedFrame.mul_colTensor_basis] at e
  exact e

/-- A right merge applied to a vector is the multiplication of the vector with the merged image. -/
theorem mergeRight_mul_vec {k : ℕ} {P Q : Type} (m : Matrix (Fin k) (Fin k × Fin k) ℂ)
    (γ : P → Q → Matrix (Fin k) Unit ℂ) (c : P) (j : Q) (w : Matrix (Fin k) Unit ℂ) :
    mergeRight m γ c j * w = m * columnTensor w (γ c j) :=
  MergedFrame.mulRight_vec m (γ c j) w

/-- A left merge applied to a vector is the multiplication of the merged image with the vector. -/
theorem mergeLeft_mul_vec {k : ℕ} {P Q : Type} (m : Matrix (Fin k) (Fin k × Fin k) ℂ)
    (γ : P → Q → Matrix (Fin k) Unit ℂ) (c : P) (j : Q) (w : Matrix (Fin k) Unit ℂ) :
    mergeLeft m γ c j * w = m * columnTensor (γ c j) w :=
  MergedFrame.mulLeft_vec m (γ c j) w

namespace ResolvedFrame

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] {k : ℕ} (Fr : ResolvedFrame Γ k)

/-- The unit of a resolved frame as a column. -/
def unitCol : Matrix (Fin k) Unit ℂ := Matrix.of fun i _ => Fr.unit i

/-- **`m(η ⊗ v) = v`.** -/
theorem mul_unitCol_left (v : Matrix (Fin k) Unit ℂ) : Fr.mul * columnTensor Fr.unitCol v = v := by
  ext i ⟨⟩
  simp only [Matrix.mul_apply, columnTensor_apply, Fintype.sum_prod_type, unitCol, Matrix.of_apply]
  rw [Finset.sum_comm]
  calc ∑ b, ∑ a, Fr.mul i (a, b) * (Fr.unit a * v b ()) = ∑ b, (∑ a, Fr.unit a * Fr.mul i (a, b)) * v b () := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = v i () := by
        simp only [Fr.unit_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The product of a resolved frame is associative on vectors**: `m(v ⊗ m(w ⊗ u)) = m(m(v ⊗ w) ⊗ u)`. -/
theorem mul_columnTensor_assoc (v w u : Matrix (Fin k) Unit ℂ) :
    Fr.mul * columnTensor v (Fr.mul * columnTensor w u) = Fr.mul * columnTensor (Fr.mul * columnTensor v w) u := by
  ext i ⟨⟩
  simp only [Matrix.mul_apply, columnTensor_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  have key := fun a c d => Fr.mul_assoc i a c d
  calc ∑ a, ∑ b, ∑ c, ∑ d, Fr.mul i (a, b) * (v a () * (Fr.mul b (c, d) * (w c () * u d ())))
      = ∑ a, ∑ c, ∑ d, v a () * w c () * u d () * ∑ t, Fr.mul i (a, t) * Fr.mul t (c, d) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ a, ∑ c, ∑ d, v a () * w c () * u d () * ∑ t, Fr.mul i (t, d) * Fr.mul t (a, c) := by
        simp only [key]
    _ = _ := by
        rw [MergedFrame.sum_four_swap]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring

/-- **The slot action is by algebra automorphisms**: `α_g m = m (α_g ⊗ α_g)`. -/
theorem α_mul_mul (g : Γ) : Fr.α g * Fr.mul = Fr.mul * (Fr.α g ⊗ₖ Fr.α g) := by
  ext i ⟨a, b⟩
  rw [Matrix.mul_apply, Fr.α_mul_hom g i a b, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [kronecker_apply]
  ring

/-- **The slot action is by algebra automorphisms**, on vectors: `α_g m(a ⊗ b) = m(α_g a ⊗ α_g b)`. -/
theorem α_mul_columnTensor (g : Γ) (a b : Matrix (Fin k) Unit ℂ) :
    Fr.α g * (Fr.mul * columnTensor a b) = Fr.mul * columnTensor (Fr.α g * a) (Fr.α g * b) := by
  rw [← Matrix.mul_assoc, Fr.α_mul_mul, Matrix.mul_assoc, kronecker_mul_columnTensor]

/-- **`π_g(x ⊗ y) = m(x ⊗ α_g y)`.** -/
theorem framePi_mul_columnTensor (g : Γ) (x y : Matrix (Fin k) Unit ℂ) :
    framePi Fr.mul Fr.α g * columnTensor x y = Fr.mul * columnTensor x (Fr.α g * y) := by
  ext i ⟨⟩
  simp only [framePi, Matrix.mul_apply, Matrix.of_apply, columnTensor_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end ResolvedFrame

section PairTest

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (image : P → Q → Matrix (Fin k) Unit ℂ) (lineMul : Matrix P (P × P) ℂ) (lineUnit : P → ℂ) (κ : Matrix P P ℂ)

/-- **The cup of the codes merged into two places reads the equality of the places** (Lemmas 13.19 and 13.27):
`Σ_(c,c') cup(c, c') m(γ_j(c) ⊗ γ_(j')(c')) = [j = j'] η`, from the orthogonality of the merges into two places and
their adjoint law, when the star of the codes is the transposed cup. -/
theorem cup_images_eq {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] (Fr : ResolvedFrame Γ k)
    (orth : ∀ j j', ∑ c, mergeRight Fr.mul image c j * (mergeRight Fr.mul image c j')ᴴ = if j = j' then 1 else 0)
    (adj : ∀ c j, (mergeRight Fr.mul image c j)ᴴ = ∑ c', κ c c' • mergeRight Fr.mul image c' j)
    (hκ : ∀ c c', κ c c' = codeCup lineMul lineUnit c' c) (j j' : Q) :
    ∑ c, ∑ c', codeCup lineMul lineUnit c c' • (Fr.mul * columnTensor (image c j) (image c' j')) =
      if j = j' then Fr.unitCol else 0 := by
  have hR : ∀ c, mergeRight Fr.mul image c j' * (mergeRight Fr.mul image c j)ᴴ * Fr.unitCol =
      ∑ c', codeCup lineMul lineUnit c' c • (Fr.mul * columnTensor (image c' j) (image c j')) := by
    intro c
    rw [adj c j, Matrix.mul_assoc, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hκ, mergeRight_mul_vec, mergeRight_mul_vec, Fr.mul_unitCol_left]
  have h := congrArg (· * Fr.unitCol) (orth j' j)
  simp only [Matrix.sum_mul] at h
  rw [Finset.sum_congr rfl fun c _ => hR c, Finset.sum_comm] at h
  refine h.trans ?_
  by_cases hj : j = j'
  · rw [ite_eq_left hj.symm, ite_eq_left hj, Matrix.one_mul]
  · rw [ite_eq_right (Ne.symm hj), ite_eq_right hj, Matrix.zero_mul]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} (Fr : ResolvedFrame (SlotPerm slots) k)
  (e : Q ≃ Σ s, Fin (slots s))

/-- **`π_g T(j, i) = [g i = j] π_g`** for the pair test `T(j, i) = Σ_(c,c') cup(c, c') R_(c,j) ⊗ L_(c',i)` (Lemma 13.27
rule 3): moving the second frame by `g` brings the place `i` next to the place `g i` of the first. -/
theorem framePi_mul_pairCup
    (orth : ∀ j j', ∑ c, mergeRight Fr.mul image c j * (mergeRight Fr.mul image c j')ᴴ = if j = j' then 1 else 0)
    (adj : ∀ c j, (mergeRight Fr.mul image c j)ᴴ = ∑ c', κ c c' • mergeRight Fr.mul image c' j)
    (hκ : ∀ c c', κ c c' = codeCup lineMul lineUnit c' c)
    (move : ∀ g c j, Fr.α g * image c j = image c (placeMove e g j)) (i j : Q) (g : SlotPerm slots) :
    framePi Fr.mul Fr.α g * ∑ c, ∑ c', codeCup lineMul lineUnit c c' •
        (mergeRight Fr.mul image c j ⊗ₖ mergeLeft Fr.mul image c' i) =
      if placeMove e g i = j then framePi Fr.mul Fr.α g else 0 := by
  refine ext_columnTensor fun x y => ?_
  have hterm : ∀ c c', framePi Fr.mul Fr.α g * ((mergeRight Fr.mul image c j ⊗ₖ mergeLeft Fr.mul image c' i) *
      columnTensor x y) = Fr.mul * columnTensor x (Fr.mul * columnTensor
        (Fr.mul * columnTensor (image c j) (image c' (placeMove e g i))) (Fr.α g * y)) := by
    intro c c'
    rw [kronecker_mul_columnTensor, Fr.framePi_mul_columnTensor, mergeRight_mul_vec, mergeLeft_mul_vec,
      Fr.α_mul_columnTensor, move, ← Fr.mul_columnTensor_assoc x, Fr.mul_columnTensor_assoc (image c j)]
  have hz : ∀ (v : Matrix (Fin k) Unit ℂ), columnTensor (0 : Matrix (Fin k) Unit ℂ) v = 0 := fun v => by
    ext ⟨a, b⟩ ⟨⟩
    simp
  have hz' : ∀ (v : Matrix (Fin k) Unit ℂ), columnTensor v (0 : Matrix (Fin k) Unit ℂ) = 0 := fun v => by
    ext ⟨a, b⟩ ⟨⟩
    simp
  calc framePi Fr.mul Fr.α g * (∑ c, ∑ c', codeCup lineMul lineUnit c c' •
        (mergeRight Fr.mul image c j ⊗ₖ mergeLeft Fr.mul image c' i)) * columnTensor x y
      = ∑ c, ∑ c', codeCup lineMul lineUnit c c' • (framePi Fr.mul Fr.α g *
          ((mergeRight Fr.mul image c j ⊗ₖ mergeLeft Fr.mul image c' i) * columnTensor x y)) := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = Fr.mul * columnTensor x (Fr.mul * columnTensor (∑ c, ∑ c', codeCup lineMul lineUnit c c' •
          (Fr.mul * columnTensor (image c j) (image c' (placeMove e g i)))) (Fr.α g * y)) := by
        simp only [hterm, MergedFrame.colTensor_sum_left, MergedFrame.colTensor_sum_right,
          MergedFrame.colTensor_smul_left, MergedFrame.colTensor_smul_right, Matrix.mul_sum, Matrix.mul_smul]
    _ = (if placeMove e g i = j then framePi Fr.mul Fr.α g else 0) * columnTensor x y := by
        rw [cup_images_eq image lineMul lineUnit κ Fr orth adj hκ j (placeMove e g i)]
        by_cases h : placeMove e g i = j
        · rw [ite_eq_left h.symm, ite_eq_left h, Fr.mul_unitCol_left, Fr.framePi_mul_columnTensor]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Matrix.zero_mul, hz, Matrix.mul_zero, hz',
            Matrix.mul_zero]

/-- **Rule 3 of Lemma 13.27 from the laws of the merges**: the code cup between a right merge into the place `j` of a
first frame and a left merge into the place `i` of a second frame is the sum of the projections `π_gᴴ π_g` over the
slot permutations moving `i` to `j` — the field `MergedFrame.pairTest`, for merges into two places that are
orthogonal, whose star of the codes is the transposed cup, and whose images are moved by the slot action. -/
theorem pairTest_of_laws
    (orth : ∀ j j', ∑ c, mergeRight Fr.mul image c j * (mergeRight Fr.mul image c j')ᴴ = if j = j' then 1 else 0)
    (adj : ∀ c j, (mergeRight Fr.mul image c j)ᴴ = ∑ c', κ c c' • mergeRight Fr.mul image c' j)
    (hκ : ∀ c c', κ c c' = codeCup lineMul lineUnit c' c)
    (move : ∀ g c j, Fr.α g * image c j = image c (placeMove e g j)) (i j : Q) :
    ∑ c, ∑ c', codeCup lineMul lineUnit c c' • (mergeRight Fr.mul image c j ⊗ₖ mergeLeft Fr.mul image c' i) =
      ∑ g ∈ Finset.univ.filter (fun g => placeMove e g i = j), (framePi Fr.mul Fr.α g)ᴴ * framePi Fr.mul Fr.α g := by
  refine (Matrix.one_mul _).symm.trans ?_
  rw [← Fr.pi_complete, Matrix.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mul_assoc, framePi_mul_pairCup image lineMul lineUnit κ Fr e orth adj hκ move i j g]
  by_cases h : placeMove e g i = j
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, Matrix.mul_zero]

end PairTest

namespace MergedFrame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k)

/-- **Rule 3 of Lemma 13.27 in a merged frame**: the code cup between a right merge into the place `j` of a first frame
and a left merge into the place `i` of a second frame is the sum of the projections `π_gᴴ π_g` over the slot
permutations moving `i` to `j`; by the orthogonality of the merges, their adjoint law with the transposed cup as the
star of the codes, and the slot action on the images. -/
theorem pairTest (i j : MF.Q) :
    ∑ c, ∑ c', codeCup MF.lineMul MF.lineUnit c c' •
        (mergeRight MF.Fr.mul MF.image c j ⊗ₖ mergeLeft MF.Fr.mul MF.image c' i) =
      ∑ g ∈ Finset.univ.filter (fun g => placeMove MF.slotEquiv g i = j),
        (framePi MF.Fr.mul MF.Fr.α g)ᴴ * framePi MF.Fr.mul MF.Fr.α g :=
  pairTest_of_laws MF.image MF.lineMul MF.lineUnit MF.lineAdj MF.Fr MF.slotEquiv MF.merges_orth MF.frobLaws.adj
    MF.adj_cup MF.image_move i j

/-- The pair test: summing the cup-weighted tensors of the merges into slots `j` and `i` gives the
    sum of the resolution projections of the slot permutations moving `i` to `j` (Lemma 13.27). -/
theorem pairTest' (i j : MF.Q) :
    ∑ c, ∑ c', MF.cup c c' • (MF.z c j ⊗ₖ MF.slotLeft c' i) =
      ∑ g ∈ Finset.univ.filter (fun g => MF.move g i = j), MF.resProj g :=
  MF.pairTest i j

end MergedFrame

end SymPlGH.Evaluation.Frames
