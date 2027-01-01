module

public import SymPlGH.Paper.Section15StepsLifts

/-!
# Section 15.11, Lemma 15.43(i): passing a map of the host, read on the entries of the passages

For passages `c₁, c₂, c₃` of an object `X` through three wires and a map `f : 𝒯₁ ⊗ 𝒯₂ → 𝒯₃`:

* `PassesHostMap c₁ c₂ c₃ f`: `c₃ (1 ⊗ f) = (f ⊗ 1)(1 ⊗ c₂)(c₁ ⊗ 1)`, the object passes the map `f`;
* `passesHostMap_iff_blocks`: the same, read on the entries `B(y, x)` of the passages:
  `B₃(y, x) f = f ∑_z B₁(z, x) ⊗ B₂(y, z)`;
* `passesVector_iff_blocks`: `c (x ⊗ u) = u ⊗ x` for every `x`, read on the entries;
* `keeps_iff_blocks`: a passage commutes with a projection `π` of the object, read on the entries;
* `passageBlock_compressToRange`: the entries of a passage compressed to the range of an isometry;
* `compress_passes`, `compress_adj_blocks`, `compress_mul_adj_blocks`: passing a map, and the two
  unitarity conditions on a range, go over to the compression to the range of an isometry `ι`
  whose projection `ι ιᴴ` commutes with the passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Range

variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]

/-- `cᴴ c = 1 ⊗ P` on the entries: `∑_d B(d, a)ᴴ B(d, b) = [a = b] P`. -/
theorem hostSupply_adj_mul_iff (c : Matrix (X × D) (D × X) ℂ) (P : Matrix X X ℂ) :
    cᴴ * c = (1 : Matrix D D ℂ) ⊗ₖ P ↔
      ∀ a b, ∑ d, (passageBlock c d a)ᴴ * passageBlock c d b = if a = b then P else 0 := by
  constructor
  · intro h a b
    ext x y
    have e := congrFun (congrFun h (a, x)) (b, y)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply] at e
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
    rw [Finset.sum_comm, e]
    split_ifs <;> simp
  · intro h
    ext ⟨a, x⟩ ⟨b, y⟩
    have e := congrFun (congrFun (h a b) x) y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [Finset.sum_comm, e]
    split_ifs <;> simp

/-- `c cᴴ = P ⊗ 1` on the entries: `∑_d B(a, d) B(b, d)ᴴ = [a = b] P`. -/
theorem hostSupply_mul_adj_iff (c : Matrix (X × D) (D × X) ℂ) (P : Matrix X X ℂ) :
    c * cᴴ = P ⊗ₖ (1 : Matrix D D ℂ) ↔
      ∀ a b, ∑ d, passageBlock c a d * (passageBlock c b d)ᴴ = if a = b then P else 0 := by
  constructor
  · intro h a b
    ext x y
    have e := congrFun (congrFun h (x, a)) (y, b)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply] at e
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
    rw [e]
    split_ifs <;> simp
  · intro h
    ext ⟨x, a⟩ ⟨y, b⟩
    have e := congrFun (congrFun (h a b) x) y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [e]
    split_ifs <;> simp

/-- The entries of a passage on a range are Hermitian projections below the range. -/
theorem PassageOnRange.hostSupply_herm {Q : Matrix X X ℂ} {c : Matrix (X × D) (D × X) ℂ}
    (h : PassageOnRange Q c) (a b : D) : (passageBlock c a b)ᴴ = passageBlock c a b := by
  obtain ⟨h1, -, h3, h4, -, -⟩ := h
  have hs := (hostSupply_adj_mul_iff c Q).1 h1 b b
  rw [if_pos rfl] at hs
  have e : (passageBlock c a b)ᴴ * passageBlock c a b = passageBlock c a b := by
    calc (passageBlock c a b)ᴴ * passageBlock c a b
        = ∑ i, (passageBlock c i b)ᴴ * (passageBlock c i b * passageBlock c a b) := by
          rw [Finset.sum_eq_single a]
          · rw [h4, if_pos rfl]
          · intro i _ hi; rw [h4, if_neg hi, Matrix.mul_zero]
          · simp
      _ = Q * passageBlock c a b := by
          rw [← hs, Matrix.sum_mul]; simp only [Matrix.mul_assoc]
      _ = passageBlock c a b := (h3 a b).2
  rw [← e, conjTranspose_mul, conjTranspose_conjTranspose]

end Range

section Map

variable {Xo T₁ T₂ T₃ : Type} [Fintype Xo] [DecidableEq Xo] [Fintype T₁] [DecidableEq T₁]
  [Fintype T₂] [DecidableEq T₂] [Fintype T₃] [DecidableEq T₃]

/-- **The object passes the map `f : 𝒯₁ ⊗ 𝒯₂ → 𝒯₃`**: `c₃ (1 ⊗ f) = (f ⊗ 1)(1 ⊗ c₂)(c₁ ⊗ 1)`, for the
passages `c₁`, `c₂`, `c₃` of the object through the three wires. -/
def PassesHostMap (c₁ : Matrix (T₁ × Xo) (Xo × T₁) ℂ) (c₂ : Matrix (T₂ × Xo) (Xo × T₂) ℂ)
    (c₃ : Matrix (T₃ × Xo) (Xo × T₃) ℂ) (f : Matrix T₃ (T₁ × T₂) ℂ) : Prop :=
  c₃ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ f) =
    (f ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix T₁ T₁ ℂ) ⊗ₖ c₂).submatrix (Equiv.prodAssoc T₁ T₂ Xo) id) *
      ((c₁ ⊗ₖ (1 : Matrix T₂ T₂ ℂ)).submatrix (Equiv.prodAssoc T₁ Xo T₂).symm (Equiv.prodAssoc Xo T₁ T₂).symm)

theorem passesHostMap_lhs_apply (c₃ : Matrix (T₃ × Xo) (Xo × T₃) ℂ) (f : Matrix T₃ (T₁ × T₂) ℂ)
    (t : T₃) (y x : Xo) (p : T₁ × T₂) :
    (c₃ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ f)) (t, y) (x, p) = (passageBlock c₃ y x * f) t p := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, passageBlock]
  rw [Finset.sum_comm]
  simp

theorem passesHostMap_rhs_apply (c₁ : Matrix (T₁ × Xo) (Xo × T₁) ℂ) (c₂ : Matrix (T₂ × Xo) (Xo × T₂) ℂ)
    (f : Matrix T₃ (T₁ × T₂) ℂ) (t : T₃) (y x : Xo) (p : T₁ × T₂) :
    ((f ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix T₁ T₁ ℂ) ⊗ₖ c₂).submatrix (Equiv.prodAssoc T₁ T₂ Xo) id) *
      ((c₁ ⊗ₖ (1 : Matrix T₂ T₂ ℂ)).submatrix (Equiv.prodAssoc T₁ Xo T₂).symm
        (Equiv.prodAssoc Xo T₁ T₂).symm)) (t, y) (x, p) =
      (f * ∑ z, passageBlock c₁ z x ⊗ₖ passageBlock c₂ y z) t p := by
  obtain ⟨t₁, t₂⟩ := p
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, passageBlock,
    submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, Matrix.sum_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- **Passing a map, on the entries of the passages**: `B₃(y, x) f = f ∑_z B₁(z, x) ⊗ B₂(y, z)`. -/
theorem passesHostMap_iff_blocks (c₁ : Matrix (T₁ × Xo) (Xo × T₁) ℂ) (c₂ : Matrix (T₂ × Xo) (Xo × T₂) ℂ)
    (c₃ : Matrix (T₃ × Xo) (Xo × T₃) ℂ) (f : Matrix T₃ (T₁ × T₂) ℂ) :
    PassesHostMap c₁ c₂ c₃ f ↔
      ∀ y x, passageBlock c₃ y x * f = f * ∑ z, passageBlock c₁ z x ⊗ₖ passageBlock c₂ y z := by
  constructor
  · intro h y x
    ext t p
    have e := congrFun (congrFun h (t, y)) (x, p)
    rwa [passesHostMap_lhs_apply, passesHostMap_rhs_apply] at e
  · intro h
    ext ⟨t, y⟩ ⟨x, p⟩
    rw [passesHostMap_lhs_apply, passesHostMap_rhs_apply, h]

end Map

section Vector

variable {Xo T : Type} [Fintype Xo] [DecidableEq Xo] [Fintype T] [DecidableEq T]

/-- **A vector `u` passes unchanged, on the entries**: `c (x ⊗ u) = u ⊗ x` for every `x` if and only
if `B(y, x) u = [y = x] u`. -/
theorem passesVector_iff_blocks (c : Matrix (T × Xo) (Xo × T) ℂ) (u : T → ℂ) :
    (∀ x : Xo → ℂ, c *ᵥ (fun p => x p.1 * u p.2) = fun r => u r.1 * x r.2) ↔
      ∀ y x, passageBlock c y x *ᵥ u = if y = x then u else 0 := by
  have key : ∀ (x : Xo → ℂ) (t : T) (y : Xo),
      (c *ᵥ (fun p => x p.1 * u p.2)) (t, y) = ∑ x', x x' * (passageBlock c y x' *ᵥ u) t := by
    intro x t y
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, passageBlock, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  constructor
  · intro h y x
    ext t
    have e := congrFun (h (Pi.single x 1)) (t, y)
    rw [key] at e
    rw [Finset.sum_eq_single x (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
      (by simp), Pi.single_eq_same, one_mul] at e
    rw [e]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, Pi.single_eq_of_ne hyx]
  · intro h x
    ext ⟨t, y⟩
    rw [key]
    simp only [h]
    rw [Finset.sum_eq_single y (fun b _ hb => by rw [if_neg (Ne.symm hb)]; simp) (by simp)]
    simp [mul_comm]

end Vector

section Compress

variable {Xo S T : Type} [Fintype Xo] [DecidableEq Xo] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- **A passage commutes with a projection `π` of the object, on the entries.** -/
theorem keeps_iff_blocks (C : Matrix (T × S) (S × T) ℂ) (π : Matrix S S ℂ) :
    ((1 : Matrix T T ℂ) ⊗ₖ π) * C = C * (π ⊗ₖ (1 : Matrix T T ℂ)) ↔
      ∀ a b, ∑ c, π a c • passageBlock C c b = ∑ c, π c b • passageBlock C a c := by
  constructor
  · intro h a b
    ext t t'
    have e := congrFun (congrFun h (t, a)) (b, t')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at e
    simpa [Matrix.sum_apply, passageBlock, mul_comm] using e
  · intro h
    ext ⟨t, a⟩ ⟨b, t'⟩
    have e := congrFun (congrFun (h a b) t) t'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simpa [Matrix.sum_apply, passageBlock, mul_comm] using e

/-- **The entries of a compressed passage**: for `s = (1 ⊗ ιᴴ) C (ι ⊗ 1)(1 ⊗ E)`,
`B_s(y, x) = ∑_{a,b} ῑ(a, y) ι(b, x) B_C(a, b) E`. -/
theorem passageBlock_compressToRange (C : Matrix (T × S) (S × T) ℂ) (ι : Matrix S Xo ℂ) (E : Matrix T T ℂ) (y x : Xo) :
    passageBlock (((1 : Matrix T T ℂ) ⊗ₖ ιᴴ) * C * (ι ⊗ₖ (1 : Matrix T T ℂ)) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ E)) y x =
      ∑ a, ∑ b, (star (ι a y) * ι b x) • (passageBlock C a b * E) := by
  ext t t'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_comm.trans ?_
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

end Compress

section Families

variable {Xo S T T₁ T₂ T₃ : Type} [Fintype Xo] [DecidableEq Xo] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T] [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
  [Fintype T₃] [DecidableEq T₃]

theorem hostSupply_sum_kron {ι A B A' B' : Type} [Fintype ι] (N : ι → Matrix A B ℂ) (M : Matrix A' B' ℂ) :
    (∑ i, N i) ⊗ₖ M = ∑ i, N i ⊗ₖ M := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem hostSupply_kron_sum {ι A B A' B' : Type} [Fintype ι] (M : Matrix A B ℂ) (N : ι → Matrix A' B' ℂ) :
    M ⊗ₖ (∑ i, N i) = ∑ i, M ⊗ₖ N i := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- **The compression of a family of entries** `B(a, b)` to the range of `ι`:
`∑_{a,b} ῑ(a, y) ι(b, x) B(a, b)`. -/
def compressFamily {U : Type} [Fintype U] (ι : Matrix S Xo ℂ) (B : S → S → Matrix U U ℂ) (y x : Xo) :
    Matrix U U ℂ :=
  ∑ a, ∑ b, (star (ι a y) * ι b x) • B a b

/-- A family commutes with the projection `π = ι ιᴴ`, in the form of `keeps_iff_blocks`. -/
def FamilyKeeps {U : Type} [Fintype U] (ι : Matrix S Xo ℂ) (B : S → S → Matrix U U ℂ) : Prop :=
  ∀ a b, ∑ c, (ι * ιᴴ) a c • B c b = ∑ c, (ι * ιᴴ) c b • B a c

theorem family_slide {U : Type} [Fintype U] {ι : Matrix S Xo ℂ} (hι : ιᴴ * ι = 1) {B : S → S → Matrix U U ℂ}
    (hk : FamilyKeeps ι B) (z : S) (x : Xo) :
    ∑ b, ι b x • B z b = ∑ w, ι z w • compressFamily ι B w x := by
  have hπι : ∀ b, ∑ d, (ι * ιᴴ) b d * ι d x = ι b x := by
    intro b
    have e : (ι * ιᴴ * ι) b x = ι b x := by rw [Matrix.mul_assoc, hι, Matrix.mul_one]
    rw [Matrix.mul_apply] at e
    exact e
  calc ∑ b, ι b x • B z b
      = ∑ b, ∑ d, ((ι * ιᴴ) b d * ι d x) • B z b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_smul, hπι]
    _ = ∑ d, ι d x • ∑ b, (ι * ιᴴ) b d • B z b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [smul_smul, mul_comm]
    _ = ∑ d, ι d x • ∑ b, (ι * ιᴴ) z b • B b d := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hk z d]
    _ = ∑ w, ι z w • compressFamily ι B w x := by
        unfold compressFamily
        have hl : ∀ d : S, ι d x • ∑ b, (ι * ιᴴ) z b • B b d =
            ∑ b, (∑ w, ι z w * (star (ι b w) * ι d x)) • B b d := by
          intro d
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [smul_smul, Matrix.mul_apply, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [conjTranspose_apply]
          ring
        have hr : ∀ w : Xo, ι z w • ∑ a, ∑ b, (star (ι a w) * ι b x) • B a b =
            ∑ a, ∑ b, (ι z w * (star (ι a w) * ι b x)) • B a b := by
          intro w
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [smul_smul]
        simp only [hl, hr]
        rw [Finset.sum_comm (s := Finset.univ (α := S)) (t := Finset.univ (α := S))]
        rw [Finset.sum_comm (s := Finset.univ (α := Xo))]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm (s := Finset.univ (α := Xo))]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_smul]

/-- **Passing a map goes over to the compression**: if the entries satisfy
`B₃(a, b) f = f ∑_z B₁(z, b) ⊗ B₂(a, z)` and the first family commutes with `ι ιᴴ`, so do the compressed
entries. -/
theorem compress_passes {ι : Matrix S Xo ℂ} (hι : ιᴴ * ι = 1) {B₁ : S → S → Matrix T₁ T₁ ℂ}
    {B₂ : S → S → Matrix T₂ T₂ ℂ} {B₃ : S → S → Matrix T₃ T₃ ℂ} {f : Matrix T₃ (T₁ × T₂) ℂ}
    (hk : FamilyKeeps ι B₁) (h : ∀ a b, B₃ a b * f = f * ∑ z, B₁ z b ⊗ₖ B₂ a z) (y x : Xo) :
    compressFamily ι B₃ y x * f =
      f * ∑ w, compressFamily ι B₁ w x ⊗ₖ compressFamily ι B₂ y w := by
  have core : ∑ a, ∑ b, (star (ι a y) * ι b x) • ∑ z, B₁ z b ⊗ₖ B₂ a z =
      ∑ w, compressFamily ι B₁ w x ⊗ₖ compressFamily ι B₂ y w := by
    calc ∑ a, ∑ b, (star (ι a y) * ι b x) • ∑ z, B₁ z b ⊗ₖ B₂ a z
        = ∑ a, ∑ z, star (ι a y) • ((∑ b, ι b x • B₁ z b) ⊗ₖ B₂ a z) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hostSupply_sum_kron, Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.smul_kronecker, smul_smul]
      _ = ∑ a, ∑ z, star (ι a y) • ((∑ w, ι z w • compressFamily ι B₁ w x) ⊗ₖ B₂ a z) := by
          simp only [family_slide hι hk]
      _ = ∑ w, ∑ a, ∑ z, (star (ι a y) * ι z w) • (compressFamily ι B₁ w x ⊗ₖ B₂ a z) := by
          have hz : ∀ a z, star (ι a y) • ((∑ w, ι z w • compressFamily ι B₁ w x) ⊗ₖ B₂ a z) =
              ∑ w, (star (ι a y) * ι z w) • (compressFamily ι B₁ w x ⊗ₖ B₂ a z) := by
            intro a z
            rw [hostSupply_sum_kron, Finset.smul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Matrix.smul_kronecker, smul_smul]
          simp only [hz]
          refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
          exact Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun w _ => ?_
          unfold compressFamily
          rw [hostSupply_kron_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hostSupply_kron_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Matrix.kronecker_smul]
  rw [← core]
  unfold compressFamily
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul, h, Matrix.mul_smul]

/-- **A vector passing unchanged goes over to the compression.** -/
theorem compress_passesVector {ι : Matrix S Xo ℂ} (hι : ιᴴ * ι = 1) {B : S → S → Matrix T T ℂ} {u : T → ℂ}
    (h : ∀ a b, B a b *ᵥ u = if a = b then u else 0) (y x : Xo) :
    compressFamily ι B y x *ᵥ u = if y = x then u else 0 := by
  have e : ∑ a, star (ι a y) * ι a x = if y = x then 1 else 0 := by
    have := congrFun (congrFun hι y) x
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [conjTranspose_apply] using this
  unfold compressFamily
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, h]
  have e' : ∑ a, ∑ b, (star (ι a y) * ι b x) • (if a = b then u else 0) =
      (∑ a, star (ι a y) * ι a x) • u := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg (Ne.symm hb), smul_zero]) (by simp), if_pos rfl]
  rw [e', e]
  split_ifs <;> simp

end Families

section FamiliesUnitary

variable {Xo S T : Type} [Fintype Xo] [DecidableEq Xo] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

theorem compressFamily_eq_left (ι : Matrix S Xo ℂ) (B : S → S → Matrix T T ℂ) (y x : Xo) :
    compressFamily ι B y x = ∑ a, star (ι a y) • ∑ b, ι b x • B a b := by
  unfold compressFamily
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul]

theorem compressFamily_eq_right (ι : Matrix S Xo ℂ) (B : S → S → Matrix T T ℂ) (y x : Xo) :
    compressFamily ι B y x = ∑ b, ι b x • ∑ a, star (ι a y) • B a b := by
  unfold compressFamily
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, mul_comm]

theorem family_absorb {ι : Matrix S Xo ℂ} (hι : ιᴴ * ι = 1) {B : S → S → Matrix T T ℂ}
    (hk : FamilyKeeps ι B) (z : S) (x : Xo) :
    ∑ b, (ι * ιᴴ) z b • ∑ d, ι d x • B b d = ∑ d, ι d x • B z d := by
  have hπι : ∀ b, ∑ d, (ι * ιᴴ) b d * ι d x = ι b x := by
    intro b
    have e : (ι * ιᴴ * ι) b x = ι b x := by rw [Matrix.mul_assoc, hι, Matrix.mul_one]
    rw [Matrix.mul_apply] at e
    exact e
  calc ∑ b, (ι * ιᴴ) z b • ∑ d, ι d x • B b d
      = ∑ d, ι d x • ∑ b, (ι * ιᴴ) z b • B b d := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
        rw [mul_comm]
    _ = ∑ d, ι d x • ∑ b, (ι * ιᴴ) b d • B z b := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hk z d]
    _ = ∑ b, (∑ d, (ι * ιᴴ) b d * ι d x) • B z b := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
        rw [mul_comm]
    _ = _ := by simp only [hπι]

theorem family_absorb' {ι : Matrix S Xo ℂ} (hι : ιᴴ * ι = 1) {B : S → S → Matrix T T ℂ}
    (hk : FamilyKeeps ι B) (z : S) (y : Xo) :
    ∑ d, (ι * ιᴴ) d z • ∑ a, star (ι a y) • B a d = ∑ a, star (ι a y) • B a z := by
  have hιπ : ∀ d, ∑ a, star (ι a y) * (ι * ιᴴ) a d = star (ι d y) := by
    intro d
    have e : (ιᴴ * (ι * ιᴴ)) y d = ιᴴ y d := by rw [← Matrix.mul_assoc, hι, Matrix.one_mul]
    rw [Matrix.mul_apply] at e
    simpa [conjTranspose_apply] using e
  calc ∑ d, (ι * ιᴴ) d z • ∑ a, star (ι a y) • B a d
      = ∑ a, star (ι a y) • ∑ d, (ι * ιᴴ) d z • B a d := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
        rw [mul_comm]
    _ = ∑ a, star (ι a y) • ∑ d, (ι * ιᴴ) a d • B d z := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hk a z]
    _ = ∑ d, (∑ a, star (ι a y) * (ι * ιᴴ) a d) • B d z := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
    _ = _ := by simp only [hιπ]

theorem iota_cross (ι : Matrix S Xo ℂ) (a c : S) : ∑ y, ι a y * star (ι c y) = (ι * ιᴴ) a c := by
  rw [Matrix.mul_apply]
  simp [conjTranspose_apply]

theorem iota_gram {ι : Matrix S Xo ℂ} (hι : ιᴴ * ι = 1) (x x' : Xo) :
    ∑ b, star (ι b x) * ι b x' = if x = x' then 1 else 0 := by
  have := congrFun (congrFun hι x) x'
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa [conjTranspose_apply] using this

/-- **`Bᴴ B = 1 ⊗ E` on the entries goes over to the compression.** -/
theorem compress_adj_blocks {ι : Matrix S Xo ℂ} (hι : ιᴴ * ι = 1) {B : S → S → Matrix T T ℂ} {E : Matrix T T ℂ}
    (hk : FamilyKeeps ι B) (h : ∀ a b, ∑ d, (B d a)ᴴ * B d b = if a = b then E else 0) (x x' : Xo) :
    ∑ y, (compressFamily ι B y x)ᴴ * compressFamily ι B y x' = if x = x' then E else 0 := by
  set V : Xo → S → Matrix T T ℂ := fun x a => ∑ b, ι b x • B a b with hV
  have hK : ∀ y x, compressFamily ι B y x = ∑ a, star (ι a y) • V x a := fun y x => compressFamily_eq_left ι B y x
  calc ∑ y, (compressFamily ι B y x)ᴴ * compressFamily ι B y x'
      = ∑ a, (V x a)ᴴ * ∑ c, (∑ y, ι a y * star (ι c y)) • V x' c := by
        simp only [hK, conjTranspose_sum, conjTranspose_smul, star_star, Matrix.sum_mul, Matrix.mul_sum,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_smul, Finset.smul_sum]
        refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => ?_
        rw [mul_comm]
    _ = ∑ a, (V x a)ᴴ * V x' a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [iota_cross]
        rw [hV]
        exact congrArg _ (family_absorb hι hk a x')
    _ = ∑ b, ∑ d, (star (ι b x) * ι d x') • ∑ a, (B a b)ᴴ * B a d := by
        simp only [hV, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.smul_sum]
        refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => ?_
        rw [mul_comm]
    _ = (∑ b, star (ι b x) * ι b x') • E := by
        simp only [h, smul_ite, smul_zero]
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_ite_eq]
        simp
    _ = _ := by
        rw [iota_gram hι]
        split_ifs <;> simp

/-- **`B Bᴴ = E ⊗ 1` on the entries goes over to the compression.** -/
theorem compress_mul_adj_blocks {ι : Matrix S Xo ℂ} (hι : ιᴴ * ι = 1) {B : S → S → Matrix T T ℂ} {E : Matrix T T ℂ}
    (hk : FamilyKeeps ι B) (h : ∀ a b, ∑ d, B a d * (B b d)ᴴ = if a = b then E else 0) (y y' : Xo) :
    ∑ x, compressFamily ι B y x * (compressFamily ι B y' x)ᴴ = if y = y' then E else 0 := by
  set W : Xo → S → Matrix T T ℂ := fun y b => ∑ a, star (ι a y) • B a b with hW
  have hK : ∀ y x, compressFamily ι B y x = ∑ b, ι b x • W y b := fun y x => compressFamily_eq_right ι B y x
  calc ∑ x, compressFamily ι B y x * (compressFamily ι B y' x)ᴴ
      = ∑ b, W y b * (∑ d, (∑ x, ι d x * star (ι b x)) • W y' d)ᴴ := by
        simp only [hK, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_smul, star_sum, star_mul', star_star,
          Finset.smul_sum]
        refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => ?_
        rfl
    _ = ∑ b, W y b * (W y' b)ᴴ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [iota_cross]
        rw [hW]
        exact congrArg _ (congrArg _ (family_absorb' hι hk b y'))
    _ = ∑ a, ∑ c, (star (ι a y) * ι c y') • ∑ d, B a d * (B c d)ᴴ := by
        simp only [hW, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.smul_sum, star_star]
        refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => ?_
        rw [mul_comm]
    _ = (∑ a, star (ι a y) * ι a y') • E := by
        simp only [h, smul_ite, smul_zero]
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_ite_eq]
        simp
    _ = _ := by
        rw [iota_gram hι]
        split_ifs <;> simp

end FamiliesUnitary

end SymPlGH.Paper.Section15Steps
