module

public import SymPlGH.Evaluation.Odd.Record.Expression

/-!
# The record term with lifts

Sections 13 and 12, read in the
labelled frame of Section 14, in global coordinates; Lemmas 13.19, 13.25 and 13.27.

The letters act on a group `H` of lifts by `σ : Fin n → H`: a letter `a` takes the lift `l` on its left to
`σ a * l` on its right, and a word `w` takes it to `wordPerm σ w * l` (`wordPerm`, the product in traversal
order). Read with a prescribed right lift `ρ`, a word starts at `leftLift σ w ρ = (wordPerm σ w)⁻¹ * ρ`
(Lemma 13.25: `b = σ_Y⁻¹ ρ`). In global coordinates the passage of a letter depends on its left lift
(`P l a`), and the passage of a word passes every letter at its own lift (`wordPassageAt`).

The reference tree of an expression is built with the right lift prescribed at its root and the rules of
Lemma 13.25: a composite keeps the common right lift; in a tensor product `f ⊗ g : u u' → v v'` the right
arm `g` keeps the right lift `ρ` and the left arm `f` takes the right lift `leftLift σ v' ρ`, the left lift of
the output of `g`. The left word `u` therefore sits at two lifts: in the input of the tensor it starts at
`leftLift σ (u ++ u') ρ`, in the completion of `f` at `leftLift σ u (leftLift σ v' ρ)`. The second branch is
carried past `F(u)` by the passage at the first lift and brought back by the passage at the second
(`tensorConjAt`; with one passage both ways it is the tensor rule `tensorConj` of Lemma 13.25). The two lifts
differ exactly when `g` changes the type, `wordPerm σ v' ≠ wordPerm σ u'`.

* `Expr.liftTerm`: the term at fixed labels, with the resolution `Pi t g` of the reference edge of every node
  depending on the twist `t = nodeTwist σ u v ρ` of the node (Section 14: `a⁻¹ b` for the left lifts
  `a`, `b` of its output and input), and the readers at their lifts.
* `Expr.sum_liftTerm`: the terms sum to the completion of the value between the input and the output at
  their left lifts, for any complete resolutions and readers, with no relation between the passages at
  different lifts.
* `Expr.liftRecord_sum`: the record of a closed expression sums to its value.
* `Expr.liftTerm_const`: with passages, resolutions and readers that do not depend on the lift, the term is
  `Expr.term`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped BigOperators Kronecker

/-! ## Lifts of words -/

section Lifts

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H)

/-- **The permutation of a word** in traversal order (Section 14, `s(UV) = s(V) s(U)`). -/
def wordPerm : List (Fin n) → H
  | [] => 1
  | a :: w => wordPerm w * σ a

/-- The permutation of the empty word is the identity. -/
@[simp] theorem wordPerm_nil : wordPerm σ [] = 1 := rfl

/-- The permutation of `a :: w` is that of `w` followed by `σ a`. -/
@[simp] theorem wordPerm_cons (a : Fin n) (w : List (Fin n)) :
    wordPerm σ (a :: w) = wordPerm σ w * σ a := rfl

/-- The permutation of `u ++ v` is that of `v` times that of `u`. -/
theorem wordPerm_append (u v : List (Fin n)) : wordPerm σ (u ++ v) = wordPerm σ v * wordPerm σ u := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, mul_assoc]

/-- **The left lift of a word ending at the right lift `ρ`** (Lemma 13.25: `b = σ_Y⁻¹ ρ`). -/
def leftLift (w : List (Fin n)) (ρ : H) : H := (wordPerm σ w)⁻¹ * ρ

/-- The left lift past the empty word is the lift itself. -/
@[simp] theorem leftLift_nil (ρ : H) : leftLift σ [] ρ = ρ := by simp [leftLift]

/-- The left lift past `u ++ v` is the left lift past `u` of the left lift past `v`. -/
theorem leftLift_append (u v : List (Fin n)) (ρ : H) :
    leftLift σ (u ++ v) ρ = leftLift σ u (leftLift σ v ρ) := by
  simp [leftLift, wordPerm_append, mul_assoc]

/-- The permutation of `w` times the left lift past `w` gives back the lift. -/
theorem wordPerm_mul_leftLift (w : List (Fin n)) (ρ : H) : wordPerm σ w * leftLift σ w ρ = ρ := by
  simp [leftLift]

/-- The permutation of `u` times the left lift past `u ++ u'` is the left lift past `u'`. -/
theorem wordPerm_mul_leftLift_append (u u' : List (Fin n)) (ρ : H) :
    wordPerm σ u * leftLift σ (u ++ u') ρ = leftLift σ u' ρ := by
  rw [leftLift_append, wordPerm_mul_leftLift]

/-- **The twist of a node** `u → v` at the right lift `ρ` (Section 14, `t_f(ρ) = a⁻¹ b` for the left lifts
`a` of the output and `b` of the input). -/
def nodeTwist (u v : List (Fin n)) (ρ : H) : H := (leftLift σ v ρ)⁻¹ * leftLift σ u ρ

/-- The twist of a node with equal input and output words is the identity. -/
@[simp] theorem nodeTwist_self (w : List (Fin n)) (ρ : H) : nodeTwist σ w w ρ = 1 := by
  simp [nodeTwist]

/-- **The twist is the conjugate of the difference** (Section 14, `t_f(ρ) = ρ⁻¹ d_f ρ` with
`d_f = s(V) s(Y)⁻¹`). -/
theorem nodeTwist_eq (u v : List (Fin n)) (ρ : H) :
    nodeTwist σ u v ρ = ρ⁻¹ * (wordPerm σ v * (wordPerm σ u)⁻¹) * ρ := by
  simp [nodeTwist, leftLift, mul_assoc]

end Lifts

/-! ## Passages through words at lifts -/

section Passages

variable {n : ℕ} {dim : Fin n → ℕ} {H : Type} [Group H] (σ : Fin n → H)
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {𝕜 : Type} [CommRing 𝕜]

/-- The passage `R ⊗ Y_w → Y_w ⊗ R` through a word starting at the lift `l`: every letter passes at its own
lift, at `((y', v), (u, y))`. -/
def wordCAt (c : H → ∀ a, Matrix (Fin (dim a) × Λ) (Λ × Fin (dim a)) 𝕜) :
    ∀ w, H → Matrix (WordIdx dim w × Λ) (Λ × WordIdx dim w) 𝕜
  | [], _ => Matrix.of fun p q => if p.2 = q.1 then 1 else 0
  | a :: w, l => Matrix.of fun p q =>
      ∑ t, c l a (p.1.1, t) (q.1, q.2.1) * wordCAt c w (σ a * l) (p.1.2, p.2) (t, q.2.2)

/-- The inverse passage through a word starting at the lift `l`, at `((u, y), (y', v))`. -/
def wordCinvAt (c : H → ∀ a, Matrix (Λ × Fin (dim a)) (Fin (dim a) × Λ) 𝕜) :
    ∀ w, H → Matrix (Λ × WordIdx dim w) (WordIdx dim w × Λ) 𝕜
  | [], _ => Matrix.of fun p q => if p.1 = q.2 then 1 else 0
  | a :: w, l => Matrix.of fun p q =>
      ∑ t, c l a (p.1, p.2.1) (q.1.1, t) * wordCinvAt c w (σ a * l) (t, p.2.2) (q.1.2, q.2)

/-- **The passage through a word at a lift** (for Theorem 15.20): the first letter passes at `l`, the
rest of the word at the lift after it. -/
def wordPassageAt (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) : ∀ w, H → RefPassage Λ (WordIdx dim w) 𝕜
  | [], _ => RefPassage.trivial Λ 𝕜
  | a :: w, l => (P l a).cable (wordPassageAt P w (σ a * l))

/-- The passage of a word at a lift is the word of the letter passages at the successive lifts. -/
theorem wordPassageAt_c (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) :
    ∀ w l, (wordPassageAt σ P w l).c = wordCAt σ (fun l a => (P l a).c) w l
  | [], _ => rfl
  | a :: w, l => by
    ext ⟨⟨ya, yw⟩, v⟩ ⟨u, ⟨za, zw⟩⟩
    change ((P l a).cable (wordPassageAt σ P w (σ a * l))).c ((ya, yw), v) (u, (za, zw)) = _
    rw [RefPassage.cable_c_apply, wordPassageAt_c P w (σ a * l)]
    rfl

/-- The inverse passage of a word at a lift is the word of the inverse letter passages at the successive lifts. -/
theorem wordPassageAt_cinv (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) :
    ∀ w l, (wordPassageAt σ P w l).cinv = wordCinvAt σ (fun l a => (P l a).cinv) w l
  | [], _ => rfl
  | a :: w, l => by
    ext ⟨u, ⟨za, zw⟩⟩ ⟨⟨ya, yw⟩, v⟩
    change ((P l a).cable (wordPassageAt σ P w (σ a * l))).cinv (u, (za, zw)) ((ya, yw), v) = _
    rw [RefPassage.cable_cinv_apply, wordPassageAt_cinv P w (σ a * l)]
    rfl

/-- **The passage through a concatenation at a lift** is the passage through the first part at that lift
followed by the passage through the second part at the lift after the first part. -/
theorem wordCAt_append (c : H → ∀ a, Matrix (Fin (dim a) × Λ) (Λ × Fin (dim a)) 𝕜) :
    ∀ (u u' : List (Fin n)) (l : H) (y : WordIdx dim (u ++ u')) (v x : Λ) (z : WordIdx dim (u ++ u')),
      wordCAt σ c (u ++ u') l (y, v) (x, z) =
        ∑ t, wordCAt σ c u l ((appendEquiv dim u u' y).1, t) (x, (appendEquiv dim u u' z).1) *
          wordCAt σ c u' (wordPerm σ u * l) ((appendEquiv dim u u' y).2, v) (t, (appendEquiv dim u u' z).2)
  | [], u', l, y, v, x, z => by
    simp only [wordCAt, Matrix.of_apply, wordPerm_nil, one_mul]
    rw [Finset.sum_eq_single x]
    · simp only [ite_true, one_mul]
      rfl
    · intro b _ hb; simp [hb]
    · simp
  | a :: u, u', l, ⟨ya, y⟩, v, x, ⟨za, z⟩ => by
    change wordCAt σ c (a :: (u ++ u')) l ((ya, y), v) (x, (za, z)) = _
    simp only [wordCAt, Matrix.of_apply, wordCAt_append c u u' (σ a * l), Finset.mul_sum, Finset.sum_mul,
      wordPerm_cons, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    rfl

/-- **The inverse passage through a concatenation at a lift.** -/
theorem wordCinvAt_append (c : H → ∀ a, Matrix (Λ × Fin (dim a)) (Fin (dim a) × Λ) 𝕜) :
    ∀ (u u' : List (Fin n)) (l : H) (x : Λ) (z : WordIdx dim (u ++ u')) (y : WordIdx dim (u ++ u')) (v : Λ),
      wordCinvAt σ c (u ++ u') l (x, z) (y, v) =
        ∑ t, wordCinvAt σ c u l (x, (appendEquiv dim u u' z).1) ((appendEquiv dim u u' y).1, t) *
          wordCinvAt σ c u' (wordPerm σ u * l) (t, (appendEquiv dim u u' z).2) ((appendEquiv dim u u' y).2, v)
  | [], u', l, x, z, y, v => by
    simp only [wordCinvAt, Matrix.of_apply, wordPerm_nil, one_mul]
    rw [Finset.sum_eq_single x]
    · simp only [ite_true, one_mul]
      rfl
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  | a :: u, u', l, x, ⟨za, z⟩, ⟨ya, y⟩, v => by
    change wordCinvAt σ c (a :: (u ++ u')) l (x, (za, z)) ((ya, y), v) = _
    simp only [wordCinvAt, Matrix.of_apply, wordCinvAt_append c u u' (σ a * l), Finset.mul_sum,
      Finset.sum_mul, wordPerm_cons, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    rfl

/-- The passage through a concatenation at the lift `l`, as the cable of the two parts, the second at any lift
`l'` equal to the lift after the first part. -/
theorem wordPassageAt_append_c (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) (u u' : List (Fin n)) (l l' : H)
    (hl : l' = wordPerm σ u * l) :
    (wordPassageAt σ P (u ++ u') l).c = ((wordPassageAt σ P u l).cable (wordPassageAt σ P u' l')).c.submatrix
      (Equiv.prodCongr (appendEquiv dim u u') (Equiv.refl Λ))
      (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim u u')) := by
  subst hl
  ext ⟨y, v⟩ ⟨x, z⟩
  rw [wordPassageAt_c, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.prodCongr_apply]
  simp only [Equiv.coe_refl, Prod.map]
  rw [wordCAt_append, RefPassage.cable_c_apply, wordPassageAt_c, wordPassageAt_c]
  rfl

/-- The inverse passage of `u ++ u'` is the cabled inverse passage of `u` and of `u'` at the lift moved past `u`,
reindexed along the concatenation. -/
theorem wordPassageAt_append_cinv (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) (u u' : List (Fin n)) (l l' : H)
    (hl : l' = wordPerm σ u * l) :
    (wordPassageAt σ P (u ++ u') l).cinv = ((wordPassageAt σ P u l).cable (wordPassageAt σ P u' l')).cinv.submatrix
      (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim u u'))
      (Equiv.prodCongr (appendEquiv dim u u') (Equiv.refl Λ)) := by
  subst hl
  ext ⟨x, z⟩ ⟨y, v⟩
  rw [wordPassageAt_cinv, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.prodCongr_apply]
  simp only [Equiv.coe_refl, Prod.map]
  rw [wordCinvAt_append, RefPassage.cable_cinv_apply, wordPassageAt_cinv, wordPassageAt_cinv]
  rfl

/-- **Passages that do not depend on the lift** give the passage through the word (`wordPassage`). -/
theorem wordPassageAt_const (P₀ : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) :
    ∀ w l, wordPassageAt σ (fun _ => P₀) w l = wordPassage P₀ w
  | [], _ => rfl
  | a :: w, l => by
    change (P₀ a).cable (wordPassageAt σ (fun _ => P₀) w (σ a * l)) = (P₀ a).cable (wordPassage P₀ w)
    rw [wordPassageAt_const P₀ w (σ a * l)]

end Passages

/-! ## The tensor rule with the left word at two lifts -/

section TensorAt

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

/-- **The second branch carried past `F(Y)` at two lifts** (Lemma 13.25, the tensor rule in global
coordinates): forward by the passage `PF` of the left word at its lift in the input, back by the passage `PB`
of the left word at its lift in the completion of the left arm,
`Ψ = ((Z(1 ⊗ ·) PB⁻¹) ⊗ I)(I ⊗ X(1 ⊗ ·))(PF ⊗ I)`. -/
def tensorConjAt (A : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    Matrix (Λ × (V × V')) (Λ × (Y × Y')) 𝕜 :=
  Matrix.of fun p q => ∑ y₁, ∑ s, ∑ s₂, (atUnit A Z * PB.cinv) (p.1, p.2.1) (y₁, s₂) *
    atUnit A X (s₂, p.2.2) (s, q.2.2) * PF.c (y₁, s) (q.1, q.2.1)

omit [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] in
/-- With one passage both ways it is the tensor rule of Lemma 13.25. -/
theorem tensorConjAt_self (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorConjAt A P P Z X = tensorConj A P Z X := rfl

/-- **The tensor rule at two lifts**: the second branch carried past the left word, the two maps applied, the
left factor multiplied in. -/
def tensorNodeAt (A : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    Matrix (Λ × (V × V')) ((Λ × Λ) × (Y × Y')) 𝕜 :=
  leftExtend A (tensorConjAt A PF PB Z X)

omit [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] in
/-- The tensor node at two equal passages is the tensor node. -/
theorem tensorNodeAt_self (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorNodeAt A P P Z X = tensorNode A P Z X := rfl

/-- **The tensor rule of the reference tree at two lifts** (Lemma 13.25): the completion of `f ⊗ f'` between
the cables `PF PY'` and `PV PV'` is the tensor node whose left word passes forward by `PF` and back by `PB`, with
the left arm completed between `PB` and `PV`, for any passage `PB`. -/
theorem completion_tensorAt (A : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜)
    (PY' : RefPassage Λ Y' 𝕜) (PV' : RefPassage Λ V' 𝕜) (f : Matrix V Y 𝕜) (f' : Matrix V' Y' 𝕜) :
    completion A (PF.cable PY') (PV.cable PV') (f ⊗ₖ f') =
      tensorNodeAt A PF PB (completion A PB PV f) (completion A PY' PV' f') := by
  rw [completion_eq_leftExtend, tensorNodeAt]
  congr 1
  ext ⟨u, v, v'⟩ ⟨w, y, y'⟩
  simp only [tensorConjAt, completion_eq_leftExtend, atUnit_leftExtend, conjugate_mul_cinv]
  simp only [conjugate, Matrix.mul_apply, Matrix.of_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, RefPassage.cable_c_apply, RefPassage.cable_cinv_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  conv_lhs => enter [2, z', 2, t, 2, x, 2, x']; rw [Finset.sum_comm]
  conv_lhs => enter [2, z', 2, t, 2, x]; rw [Finset.sum_comm]
  conv_lhs => enter [2, z', 2, t]; rw [Finset.sum_comm]
  conv_lhs => enter [2, z']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => enter [2, z', 2, t, 2, x]; rw [Finset.sum_comm]
  conv_lhs => enter [2, z', 2, t]; rw [Finset.sum_comm]
  conv_lhs => enter [2, z']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z' _ =>
    Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => ?_
  ring

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The tensor rule at two lifts (before the left factor) as a bilinear map. -/
def tensorConjAtL (A : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜) :
    Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜 →ₗ[𝕜] Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜 →ₗ[𝕜]
      Matrix (Λ × (V × V')) (Λ × (Y × Y')) 𝕜 :=
  LinearMap.mk₂ 𝕜 (tensorConjAt A PF PB)
    (fun Z Z' X => by
      ext p q
      simp only [tensorConjAt, atUnit, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
        mul_add, add_mul, Finset.sum_add_distrib])
    (fun c Z X => by
      ext p q
      simp only [tensorConjAt, atUnit, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_left_comm c, mul_assoc])
    (fun Z X X' => by
      ext p q
      simp only [tensorConjAt, atUnit, Matrix.of_apply, Matrix.add_apply, mul_add, add_mul,
        Finset.sum_add_distrib])
    (fun c Z X => by
      ext p q
      simp only [tensorConjAt, atUnit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, mul_left_comm c, mul_assoc])

omit [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] in
/-- The tensor node at two passages is additive in both maps. -/
theorem tensorNodeAt_sum (A : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜)
    (Z : ι → Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : κ → Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorNodeAt A PF PB (∑ i, Z i) (∑ j, X j) = ∑ i, ∑ j, tensorNodeAt A PF PB (Z i) (X j) := by
  have h : ∀ Z X, tensorConjAt A PF PB Z X =
      tensorConjAtL (V := V) (V' := V') (Y' := Y') A PF PB Z X := fun _ _ => rfl
  simp only [tensorNodeAt, h, map_sum, LinearMap.sum_apply, Expr.leftExtend_sum]
  exact Finset.sum_comm

end TensorAt

/-! ## The lifted term -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G]

/-- **The term of the record with lifts** (Section 14, in global coordinates; Lemma 13.27): at the
right lift `ρ`, the reference tree with the resolution `Pi t g` on the reference edge of every node of twist
`t` and the reader `Θ l a i` at every reader of a letter at its lift `l`. A composite keeps the right lift; in
a tensor product the left arm takes the right lift `leftLift σ v' ρ` and the left word passes forward at its
lift in the input and back at its lift in the left arm (`tensorNodeAt`). -/
def liftTerm (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜) :
    H → ∀ {u v : List (Fin n)} (e : Expr S u v), Labels G readers e →
      Matrix (Λ × WordIdx dim v) ((Λ × Λ) × WordIdx dim u) 𝕜
  | ρ, _, _, coupon k, g => resolve (Pi (nodeTwist σ (S.input k) (S.output k) ρ) g)
      (completion A (wordPassageAt σ P (S.input k) (leftLift σ (S.input k) ρ))
        (wordPassageAt σ P (S.output k) (leftLift σ (S.output k) ρ)) (mat k))
  | ρ, _, _, id w, g => resolve (Pi (nodeTwist σ w w ρ) g)
      (completion A (wordPassageAt σ P w (leftLift σ w ρ)) (wordPassageAt σ P w (leftLift σ w ρ)) 1)
  | ρ, _, _, read a, ℓ => resolve (Pi (nodeTwist σ [a] [a] ρ) ℓ.1)
      (leftExtend A (Θ (leftLift σ [a] ρ) a ℓ.2))
  | ρ, _, _, comp (u := u) (w := w) f g, ℓ => resolve (Pi (nodeTwist σ u w ρ) ℓ.1)
      (compNode A (liftTerm A dim σ P mat Pi readers Θ ρ g ℓ.2.2)
        (liftTerm A dim σ P mat Pi readers Θ ρ f ℓ.2.1))
  | ρ, _, _, tensor (u := u) (v := v) (u' := u') (v' := v') f g, ℓ =>
      resolve (Pi (nodeTwist σ (u ++ u') (v ++ v') ρ) ℓ.1)
        ((tensorNodeAt A (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
            (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
            (liftTerm A dim σ P mat Pi readers Θ (leftLift σ v' ρ) f ℓ.2.1)
            (liftTerm A dim σ P mat Pi readers Θ ρ g ℓ.2.2)).submatrix
          (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
          (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u')))

/-- **The lifted record sums to the completion of the value** (Section 14 and Lemma 15.18): with complete
resolutions at every twist and complete readers at every lift, the terms at the right lift `ρ` sum to the
completion of the value between the input and the output at their left lifts. -/
theorem sum_liftTerm (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (complete : ∀ t, ∑ g, Pi t g = 1) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
      ∑ ℓ : Labels G readers e, liftTerm A dim σ P mat Pi readers Θ ρ e ℓ =
        completion A (wordPassageAt σ P u (leftLift σ u ρ)) (wordPassageAt σ P v (leftLift σ v ρ))
          (value dim mat e)
  | ρ, _, _, coupon k => by
    change ∑ g : G, _ = _
    exact sum_resolve _ (complete _) _
  | ρ, _, _, id w => by
    change ∑ g : G, _ = _
    exact sum_resolve _ (complete _) _
  | ρ, _, _, read a => by
    change ∑ ℓ : G × Fin (readers a), _ = _
    simp only [liftTerm, Fintype.sum_prod_type]
    simp only [← resolve_sum, ← leftExtend_sum, readers_complete, sum_resolve _ (complete _)]
    simp only [value, completion_eq_leftExtend, conjugate_one]
  | ρ, _, _, comp (u := u) (v := v) (w := w) f g => by
    change ∑ ℓ : G × Labels G readers f × Labels G readers g, _ = _
    simp only [liftTerm, Fintype.sum_prod_type]
    have hc : ∀ g0, ∑ ℓf : Labels G readers f, ∑ ℓg : Labels G readers g,
        resolve (Pi (nodeTwist σ u w ρ) g0) (compNode A (liftTerm A dim σ P mat Pi readers Θ ρ g ℓg)
          (liftTerm A dim σ P mat Pi readers Θ ρ f ℓf)) =
        resolve (Pi (nodeTwist σ u w ρ) g0)
          (compNode A (completion A (wordPassageAt σ P v (leftLift σ v ρ)) (wordPassageAt σ P w (leftLift σ w ρ))
            (value dim mat g))
          (completion A (wordPassageAt σ P u (leftLift σ u ρ)) (wordPassageAt σ P v (leftLift σ v ρ))
            (value dim mat f))) := by
      intro g0
      rw [← sum_liftTerm A dim σ P mat Pi complete readers Θ readers_complete ρ f,
        ← sum_liftTerm A dim σ P mat Pi complete readers Θ readers_complete ρ g, compNode_sum, resolve_sum]
      rw [Finset.sum_comm]
      simp only [resolve_sum]
    simp only [hc, sum_resolve _ (complete _)]
    rw [← completion_mul]
    rfl
  | ρ, _, _, tensor (u := u) (v := v) (u' := u') (v' := v') f g => by
    change ∑ ℓ : G × Labels G readers f × Labels G readers g, _ = _
    simp only [liftTerm, Fintype.sum_prod_type]
    have hc : ∀ g0, ∑ ℓf : Labels G readers f, ∑ ℓg : Labels G readers g,
        resolve (Pi (nodeTwist σ (u ++ u') (v ++ v') ρ) g0)
          ((tensorNodeAt A (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
            (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
            (liftTerm A dim σ P mat Pi readers Θ (leftLift σ v' ρ) f ℓf)
            (liftTerm A dim σ P mat Pi readers Θ ρ g ℓg)).submatrix
          (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
          (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u'))) =
        resolve (Pi (nodeTwist σ (u ++ u') (v ++ v') ρ) g0)
          ((tensorNodeAt A (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
            (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
            (completion A (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
              (wordPassageAt σ P v (leftLift σ v (leftLift σ v' ρ))) (value dim mat f))
            (completion A (wordPassageAt σ P u' (leftLift σ u' ρ)) (wordPassageAt σ P v' (leftLift σ v' ρ))
              (value dim mat g))).submatrix
          (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
          (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u'))) := by
      intro g0
      rw [← sum_liftTerm A dim σ P mat Pi complete readers Θ readers_complete (leftLift σ v' ρ) f,
        ← sum_liftTerm A dim σ P mat Pi complete readers Θ readers_complete ρ g, tensorNodeAt_sum,
        submatrix_finset_sum, resolve_sum]
      simp only [submatrix_finset_sum, resolve_sum]
    simp only [hc, sum_resolve _ (complete _)]
    rw [← completion_tensorAt]
    have hin := wordPassageAt_append_c σ P u u' (leftLift σ (u ++ u') ρ) (leftLift σ u' ρ)
      (wordPerm_mul_leftLift_append σ u u' ρ).symm
    have hout := wordPassageAt_append_cinv σ P v v' (leftLift σ (v ++ v') ρ) (leftLift σ v' ρ)
      (wordPerm_mul_leftLift_append σ v v' ρ).symm
    rw [leftLift_append σ v v' ρ] at hout
    rw [← completion_submatrix A _ _ (wordPassageAt σ P (u ++ u') (leftLift σ (u ++ u') ρ))
      (wordPassageAt σ P (v ++ v') (leftLift σ v (leftLift σ v' ρ))) (appendEquiv dim u u')
      (appendEquiv dim v v') hin hout]
    rw [← leftLift_append σ v v' ρ]
    rfl

/-- The reading of the completion of a closed value at the root `σ(h) = m^*(h)` and the character `ζ`
(Section 15): with `m m^* = I` and `ζ(h) = 1` it is the value. -/
theorem readRoot_completion_trivial {dim : Fin n → ℕ} (A : RegAlgebra Λ 𝕜) (comul : Matrix (Λ × Λ) Λ 𝕜)
    (special : A.mul * comul = 1) (h ζ : Λ → 𝕜) (hζ : ∑ i, ζ i * h i = 1)
    (z : Matrix (WordIdx dim []) (WordIdx dim []) 𝕜) :
    readRoot (dim := dim) comul h ζ (completion A (RefPassage.trivial Λ 𝕜) (RefPassage.trivial Λ 𝕜) z) =
      z () () := by
  simp only [readRoot, LinearMap.coe_mk, AddHom.coe_mk, completion_trivial]
  have inner : ∀ i, ∑ a, ∑ b, z () () * A.mul i (a, b) * ∑ j, comul (a, b) j * h j = z () () * h i := by
    intro i
    have hs : ∀ j, ∑ a, ∑ b, A.mul i (a, b) * comul (a, b) j = if i = j then 1 else 0 := by
      intro j
      have := congrFun (congrFun special i) j
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
    calc ∑ a, ∑ b, z () () * A.mul i (a, b) * ∑ j, comul (a, b) j * h j
        = z () () * ∑ j, (∑ a, ∑ b, A.mul i (a, b) * comul (a, b) j) * h j := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          conv_rhs => enter [2, a]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = z () () * h i := by
          simp only [hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [inner]
  calc ∑ i, ζ i * (z () () * h i) = z () () * ∑ i, ζ i * h i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = z () () := by rw [hζ, mul_one]

/-- **The lifted record of a closed expression sums to its value** (Lemma 15.18, with the root at
any right lift, in particular at `1` as in Section 14). -/
theorem liftRecord_sum (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (complete : ∀ t, ∑ g, Pi t g = 1) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (comul : Matrix (Λ × Λ) Λ 𝕜)
    (special : A.mul * comul = 1) (h ζ : Λ → 𝕜) (hζ : ∑ i, ζ i * h i = 1) (ρ : H) (e : Expr S [] []) :
    ∑ ℓ, readRoot (dim := dim) comul h ζ (liftTerm A dim σ P mat Pi readers Θ ρ e ℓ) = value dim mat e () () := by
  rw [← map_sum, sum_liftTerm A dim σ P mat Pi complete readers Θ readers_complete ρ e]
  exact readRoot_completion_trivial A comul special h ζ hζ _

omit [Fintype G] in
/-- **Passages, resolutions and readers that do not depend on the lift give the record term**
(`Expr.term`): the terms of a datum without lifts are unchanged. -/
theorem liftTerm_const (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P₀ : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (Pi₀ : G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
    (Θ₀ : ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e),
      liftTerm A dim σ (fun _ => P₀) mat (fun _ => Pi₀) readers (fun _ => Θ₀) ρ e ℓ =
        term A dim P₀ mat Pi₀ readers Θ₀ e ℓ
  | ρ, _, _, coupon k, g => by
    simp only [liftTerm, term, refValue, wordPassageAt_const]
  | ρ, _, _, id w, g => by
    simp only [liftTerm, term, refValue, wordPassageAt_const]
  | ρ, _, _, read a, ℓ => rfl
  | ρ, _, _, comp f g, ℓ => by
    simp only [liftTerm, term, liftTerm_const A dim σ P₀ mat Pi₀ readers Θ₀ ρ f,
      liftTerm_const A dim σ P₀ mat Pi₀ readers Θ₀ ρ g]
  | ρ, _, _, tensor f g, ℓ => by
    simp only [liftTerm, term, wordPassageAt_const, tensorNodeAt_self,
      liftTerm_const A dim σ P₀ mat Pi₀ readers Θ₀ _ f, liftTerm_const A dim σ P₀ mat Pi₀ readers Θ₀ ρ g]

end Expr

end SymPlGH.Evaluation.Odd.Record
