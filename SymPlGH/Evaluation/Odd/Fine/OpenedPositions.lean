module

public import SymPlGH.Evaluation.Odd.Fine.CopiesLetter
public import SymPlGH.Evaluation.Odd.Fine.LetterSeed
public import SymPlGH.Evaluation.Odd.Chains.BimSeed
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit

/-!
# The opened positions of the code at a component (Section 15)

Lemma 15.16 (the merges `γ_(i,k)` into the `k`-th factors give
`K`-bimodule isomorphisms from `F_R(K_i)` to the sum of `s_i` copies of `R`) and Lemma 13.19 (opened
points: the merges `β_i = m(I ⊗ γ_i)` together identify `F(D_s)` unitarily with `n_s` copies of `K`).

On an opened letter, the opened seeds `x ↦ x ((Vᴴ η) ⊗ w)` of vectors `w` passed literally by the
reference are orthogonal when the vectors are (`OpenedLetterData.seed_orth`). On the copies of the
reference every vector is passed literally (`copies_passesLiterally`), so the copies carry the
positions `δ_a`, the seeds of the coordinate vectors: isometries with orthogonal ranges
(`position_iso`, `position_orth`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory Matrix MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **Seeds of orthogonal vectors are orthogonal**: if `ε'ᴴ x ε = 0` for every `x` of the reference,
the seed of `ε` followed by the adjoint of the seed of `ε'` vanishes. -/
theorem seedHom_orth (M : BimCat F) (ε ε' : Matrix M.bim.ι Unit ℂ) (central central')
    (orth : ∀ x : K, (ε'ᴴ * M.bim.left x * ε) () () = 0) :
    seedHom M ε central ≫ bimMonoidalDagger.adjoint (seedHom M ε' central') = 0 := by
  apply mat_injective
  change (mat (seedHom M ε' central'))ᴴ * mat (seedHom M ε central) = 0
  rw [mat_seedHom, mat_seedHom]
  ext i j
  have e0 : ((Fine.unitColumns F M.bim ε')ᴴ * Fine.unitColumns F M.bim ε) i j =
      ((M.bim.left (F.b i) * ε')ᴴ * (M.bim.left (F.b j) * ε)) () () := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fine.unitColumns, Matrix.of_apply]
  have e : ((Fine.unitColumns F M.bim ε')ᴴ * Fine.unitColumns F M.bim ε) i j =
      (ε'ᴴ * M.bim.left (F.b i * F.b j) * ε) () () := by
    rw [e0, conjTranspose_mul, ← M.bim.left_star, F.sa i, map_mul]
    simp only [Matrix.mul_assoc]
  rw [e, orth]
  rfl

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedLetterData

variable (D : OpenedLetterData laws std hV hp)

/-- The inner product of a seed column with a re-indexed Kronecker column factors into the pairing
    of `a` with `Vᴴ η` times the inner product `w'ᴴ w`. -/
theorem seedCol_cross (w w' : Matrix D.Y Unit ℂ) (a : Matrix (Fin r) Unit ℂ) :
    ((D.seedCol w')ᴴ * (a ⊗ₖ w).submatrix id (fun _ : Unit => ((), ()))) () () =
      ((Vᴴ * η)ᴴ * a) () () * (w'ᴴ * w) () () := by
  have e : (D.seedCol w')ᴴ * (a ⊗ₖ w).submatrix id (fun _ : Unit => ((), ())) =
      (((Vᴴ * η)ᴴ * a) ⊗ₖ (w'ᴴ * w)).submatrix (fun _ : Unit => ((), ()))
        (fun _ : Unit => ((), ())) := by
    rw [seedCol, conjTranspose_submatrix]
    erw [← Matrix.submatrix_mul _ _ _ (Equiv.refl _)]
    · rw [conjTranspose_kronecker, mul_kronecker_mul]
    · exact (Equiv.refl _).bijective
  rw [e]
  rfl

variable {D}

/-- **Seeds of orthogonal vectors are orthogonal.** -/
theorem seed_orth {w w' : Matrix D.Y Unit ℂ} (hw : D.PassesLiterally w) (hw' : D.PassesLiterally w')
    (orth : (w'ᴴ * w) () () = 0) :
    D.seed hw ≫ BimCat.bimMonoidalDagger.adjoint (D.seed hw') = 0 := by
  refine BimCat.seedHom_orth D.letter _ _ _ _ fun x => ?_
  rw [letter_left]
  change ((D.seedCol w')ᴴ * ((Vᴴ * (Supported.pre x : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
    D.seedCol w) () () = 0
  rw [Matrix.mul_assoc, mul_seedCol, leftW_seed w (Supported.pre x).2, seedCol_cross, orth, mul_zero]

end OpenedLetterData

section Copies

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (Y : Type) [Fintype Y] [DecidableEq Y]

/-- **Every vector of the copies is passed literally by the reference.** -/
theorem copies_passesLiterally (w : Matrix Y Unit ℂ) :
    (copiesLetterData R hV hp Y).PassesLiterally w := by
  intro kv
  have e : coordinateCodeExchange (D := Fin k) (X := Y) * (kv ⊗ₖ w) = w ⊗ₖ kv := by
    ext ⟨y, v⟩ ⟨⟨⟩, ⟨⟩⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [coordinateCodeExchange, Matrix.one_apply, Matrix.submatrix_apply, kroneckerMap_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, id, Prod.mk.injEq, ite_mul, one_mul, zero_mul, ite_and]
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [mul_comm]
  have hc := copiesLetterData_c R hV hp Y
  rw [hc]
  exact e

/-- The coordinate vector of a position. -/
def posVec (a : Y) : Matrix Y Unit ℂ := Matrix.of fun y _ => if y = a then 1 else 0

/-- The position vectors form an orthonormal family. -/
theorem posVec_inner (a b : Y) : ((posVec Y b)ᴴ * posVec Y a) () () = if a = b then 1 else 0 := by
  simp only [posVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h, eq_comm]

/-- **The position `δ_a`** of the opened code: the seed of the `a`-th copy. -/
def position (a : Y) : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (copiesLetterData R hV hp Y).letter :=
  (copiesLetterData R hV hp Y).seed (copies_passesLiterally R hV hp Y (posVec Y a))

/-- **The positions are orthonormal**: `δ_b δ_aᴴ = [a = b]`. -/
theorem position_orth (a b : Y) :
    position R hV hp Y b ≫ BimCat.bimMonoidalDagger.adjoint (position R hV hp Y a) =
      if a = b then 𝟙 _ else 0 := by
  split_ifs with h
  · subst h
    exact (copiesLetterData R hV hp Y).seed_iso _ (by have := posVec_inner Y a a; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at this; exact this)
  · exact OpenedLetterData.seed_orth _ _ (by have := posVec_inner Y b a; simp only [Ne.symm h, ↓reduceIte] at this; exact this)

/-- The matrix of a finite sum of bimodule maps is the sum. -/
theorem mat_sum {M N : BimCat (cornerRefFrobenius hV)} {κ : Type} (s : Finset κ) (f : κ → (M ⟶ N)) :
    BimCat.mat (∑ k ∈ s, f k) = ∑ k ∈ s, BimCat.mat (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
    rfl

/-- A self-adjoint idempotent matrix of full trace is the identity. -/
theorem eq_one_of_proj_trace {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (idem : P * P = P)
    (sa : Pᴴ = P) (tr : P.trace = Fintype.card ι) : P = 1 := by
  set Q := 1 - P
  have hQ : Qᴴ * Q = Q := by
    simp only [Q, conjTranspose_sub, conjTranspose_one, sa, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, idem]
    abel
  have t0 : (Qᴴ * Q).trace = 0 := by
    rw [hQ]
    simp only [Q, trace_sub, trace_one, tr, sub_self]
  have := (trace_conjTranspose_mul_self_eq_zero_iff).mp t0
  exact (sub_eq_zero.mp this).symm

/-- **The positions resolve the copies**: `∑_a δ_aᴴ δ_a = 1`. -/
theorem position_complete :
    ∑ a, BimCat.bimMonoidalDagger.adjoint (position R hV hp Y a) ≫ position R hV hp Y a = 𝟙 _ := by
  apply BimCat.mat_injective
  rw [mat_sum]
  simp only [BimCat.mat_comp]
  change ∑ a, BimCat.mat (position R hV hp Y a) * (BimCat.mat (position R hV hp Y a))ᴴ = 1
  have orth : ∀ a b, (BimCat.mat (position R hV hp Y a))ᴴ * BimCat.mat (position R hV hp Y b) =
      if a = b then 1 else 0 := fun a b => by
    have e := congrArg BimCat.mat (position_orth R hV hp Y a b)
    simp only [BimCat.mat_comp] at e
    rw [show (BimCat.mat (position R hV hp Y a))ᴴ = BimCat.mat
      (BimCat.bimMonoidalDagger.adjoint (position R hV hp Y a)) from rfl, e]
    split_ifs <;> rfl
  apply eq_one_of_proj_trace
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single a (fun b _ hb => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (BimCat.mat (position R hV hp Y b)), orth]
      simp [Ne.symm hb]) (by simp)]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (BimCat.mat (position R hV hp Y a)), orth]
    simp
  · rw [conjTranspose_sum]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [trace_sum]
    have hk' : (cornerRefFrobenius hV).k = r := cornerRefFrobenius_k (laws := R.specialDaggerFrobenius) (hp := hp)
    have e : ∀ a, (BimCat.mat (position R hV hp Y a) * (BimCat.mat (position R hV hp Y a))ᴴ).trace =
        (r : ℂ) := fun a => by
      rw [trace_mul_comm, orth]
      simp only [↓reduceIte, trace_one]
      change ((Fintype.card (Fin (cornerRefFrobenius hV).k) : ℕ) : ℂ) = r
      rw [Fintype.card_fin, hk']
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ = ((Fintype.card (Fin r × Y) : ℕ) : ℂ)
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring

end Copies

end SymPlGH.Evaluation.Odd.Fine
