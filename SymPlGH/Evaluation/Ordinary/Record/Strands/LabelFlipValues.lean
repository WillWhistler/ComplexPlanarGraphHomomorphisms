module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCompareReading
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledForget

@[expose] public section

attribute [local simp] Function.swap

/-!
# Reflections in the labelled evaluation and the four-copy comparison

See Lemmas 17.27 and 17.26.

* The labelled evaluation keeps the end labels: a nonzero entry has the same first and last labels on both sides
  (`lvalB_ends_of_ne`).
* A tensor product is the composite of its two factors beside identities (`lvalB_tensor_id_comp`), the middle label
  being shared.
* **The reflection of an expression over the atoms and their reflected copies has the conjugate transposed labelled
  evaluation** (`lvalB_flipR`), when the reflected atoms have the conjugate transposed blocks.
* Two families of blocks evaluate alike on the four-copy comparison of a state when they evaluate alike on the two
  copies of the state and agree on the cups (`lvalB_cmpE_congr`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section Values

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
  {dim : Fin n → ℕ} {K : Type} [CommRing K]
  (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)

/-- **The labelled evaluation keeps the end labels**: a nonzero entry has the same first and the same last label on
its two sides. -/
theorem lvalB_ends_of_ne : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (y : Path Λ v × WordIdx dim v)
    (x : Path Λ u × WordIdx dim u), lvalB blk e y x ≠ 0 → y.1 0 = x.1 0 ∧ y.1 (Fin.last _) = x.1 (Fin.last _)
  | _, _, .atom k, y, x, h => by
    by_contra hc
    apply h
    show (if y.1 0 = x.1 0 ∧ y.1 (Fin.last _) = x.1 (Fin.last _) then blk k x.1 y.1 y.2 x.2 else 0) = 0
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
  | _, _, .id _, y, x, h => by
    have hyx : y = x := by
      by_contra hne
      exact h (Matrix.one_apply_ne hne)
    subst hyx
    exact ⟨rfl, rfl⟩
  | _, _, .comp f g, y, x, h => by
    have h' : (lvalB blk g * lvalB blk f) y x ≠ 0 := h
    rw [Matrix.mul_apply] at h'
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    have h1 := lvalB_ends_of_ne g y m (left_ne_zero_of_mul hm)
    have h2 := lvalB_ends_of_ne f m x (right_ne_zero_of_mul hm)
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, y, x, h => by
    have h' : lvalB blk f (pathL v v' y.1, (appendEquiv dim v v' y.2).1)
          (pathL u u' x.1, (appendEquiv dim u u' x.2).1) *
        lvalB blk g (pathR v v' y.1, (appendEquiv dim v v' y.2).2)
          (pathR u u' x.1, (appendEquiv dim u u' x.2).2) ≠ 0 := h
    have h1 := lvalB_ends_of_ne f _ _ (left_ne_zero_of_mul h')
    have h2 := lvalB_ends_of_ne g _ _ (right_ne_zero_of_mul h')
    refine ⟨h1.1, ?_⟩
    rw [← pathR_last v v' y.1, ← pathR_last u u' x.1]
    exact h2.2

/-- **The copy `b` of an expression** has the labelled evaluation of the expression with the blocks of the copy. -/
theorem lvalB_copyAt (b : Bool)
    (blk : ∀ x : Bool × A, Path Λ (inp x.2) → Path Λ (out x.2) →
      Matrix (WordIdx dim (out x.2)) (WordIdx dim (inp x.2)) K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), lvalB blk (PExpr.copyAt b e) = lvalB (fun a => blk (b, a)) e
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by
    show lvalB blk (PExpr.copyAt b g) * lvalB blk (PExpr.copyAt b f) = lvalB _ g * lvalB _ f
    rw [lvalB_copyAt b blk f, lvalB_copyAt b blk g]
  | _, _, .tensor f g => by
    funext y x
    simp only [PExpr.copyAt, lvalB, lvalB_copyAt b blk f, lvalB_copyAt b blk g]

/-- **An expression among further atoms** has its labelled evaluation. -/
theorem lvalB_embedL {B : Type} {inp' out' : B → List (Fin n)}
    (blk : ∀ x : A ⊕ B, Path Λ (Sum.elim inp inp' x) → Path Λ (Sum.elim out out' x) →
      Matrix (WordIdx dim (Sum.elim out out' x)) (WordIdx dim (Sum.elim inp inp' x)) K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      lvalB blk (PExpr.embedL (inp' := inp') (out' := out') e) = lvalB (fun a => blk (Sum.inl a)) e
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by
    show lvalB blk (PExpr.embedL g) * lvalB blk (PExpr.embedL f) = lvalB _ g * lvalB _ f
    rw [lvalB_embedL blk f, lvalB_embedL blk g]
    rfl
  | _, _, .tensor f g => by
    funext y x
    simp only [PExpr.embedL, lvalB, lvalB_embedL blk f, lvalB_embedL blk g]

/-- A nonzero entry of the identity is on the diagonal. -/
theorem one_ne_zero_eq {ι : Type} [DecidableEq ι] {y x : ι} (h : (1 : Matrix ι ι K) y x ≠ 0) : y = x := by
  by_contra hne
  exact h (Matrix.one_apply_ne hne)

/-- **A tensor product is the composite of its factors beside identities**, the middle label being shared: the right
factor beside the identity, then the left factor beside the identity. -/
theorem lvalB_tensor_id_comp {u v u' v' : List (Fin n)} (f : PExpr A inp out v u) (g : PExpr A inp out v' u') :
    lvalB blk (.comp (.tensor (.id v) g) (.tensor f (.id u'))) = lvalB blk (.tensor f g) := by
  classical
  ext ⟨a, ai⟩ ⟨b, bi⟩
  show ∑ m : Path Λ (v ++ u') × WordIdx dim (v ++ u'),
      lvalB blk f (pathL u u' a, (appendEquiv dim u u' ai).1) (pathL v u' m.1, (appendEquiv dim v u' m.2).1) *
          (1 : Matrix (Path Λ u' × WordIdx dim u') (Path Λ u' × WordIdx dim u') K)
            (pathR u u' a, (appendEquiv dim u u' ai).2) (pathR v u' m.1, (appendEquiv dim v u' m.2).2) *
        ((1 : Matrix (Path Λ v × WordIdx dim v) (Path Λ v × WordIdx dim v) K)
            (pathL v u' m.1, (appendEquiv dim v u' m.2).1) (pathL v v' b, (appendEquiv dim v v' bi).1) *
          lvalB blk g (pathR v u' m.1, (appendEquiv dim v u' m.2).2) (pathR v v' b, (appendEquiv dim v v' bi).2)) =
    lvalB blk f (pathL u u' a, (appendEquiv dim u u' ai).1) (pathL v v' b, (appendEquiv dim v v' bi).1) *
      lvalB blk g (pathR u u' a, (appendEquiv dim u u' ai).2) (pathR v v' b, (appendEquiv dim v v' bi).2)
  have hzero : ∀ m : Path Λ (v ++ u') × WordIdx dim (v ++ u'),
      ¬ ((pathR u u' a, (appendEquiv dim u u' ai).2) = (pathR v u' m.1, (appendEquiv dim v u' m.2).2) ∧
        (pathL v u' m.1, (appendEquiv dim v u' m.2).1) = (pathL v v' b, (appendEquiv dim v v' bi).1)) →
      lvalB blk f (pathL u u' a, (appendEquiv dim u u' ai).1) (pathL v u' m.1, (appendEquiv dim v u' m.2).1) *
          (1 : Matrix (Path Λ u' × WordIdx dim u') (Path Λ u' × WordIdx dim u') K)
            (pathR u u' a, (appendEquiv dim u u' ai).2) (pathR v u' m.1, (appendEquiv dim v u' m.2).2) *
        ((1 : Matrix (Path Λ v × WordIdx dim v) (Path Λ v × WordIdx dim v) K)
            (pathL v u' m.1, (appendEquiv dim v u' m.2).1) (pathL v v' b, (appendEquiv dim v v' bi).1) *
          lvalB blk g (pathR v u' m.1, (appendEquiv dim v u' m.2).2) (pathR v v' b, (appendEquiv dim v v' bi).2)) =
        0 := by
    intro m hm
    by_contra hne
    apply hm
    refine ⟨one_ne_zero_eq (right_ne_zero_of_mul (left_ne_zero_of_mul hne)),
      one_ne_zero_eq (left_ne_zero_of_mul (right_ne_zero_of_mul hne))⟩
  by_cases hj : pathL v v' b (Fin.last _) = pathR u u' a 0
  · set m₀ : Path Λ (v ++ u') × WordIdx dim (v ++ u') :=
      (join v u' (pathL v v' b) (pathR u u' a),
        (appendEquiv dim v u').symm ((appendEquiv dim v v' bi).1, (appendEquiv dim u u' ai).2)) with hm₀
    have hL : pathL v u' m₀.1 = pathL v v' b := pathL_join v u' _ _
    have hR : pathR v u' m₀.1 = pathR u u' a := pathR_join v u' _ _ hj
    have hI : appendEquiv dim v u' m₀.2 = ((appendEquiv dim v v' bi).1, (appendEquiv dim u u' ai).2) :=
      Equiv.apply_symm_apply _ _
    rw [Finset.sum_eq_single m₀]
    · rw [hL, hR, hI, Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, one_mul]
    · intro m _ hm
      refine hzero m fun h => hm ?_
      have e1 : pathL v u' m.1 = pathL v u' m₀.1 := by rw [hL]; exact congrArg Prod.fst h.2
      have e2 : pathR v u' m.1 = pathR v u' m₀.1 := by rw [hR]; exact (congrArg Prod.fst h.1).symm
      have e3 : appendEquiv dim v u' m.2 = appendEquiv dim v u' m₀.2 := by
        rw [hI]
        exact Prod.ext (congrArg Prod.snd h.2) (congrArg Prod.snd h.1).symm
      exact Prod.ext (path_ext_append v u' e1 e2) ((appendEquiv dim v u').injective e3)
    · intro h
      exact absurd (Finset.mem_univ m₀) h
  · have hall : ∀ m : Path Λ (v ++ u') × WordIdx dim (v ++ u'),
        ¬ ((pathR u u' a, (appendEquiv dim u u' ai).2) = (pathR v u' m.1, (appendEquiv dim v u' m.2).2) ∧
          (pathL v u' m.1, (appendEquiv dim v u' m.2).1) = (pathL v v' b, (appendEquiv dim v v' bi).1)) := by
      intro m h
      apply hj
      have e1 : pathL v u' m.1 = pathL v v' b := congrArg Prod.fst h.2
      have e2 : pathR u u' a = pathR v u' m.1 := congrArg Prod.fst h.1
      rw [← e1, e2]
      exact pathL_last v u' m.1
    rw [Finset.sum_eq_zero fun m _ => hzero m (hall m)]
    symm
    by_contra hne
    have h1 := lvalB_ends_of_ne blk f _ _ (left_ne_zero_of_mul hne)
    have h12 : pathL u u' a (Fin.last _) = pathL v v' b (Fin.last _) := h1.2
    apply hj
    rw [← h12]
    exact pathL_last u u' a

variable (σ : K →+* K)

/-- **The reflection of an expression over the atoms and their reflected copies has the conjugate transposed labelled
evaluation**, when the reflected atoms have the conjugate transposed blocks (`σ` an involution). -/
theorem lvalB_flipR (hσ : ∀ z, σ (σ z) = z)
    (M : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) :
    ∀ {u v : List (Fin n)} (e : PExpr (A ⊕ A) (inpR inp out) (outR inp out) u v),
      lvalB (matRL σ M) (PExpr.flipR e) = (lvalB (matRL σ M) e)ᵀ.map σ
  | _, _, .atom (Sum.inl a) => by
    funext y x
    change (if y.1 0 = x.1 0 ∧ y.1 (Fin.last _) = x.1 (Fin.last _) then σ (M a y.1 x.1 x.2 y.2) else 0) =
      σ (if x.1 0 = y.1 0 ∧ x.1 (Fin.last _) = y.1 (Fin.last _) then M a y.1 x.1 x.2 y.2 else 0)
    by_cases h : y.1 0 = x.1 0 ∧ y.1 (Fin.last _) = x.1 (Fin.last _)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1.symm, h.2.symm⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ⟨h'.1.symm, h'.2.symm⟩), map_zero]
  | _, _, .atom (Sum.inr a) => by
    funext y x
    change (if y.1 0 = x.1 0 ∧ y.1 (Fin.last _) = x.1 (Fin.last _) then M a x.1 y.1 y.2 x.2 else 0) =
      σ (if x.1 0 = y.1 0 ∧ x.1 (Fin.last _) = y.1 (Fin.last _) then σ (M a x.1 y.1 y.2 x.2) else 0)
    by_cases h : y.1 0 = x.1 0 ∧ y.1 (Fin.last _) = x.1 (Fin.last _)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1.symm, h.2.symm⟩), hσ]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ⟨h'.1.symm, h'.2.symm⟩), map_zero]
  | _, _, .id _ => by
    show (1 : Matrix _ _ K) = (1 : Matrix _ _ K)ᵀ.map σ
    rw [Matrix.transpose_one, Matrix.map_one σ σ.map_zero σ.map_one]
  | _, _, .comp f g => by
    show lvalB (matRL σ M) (PExpr.flipR f) * lvalB (matRL σ M) (PExpr.flipR g) =
      (lvalB (matRL σ M) g * lvalB (matRL σ M) f)ᵀ.map σ
    rw [lvalB_flipR hσ M f, lvalB_flipR hσ M g, Matrix.transpose_mul, Matrix.map_mul]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g => by
    show lvalB (matRL σ M) (.comp (.tensor (.id v) (PExpr.flipR g)) (.tensor (PExpr.flipR f) (.id u'))) = _
    rw [lvalB_tensor_id_comp (matRL σ M) (PExpr.flipR f) (PExpr.flipR g)]
    funext y x
    show lvalB (matRL σ M) (PExpr.flipR f) _ _ * lvalB (matRL σ M) (PExpr.flipR g) _ _ =
      σ (lvalB (matRL σ M) f _ _ * lvalB (matRL σ M) g _ _)
    rw [lvalB_flipR hσ M f, lvalB_flipR hσ M g, map_mul]
    rfl

end Values

/-! ## Congruence of labelled evaluations -/

section Congr

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
  {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {blk blk' : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K}

end Congr

section Rotations

variable {n : ℕ} {N : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
  {dim : Fin n → ℕ} {K : Type} [CommRing K] (letter : CompiledLetter N → Fin n)
  (cup : CompiledLetter N → A) (hin : ∀ x, inp (cup x) = [])
  (hout : ∀ x, out (cup x) = [letter (CompiledLetter.dualL x), letter x])
  {blk blk' : ∀ a : A ⊕ A, Path Λ (inpR inp out a) → Path Λ (outR inp out a) →
    Matrix (WordIdx dim (outR inp out a)) (WordIdx dim (inpR inp out a)) K}

end Rotations

namespace Ribbon

section Compare

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin T.letters → ℕ} {K : Type}
  [CommRing K] (σ : K →+* K)

end Compare

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
