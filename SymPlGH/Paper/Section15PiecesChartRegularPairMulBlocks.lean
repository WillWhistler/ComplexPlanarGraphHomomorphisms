module

public import SymPlGH.Paper.Section15LoopsSwapPairs

/-!
# Reading the product of two pairs through padding blocks

A padding has a matrix block for each unlifted and each lifted label.
On a tensor product these blocks multiply in order. The two readings of
a map commute with composition, tensoring and regrouping the factors.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps.ChartRegularPair

open Matrix
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {H X Y Z X' Y' A B C A' B' : Type} [Fintype H]

/-- Padding blocks of two factors in order. -/
def prod (R : X → A → Matrix H H ℂ) (S : Y → B → Matrix H H ℂ) :
    X × Y → A × B → Matrix H H ℂ := fun x a => R x.1 a.1 * S x.2 a.2

/-- Applying the lifted map to its input and applying the original map
to its output give the same read. -/
def Rel [Fintype X] [Fintype B] (R : X → A → Matrix H H ℂ) (S : Y → B → Matrix H H ℂ)
    (f : Matrix Y X ℂ) (m : Matrix B A ℂ) : Prop :=
  ∀ y a, ∑ b, m b a • S y b = ∑ x, f y x • R x a

variable {R : X → A → Matrix H H ℂ} {S : Y → B → Matrix H H ℂ}
  {T : Z → C → Matrix H H ℂ} {R' : X' → A' → Matrix H H ℂ} {S' : Y' → B' → Matrix H H ℂ}
  {f : Matrix Y X ℂ} {g : Matrix Z Y ℂ} {m : Matrix B A ℂ} {n : Matrix C B ℂ}
  {f' : Matrix Y' X' ℂ} {m' : Matrix B' A' ℂ}

omit [Fintype H] in
theorem Rel.ident [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] (R : X → A → Matrix H H ℂ) :
    Rel R R 1 1 := by
  intro x a
  simp [Matrix.one_apply, ite_smul]

omit [Fintype H] in
theorem Rel.comp [Fintype X] [Fintype B] [Fintype Y] [Fintype C]
    (hg : Rel S T g n) (hf : Rel R S f m) : Rel R T (g * f) (n * m) := by
  intro z a
  calc
    _ = ∑ b, m b a • ∑ c, n c b • T z c := by
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [mul_comm]
    _ = ∑ y, g z y • ∑ b, m b a • S y b := by
      simp only [hg _ _, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
    _ = _ := by
      simp only [hf _ _, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]

omit [Fintype H] in
theorem Rel.cancel [Fintype X] [Fintype B] [Fintype Y] [DecidableEq Y] [Fintype C]
    {T' : Y → C → Matrix H H ℂ}
    (hg : Rel S T' 1 n) (h : Rel R T' f (n * m)) : Rel R S f m := by
  intro y a
  rw [← h y a]
  have e (b : B) : ∑ c, n c b • T' y c = S y b := by
    simpa [Matrix.one_apply, ite_smul] using hg y b
  conv_lhs => arg 2; ext b; rw [← e b]
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

theorem Rel.tensor [Fintype X] [Fintype B] [Fintype X'] [Fintype B']
    (hf : Rel R S f m) (hg : Rel R' S' f' m') :
    Rel (prod R R') (prod S S') (f ⊗ₖ f') (m ⊗ₖ m') := by
  rintro ⟨y, y'⟩ ⟨a, a'⟩
  calc
    _ = (∑ b, m b a • S y b) * (∑ b', m' b' a' • S' y' b') := by
      simp only [Fintype.sum_prod_type, prod, Matrix.kroneckerMap_apply, Finset.sum_mul,
        Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [mul_comm]
    _ = _ := by
      rw [hf, hg]
      simp only [Fintype.sum_prod_type, prod, Matrix.kroneckerMap_apply, Finset.sum_mul,
        Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [mul_comm]

omit [Fintype H] in
theorem Rel.reindex [Fintype X] [Fintype B] [Fintype X'] [Fintype B']
    (hf : Rel R S f m) (u : X' ≃ X) (v : Y' ≃ Y) (s : A' ≃ A) (t : B' ≃ B)
    (hr : ∀ x a, R' x a = R (u x) (s a)) (hs : ∀ y b, S' y b = S (v y) (t b)) :
    Rel R' S' (f.submatrix v u) (m.submatrix t s) := by
  intro y a
  simp only [hr, hs, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv t _ _ (fun _ => rfl)).trans
    ((hf (v y) (s a)).trans (Fintype.sum_equiv u _ _ (fun _ => rfl)).symm)

/-- The factor on the new first leg passes the old pair before
the two independent products are formed. -/
theorem Rel.loop [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {D : Matrix (X × (X × X)) ((X × X) × X) ℂ}
    {E : Matrix (A × (A × A)) ((A × A) × A) ℂ}
    {p : Matrix X (X × X) ℂ} {q : Matrix A (A × A) ℂ}
    (hd : Rel (prod (prod R R) R) (prod R (prod R R)) D E)
    (hp : Rel (prod R R) R p q) :
    Rel (prod (prod R R) (prod R R)) (prod R R) (loopPairCompose D p) (loopPairCompose E q) := by
  rw [loopPairCompose_eq, loopPairCompose_eq]
  refine (hp.tensor hp).comp ?_
  refine (hd.tensor (Rel.ident R)).reindex (pairRegroupIn X) (pairRegroupOut X)
    (pairRegroupIn A) (pairRegroupOut A) ?_ ?_
  · intro x a
    simp only [prod, pairRegroupIn, Equiv.coe_fn_mk, Matrix.mul_assoc]
  · intro x a
    simp only [prod, pairRegroupOut, Equiv.coe_fn_mk, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps.ChartRegularPair
