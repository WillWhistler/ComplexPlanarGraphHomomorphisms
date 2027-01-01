module

public import SymPlGH.Paper.Section15PiecesT3_1572

/-!
# Lemma 15.76 ((T3) insertion): operators placed after a doubled wire, with a word coordinate passing it

For a passage `c` of `𝒩` through a wire `Y`, blocks `PB w w′` of the passage of a word through `Y` and operators
`K w′` of `𝒩 ⊗ T`, the operator `(c^* ⊗ 1)(∑_{w′} PB w w′ ⊗ K w′)(c ⊗ 1)` of `(𝒩 ⊗ Y) ⊗ T` (`afterWord`).

* `passOver_mul_afterWord`, `afterWord_mul_passOver`: a map `S` carried past `Y` composes with it on the operators;
* `afterWord_gap`: **the step of the gap law**: if `S K_{w″} = ∑_{W″ ↦ w″} t(W″) K′_{W″} S` and the blocks of the
  passage of the longer word, weighted by `t` on the coordinates over `w`, are those of the shorter word, then `S`
  carried past `Y` takes the operators of the shorter word to those of the longer one.

Paper: Lemma 15.76, the proof, the insertion of the arcs in the graded tensor product of the step (T2e).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

section AfterWord

variable {k : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Y × Fin k) (Fin k × Y) ℂ)
  {W : Type} [Fintype W] [DecidableEq W]

/-- **Operators placed after a wire, a coordinate `w` of a word passing it**: `(c^* ⊗ 1)(∑_{w′} PB w w′ ⊗ K w′)(c ⊗ 1)`
from `(𝒩 ⊗ Y) ⊗ T` to `(𝒩 ⊗ Y) ⊗ T′`. -/
def afterWord {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    (PB : W → W → Matrix Y Y ℂ) (w : W) (K : W → Matrix (Fin k × T') (Fin k × T) ℂ) :
    Matrix ((Fin k × Y) × T') ((Fin k × Y) × T) ℂ :=
  (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) *
    (∑ w', PB w w' ⊗ₖ K w').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
    (c ⊗ₖ (1 : Matrix T T ℂ))

variable {c}
variable {T T' T'' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype T'']
  [DecidableEq T'']

theorem gap_kron_finsum {ι A B C E : Type} [Fintype ι] (M : Matrix A B ℂ) (f : ι → Matrix C E ℂ) :
    M ⊗ₖ (∑ i, f i) = ∑ i, M ⊗ₖ f i := by
  ext a b; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem gap_finsum_kron {ι A B C E : Type} [Fintype ι] (f : ι → Matrix A B ℂ) (M : Matrix C E ℂ) :
    (∑ i, f i) ⊗ₖ M = ∑ i, f i ⊗ₖ M := by
  ext a b; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem gap_submatrix_sum {ι m n m' n' : Type} [Fintype ι] (f : ι → Matrix m n ℂ) (r : m' → m) (q : n' → n) :
    (∑ i, f i).submatrix r q = ∑ i, (f i).submatrix r q := by
  ext; simp [Matrix.sum_apply]

theorem gap_submatrix_smul_sum {ι m n m' n' : Type} [Fintype ι] (a : ι → ℂ) (f : ι → Matrix m n ℂ) (r : m' → m)
    (q : n' → n) : (∑ i, a i • f i).submatrix r q = ∑ i, a i • (f i).submatrix r q := by
  ext; simp [Matrix.sum_apply]

/-- **A map carried past the wire, followed by the operators placed after it**: `S` composes with the operators. -/
theorem passOver_mul_afterWord (hc : c * cᴴ = 1) (S : Matrix (Fin k × T'') (Fin k × T') ℂ)
    (PB : W → W → Matrix Y Y ℂ) (w : W) (K : W → Matrix (Fin k × T') (Fin k × T) ℂ) :
    passOver c S * afterWord c PB w K = afterWord c PB w (fun w' => S * K w') := by
  have h1 : (c ⊗ₖ (1 : Matrix T' T' ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one]
  have h2 : ((1 : Matrix Y Y ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc Y (Fin k) T'') (Equiv.prodAssoc Y (Fin k) T') *
      (∑ w', PB w w' ⊗ₖ K w').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      (∑ w', PB w w' ⊗ₖ (S * K w')).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [Matrix.submatrix_mul_equiv]
    congr 1
    simp only [Matrix.mul_sum, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  unfold passOver afterWord
  calc _ = (cᴴ ⊗ₖ (1 : Matrix T'' T'' ℂ)) * (((1 : Matrix Y Y ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _) * ((c ⊗ₖ (1 : Matrix T' T' ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ))) *
        (∑ w', PB w w' ⊗ₖ K w').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) *
        (c ⊗ₖ (1 : Matrix T T ℂ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_one, h2]

/-- **The operators placed after the wire, followed by a map carried past it.** -/
theorem afterWord_mul_passOver (hc : c * cᴴ = 1) (S : Matrix (Fin k × T') (Fin k × T) ℂ)
    (PB : W → W → Matrix Y Y ℂ) (w : W) (K : W → Matrix (Fin k × T'') (Fin k × T') ℂ) :
    afterWord c PB w K * passOver c S = afterWord c PB w (fun w' => K w' * S) := by
  have h1 : (c ⊗ₖ (1 : Matrix T' T' ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one]
  have h2 : (∑ w', PB w w' ⊗ₖ K w').submatrix (Equiv.prodAssoc Y (Fin k) T'') (Equiv.prodAssoc Y (Fin k) T') *
      ((1 : Matrix Y Y ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      (∑ w', PB w w' ⊗ₖ (K w' * S)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [Matrix.submatrix_mul_equiv]
    congr 1
    simp only [Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  unfold passOver afterWord
  calc _ = (cᴴ ⊗ₖ (1 : Matrix T'' T'' ℂ)) * ((∑ w', PB w w' ⊗ₖ K w').submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _) * ((c ⊗ₖ (1 : Matrix T' T' ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ))) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) *
        (c ⊗ₖ (1 : Matrix T T ℂ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_one, h2]

/-- `afterWord` is linear in the operators: a combination of the operators. -/
theorem afterWord_sum_smul {V : Type} [Fintype V] (PB : W → W → Matrix Y Y ℂ) (w : W) (a : W → V → ℂ)
    (X : V → Matrix (Fin k × T') (Fin k × T) ℂ) :
    afterWord c PB w (fun w' => ∑ v, a w' v • X v) =
      (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) *
        (∑ v, (∑ w', a w' v • PB w w') ⊗ₖ X v).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (c ⊗ₖ (1 : Matrix T T ℂ)) := by
  unfold afterWord
  congr 2
  congr 1
  simp only [gap_kron_finsum, gap_finsum_kron, Matrix.kronecker_smul, Matrix.smul_kronecker]
  exact Finset.sum_comm

variable {W' : Type} [Fintype W'] [DecidableEq W']

/-- **The step of the gap law** (Lemma 15.76): let `drop : W′ → W` forget the coordinates of the inserted letters
and `t` weigh them by the unit. If `S K_{w″} = ∑_{drop W″ = w″} t(W″) K′_{W″} S`, and the blocks `PB′` of the passage
of the longer word, weighted by `t` over `w`, are the blocks `PB` of the shorter one weighted by `t`, then
`S` carried past the wire takes the letter charts `L l w ⊗ 1` followed by the operators of the shorter word to the
letter charts weighted by `t` followed by those of the longer word. -/
theorem afterWord_gap (hc : c * cᴴ = 1) {H : Type} [Fintype H] (S : Matrix (Fin k × T') (Fin k × T) ℂ)
    (PB : W → W → Matrix Y Y ℂ) (PB' : W' → W' → Matrix Y Y ℂ) (drop : W' → W) (t : W' → ℂ)
    (K : W → Matrix (Fin k × T) (Fin k × T) ℂ) (K' : W' → Matrix (Fin k × T') (Fin k × T') ℂ)
    (L : H → W → Matrix (Fin k × Y) (Fin k × Y) ℂ)
    (hL : ∀ l w, passOver c S * (L l w ⊗ₖ (1 : Matrix T T ℂ)) = (L l w ⊗ₖ (1 : Matrix T' T' ℂ)) * passOver c S)
    (hK : ∀ w'', S * K w'' = ∑ W'', (if drop W'' = w'' then t W'' else 0) • (K' W'' * S))
    (hP : ∀ w W'', ∑ V, (if drop V = w then t V else 0) • PB' V W'' = t W'' • PB w (drop W'')) :
    passOver c S * ∑ l, ∑ w, (L l w ⊗ₖ (1 : Matrix T T ℂ)) * afterWord c PB w K =
      (∑ l, ∑ V, ((t V • L l (drop V)) ⊗ₖ (1 : Matrix T' T' ℂ)) * afterWord c PB' V K') * passOver c S := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun l _ => ?_
  have lhs : ∀ w, passOver c S * ((L l w ⊗ₖ (1 : Matrix T T ℂ)) * afterWord c PB w K) =
      (L l w ⊗ₖ (1 : Matrix T' T' ℂ)) *
        ∑ V, (if drop V = w then t V else 0) • afterWord c PB' V (fun w' => K' w' * S) := by
    intro w
    rw [← Matrix.mul_assoc, hL l w, Matrix.mul_assoc, passOver_mul_afterWord hc]
    congr 1
    have e1 : (fun w' => S * K w') = fun w' => ∑ W'', (if drop W'' = w' then t W'' else 0) • (K' W'' * S) :=
      funext hK
    rw [e1, afterWord_sum_smul]
    have e2 : ∀ W'', (∑ w', (if drop W'' = w' then t W'' else 0) • PB w w') = t W'' • PB w (drop W'') := by
      intro W''
      rw [Finset.sum_eq_single (drop W'')]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    simp only [e2, ← hP]
    have h3 : (∑ x, (∑ V, (if drop V = w then t V else 0) • PB' V x) ⊗ₖ (K' x * S)) =
        ∑ V, (if drop V = w then t V else 0) • ∑ x, PB' V x ⊗ₖ (K' x * S) := by
      simp only [gap_finsum_kron, Matrix.smul_kronecker, Finset.smul_sum]
      exact Finset.sum_comm
    rw [h3, gap_submatrix_smul_sum]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  simp only [lhs, Matrix.mul_sum, Matrix.mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [Finset.sum_eq_single (drop V)]
  · simp only [ite_true, Matrix.smul_kronecker, Matrix.smul_mul]
    rw [afterWord_mul_passOver hc]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end AfterWord

end SymPlGH.Paper.Section15Steps
