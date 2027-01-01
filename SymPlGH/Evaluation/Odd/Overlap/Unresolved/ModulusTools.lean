module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotSplit
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.CliffordElim
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotNormal

/-!
# Tools for the modulus property on the rest of a block

See Section 15.

* `prod_mul_prod_unit`, `prod_mul_comm_unit`: reordering a product of factors that commute up to
  scalars of modulus one changes it by a scalar of modulus one.
* `prod_ofFn_trailing_one`: trailing factors `1` can be dropped from an ordered product.
* `modulus_smul`, `modulus_vec_smul`: the modulus property is unchanged by scalars of modulus one
  on the operator and by nonzero scalars on the vector.
* `Erg_hom`: the graded embedding of a homogeneous operator is one graded embedding.
* `Erg_list_prod`: the graded embedding of an ordered product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open scoped ComplexOrder
open GradedDensity (SpinIdx idxList tot)
open Algebra.Super (IsHom evenPart oddPart gradingOp)

section Generic

variable {r : Type} [Fintype r] [DecidableEq r]

/-- A product of matrices each commuting with `y` up to a unimodular scalar commutes with `y` up to
    a unimodular scalar. -/
theorem prod_mul_comm_unit : ∀ (m : ℕ) (x : Fin m → Matrix r r ℂ) (y : Matrix r r ℂ),
    (∀ i, ∃ s : ℂ, ‖s‖ = 1 ∧ x i * y = s • (y * x i)) →
    ∃ c : ℂ, ‖c‖ = 1 ∧ (List.ofFn x).prod * y = c • (y * (List.ofFn x).prod)
  | 0, x, y, _ => ⟨1, by simp, by simp⟩
  | m + 1, x, y, h => by
    obtain ⟨c, c0, hc⟩ := prod_mul_comm_unit m (fun i => x i.succ) y (fun i => h i.succ)
    obtain ⟨s, s0, hs⟩ := h 0
    refine ⟨s * c, by rw [norm_mul, s0, c0, one_mul], ?_⟩
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_assoc, hc, Matrix.mul_smul, ← Matrix.mul_assoc,
      hs, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm c s]

/-- Ordered products of families commuting up to unimodular scalars multiply up to a unimodular
    scalar. -/
theorem prod_mul_prod_unit : ∀ (m : ℕ) (x y : Fin m → Matrix r r ℂ),
    (∀ i j, j < i → ∃ s : ℂ, ‖s‖ = 1 ∧ x i * y j = s • (y j * x i)) →
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (List.ofFn x).prod * (List.ofFn y).prod = c • (List.ofFn fun i => x i * y i).prod
  | 0, x, y, _ => ⟨1, by simp, by simp⟩
  | m + 1, x, y, h => by
    obtain ⟨c₁, c₁0, hc₁⟩ := prod_mul_comm_unit m (fun i => x i.succ) (y 0)
      (fun i => h i.succ 0 (Fin.succ_pos i))
    obtain ⟨c₂, c₂0, hc₂⟩ := prod_mul_prod_unit m (fun i => x i.succ) (fun i => y i.succ)
      (fun i j hji => h i.succ j.succ (Fin.succ_lt_succ_iff.mpr hji))
    refine ⟨c₁ * c₂, by rw [norm_mul, c₁0, c₂0, one_mul], ?_⟩
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons]
    calc x 0 * (List.ofFn fun i => x i.succ).prod * (y 0 * (List.ofFn fun i => y i.succ).prod)
        = x 0 * ((List.ofFn fun i => x i.succ).prod * y 0) * (List.ofFn fun i => y i.succ).prod := by
          simp only [Matrix.mul_assoc]
      _ = c₁ • (x 0 * y 0 * ((List.ofFn fun i => x i.succ).prod *
            (List.ofFn fun i => y i.succ).prod)) := by
          rw [hc₁, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc₂, Matrix.mul_smul, smul_smul]

/-- Trailing identity factors may be dropped from an ordered product. -/
theorem prod_ofFn_trailing_one {n : ℕ} : ∀ (N : ℕ) (hN : n ≤ N) (f : Fin N → Matrix r r ℂ),
    (∀ p : Fin N, n ≤ p.val → f p = 1) →
    (List.ofFn f).prod = (List.ofFn fun q : Fin n => f (Fin.castLE hN q)).prod
  | N, hN, f, hf => by
    induction N with
    | zero =>
      have : n = 0 := by omega
      subst this; rfl
    | succ N ih =>
      rcases Nat.lt_or_ge N n with h | h
      · have : n = N + 1 := by omega
        subst this; rfl
      · rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, hf (Fin.last N) (by simp; omega),
          List.prod_singleton, Matrix.mul_one,
          ih h (fun p => f p.castSucc) (fun p hp => hf p.castSucc (by simpa using hp))]
        rfl

omit [DecidableEq r] in
/-- The modulus property is preserved by unimodular scalars on the operator. -/
theorem modulus_smul {v : r → ℂ} {X : Matrix r r ℂ} {c : ℂ} (hc : ‖c‖ = 1)
    (h : ModulusZeroOrNorm v X) : ModulusZeroOrNorm v (c • X) := by
  unfold ModulusZeroOrNorm at h ⊢
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, hc, one_mul]
  exact h

omit [DecidableEq r] in
/-- The modulus property is preserved by scalars on the vector. -/
theorem modulus_vec_smul {v : r → ℂ} {X : Matrix r r ℂ} (lam : ℂ)
    (h : ModulusZeroOrNorm v X) : ModulusZeroOrNorm (lam • v) X := by
  unfold ModulusZeroOrNorm at h ⊢
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, norm_mul]
  rcases h with h | h
  · left; rw [h]; simp
  · right; rw [h]

end Generic

variable {S : SiteAlphabet}

/-- The graded embedding of a homogeneous operator is one graded embedding. -/
theorem Erg_hom {w : List (Fin S.types)} {p : Fin w.length} {f : Fin S.types} (h : w[p] = f)
    {d : ZMod 2} {X : SiteMat S f} (hX : IsHom (sitePar S f) d X) :
    Erg w p f X = embedH w p d (natMat X) := by
  subst h
  exact ShiftClock.embedAt_homog w p X d hX

/-- The site embedding of an ordered product is the ordered product of the embeddings. -/
theorem Erg_list_prod {w : List (Fin S.types)} {p : Fin w.length} {f : Fin S.types} (h : w[p] = f) :
    ∀ (m : ℕ) (X : Fin m → SiteMat S f),
      Erg w p f (List.ofFn X).prod = (List.ofFn fun i => Erg w p f (X i)).prod
  | 0, X => by simp [Erg_one h]
  | m + 1, X => by
    rw [List.ofFn_succ, List.prod_cons, Erg_mul h, Erg_list_prod h m, List.ofFn_succ, List.prod_cons]

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
