module

public import SymPlGH.Decision.Compile.Bal.Action
public import SymPlGH.Decision.Compile.Bal.Queries
public import SymPlGH.Literature.CompactOpeningMatrixRowState
public import SymPlGH.Decision.Compile.Bal.EncComplete

/-!
# Positivity and sizes of the states in a model

Section 43 (equalities of actual matrices are checked in these conventions) and Lemma 43.1. In a
category with a flat reading the trace of the reading is
a faithful positive functional on the endomorphisms of every object (`FlatCat.rowState`).

In a model of a shape passing the action checks, the left regular matrices `L_i` of the basis of
the reference satisfy `Σ τ(L_l) L_l = 1` (`sum_trace_smul_regL`), so the vector `u = (τ(L_n))_n`
is carried by `L_j` to the `j`-th basis vector (`regL_mulVec_u`). A state `f : 1 → X` intertwines
the left actions of the reference on `1` and on `X`, so its reading is determined by its value at
`u`: the states on `X` span at most as many dimensions as `X` has flat coordinates
(`Model.finrank_states_le`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.ComplexDagger Finset
open scoped Matrix

/-! ### Flat matrices as matrices -/

/-- The `r × c` matrix of a flat matrix. -/
def fM (r c : ℕ) (F : FM) : Matrix (Fin r) (Fin c) ℂ := Matrix.of fun i j => F i j

/-- The square matrix of a flat product is the product of the square matrices. -/
theorem fM_fmul (r n c : ℕ) (F G : FM) : fM r c (fmul r n c F G) = fM r n F * fM n c G := by
  ext i j
  simp only [fM, fmul, Matrix.of_apply, Matrix.mul_apply, i.isLt, j.isLt, and_self, ite_true]
  exact (Fin.sum_univ_eq_sum_range (fun m => F i m * G m j) n).symm

/-- The square matrix of a flat adjoint is the adjoint of the square matrix. -/
theorem fM_fadj (r c : ℕ) (F : FM) : fM c r (fadj r c F) = (fM r c F)ᴴ := by
  ext i j
  simp [fM, fadj, Matrix.conjTranspose_apply]

/-- Two boxed flat matrices with the same square matrix are equal. -/
theorem fM_injective {r c : ℕ} {F G : FM} (hF : Boxed r c F) (hG : Boxed r c G)
    (h : fM r c F = fM r c G) : F = G :=
  Boxed.ext hF hG fun i hi j hj => congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩

namespace FlatCat

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : SymPlGH.MonoidalDagger C} (r : FlatCat d)

/-- The reading as a linear map to matrices. -/
def readM (X Y : C) : (X ⟶ Y) →ₗ[ℂ] Matrix (Fin (r.osz Y)) (Fin (r.osz X)) ℂ where
  toFun f := fM _ _ (r.read f)
  map_add' f g := by ext i j; simp [fM]
  map_smul' c f := by ext i j; simp [fM]

/-- The matrix reading of maps between two objects is injective. -/
theorem readM_injective (X Y : C) : Function.Injective (r.readM X Y) := fun f g h =>
  r.read_injective (fM_injective (r.boxed f) (r.boxed g) h)

/-- The matrix reading of a composite is the product of the readings in reverse order. -/
theorem readM_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    r.readM X Z (f ≫ g) = r.readM Y Z g * r.readM X Y f := by
  change fM _ _ (r.read (f ≫ g)) = fM _ _ (r.read g) * fM _ _ (r.read f)
  rw [r.read_comp, mL, fM_fmul]

/-- The matrix reading of an adjoint is the adjoint of the reading. -/
theorem readM_adjoint {X Y : C} (f : X ⟶ Y) :
    r.readM Y X (d.adjoint f) = (r.readM X Y f)ᴴ := by
  change fM _ _ (r.read (d.adjoint f)) = (fM _ _ (r.read f))ᴴ
  rw [r.read_adjoint, aL, fM_fadj]

/-- **The trace of the reading** is a faithful positive functional. -/
def rowState (X : C) : d.toComplexDagger.RowState X :=
  RowState.ofMatrixRead (fun X => Fin (r.osz X)) r.readM X (fun Y => r.readM_injective X Y)
    r.readM_comp r.readM_adjoint

end FlatCat

/-! ### The regular matrices of the reference -/

namespace Shape

variable {s : Shape} {A : ℕ → FM}

/-- Under the action checks the left regular actions weighted by their traces sum to the identity. -/
alias sum_trace_smul_regL := SymPlGH.Decision.Compile.Bal.Shape.sum_trace_regL

/-- The vector `u = (τ(L_n))_n`. -/
def uvec (s : Shape) (A : ℕ → FM) : Fin s.kdim → ℂ := fun n => Matrix.trace (s.regL A n)

/-- Under the action checks the left regular action of `b_j` sends the unit vector to the `j`-th
    basis vector. -/
theorem regL_mulVec_u (hA : s.ActionChecks A) (j : Fin s.kdim) :
    s.regL A j *ᵥ uvec s A = Pi.single j 1 := by
  funext m
  have e : (s.regL A j *ᵥ uvec s A) m =
      Matrix.trace (s.regL A m * s.regL A j * ∑ n, Matrix.trace (s.regL A n) • s.regL A n) := by
    simp only [Matrix.mulVec, dotProduct, uvec, hA.regLeft, cst, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_comm]
  rw [e, sum_trace_smul_regL hA, Matrix.mul_one, hA.orth]
  by_cases h : m = j
  · subst h; simp
  · simp [h]

end Shape

/-! ### The size of the states -/

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A)

/-- The size of the unit code list is the reference dimension. -/
theorem szL_unit : szL M.r.dim [0] = s.kdim := by
  simp [szL, M.dim_zero]

/-- The size of the unit of the model is the reference dimension. -/
theorem osz_unit : M.r.osz (𝟙_ M.C) = s.kdim := by
  rw [FlatCat.osz, M.r.ol_unit, M.u_eq, szL_unit]

/-- The left action of the basis element `j` on the reference, entrywise. -/
theorem regL_apply (j m n : ℕ) (hj : j < s.kdim) (hm : m < s.kdim) (hn : n < s.kdim) :
    s.regL A ⟨j, hj⟩ ⟨m, hm⟩ ⟨n, hn⟩ =
      fbox (s.cdim 0) (s.cdim 0) (s.mat A (s.actLIdx 0 j)) m n := by
  simp [Shape.regL, fmat, fbox, Shape.cdim, hm, hn]

/-- The extension of `u` by zero. -/
def uN (s : Shape) (A : ℕ → FM) (n : ℕ) : ℂ := if h : n < s.kdim then Shape.uvec s A ⟨n, h⟩ else 0

/-- Under the action checks the left action of `b_j` on the unit coordinates gives the indicator of
    `j`. -/
theorem delta_sum (hA : s.ActionChecks A) (j m : ℕ) (hj : j < s.kdim) (hm : m < s.kdim) :
    ∑ n ∈ range s.kdim, fbox (s.cdim 0) (s.cdim 0) (s.mat A (s.actLIdx 0 j)) m n * uN s A n =
      if m = j then 1 else 0 := by
  have h := congrFun (Shape.regL_mulVec_u hA ⟨j, hj⟩) ⟨m, hm⟩
  simp only [Matrix.mulVec, dotProduct] at h
  rw [← Fin.sum_univ_eq_sum_range (fun n => fbox (s.cdim 0) (s.cdim 0) (s.mat A (s.actLIdx 0 j)) m n *
    uN s A n)]
  convert h using 1
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [regL_apply j m n hj hm n.isLt]
    simp [uN, n.isLt]
  · by_cases e : m = j
    · subst e; simp
    · simp [e, Fin.ext_iff]

/-- **The states on an object span at most as many dimensions as it has flat coordinates.** -/
theorem finrank_states_le (hA : s.ActionChecks A) (X : M.C) :
    Module.finrank ℂ (𝟙_ M.C ⟶ X) ≤ M.r.osz X := by
  let Ψ : (𝟙_ M.C ⟶ X) →ₗ[ℂ] (Fin (M.r.osz X) → ℂ) :=
    { toFun := fun f x => ∑ n ∈ range s.kdim, M.r.read f x n * uN s A n
      map_add' := fun f g => by
        funext x; simp [M.r.read_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext x; simp [M.r.read_smul, mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hv : ∀ y < M.r.osz X, ∑ n ∈ range s.kdim, M.r.read f y n * uN s A n = 0 := fun y hy =>
      congrFun hf ⟨y, hy⟩
    apply M.r.read_injective
    rw [map_zero]
    refine Boxed.ext (M.r.boxed f) (fun _ _ _ => rfl) fun x hx j hj => ?_
    change j < szL M.r.dim (M.r.ol (𝟙_ M.C)) at hj
    rw [M.r.ol_unit, M.u_eq, szL_unit] at hj
    have hl := M.r.read_lact f j (by rw [M.u_eq, M.dim_zero]; exact hj)
    rw [M.r.ol_unit, M.u_eq, M.lact_one 0 (Nat.zero_le _) j hj] at hl
    have hent : ∀ n < s.kdim, ∑ m ∈ range s.kdim, M.r.read f x m *
          fbox (s.cdim 0) (s.cdim 0) (s.mat A (s.actLIdx 0 j)) m n =
        ∑ y ∈ range (M.r.osz X), M.r.lact (M.r.ol X) j x y * M.r.read f y n := fun n hn => by
      have := congrFun (congrFun hl x) n
      simp only [mL, fmul, szL_unit] at this
      rw [ite_eq_left ⟨hx, hn⟩, ite_eq_left ⟨hx, hn⟩] at this
      exact this
    calc M.r.read f x j
        = ∑ m ∈ range s.kdim, M.r.read f x m * (if m = j then 1 else 0) := by
          rw [Finset.sum_eq_single j (fun m _ hm => by simp [hm]) (fun h => absurd (mem_range.2 hj) h)]
          simp
      _ = ∑ m ∈ range s.kdim, M.r.read f x m * ∑ n ∈ range s.kdim,
            fbox (s.cdim 0) (s.cdim 0) (s.mat A (s.actLIdx 0 j)) m n * uN s A n :=
          Finset.sum_congr rfl fun m hm => by rw [delta_sum hA j m hj (mem_range.1 hm)]
      _ = ∑ n ∈ range s.kdim, (∑ m ∈ range s.kdim, M.r.read f x m *
            fbox (s.cdim 0) (s.cdim 0) (s.mat A (s.actLIdx 0 j)) m n) * uN s A n := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ n ∈ range s.kdim, (∑ y ∈ range (M.r.osz X), M.r.lact (M.r.ol X) j x y *
            M.r.read f y n) * uN s A n :=
          Finset.sum_congr rfl fun n hn => by rw [hent n (mem_range.1 hn)]
      _ = ∑ y ∈ range (M.r.osz X), M.r.lact (M.r.ol X) j x y *
            ∑ n ∈ range s.kdim, M.r.read f y n * uN s A n := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun y hy => by rw [hv y (mem_range.1 hy), mul_zero]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

end Model

end SymPlGH.Decision.Compile.Bal
