module

public import SymPlGH.Evaluation.Frames.Numerical
public import SymPlGH.Evaluation.Frames.WordIntertwine

/-!
# Finite type through the opening of words

See Theorems 13.16 and 13.30.

A literal map `M` intertwined by the opening with a physical map `g` satisfies
`M ⊗ Q = U_Y (Q ⊗ g) U_Xᴴ` once `Q` lies below the regular pattern (`Intertwines.kron_eq`): `M ⊗ Q` is a
fixed linear reading of `g`. Since `M ↦ M ⊗ Q` is injective for `Q ≠ 0`, finitely many rays of the
physical maps give finitely many rays of the literal maps intertwined with them
(`rays_finite_of_reading`, `Intertwines.rays_finite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

/-- **Rays through a fixed injective reading**: if every vector of `S` is read by an injective linear map
as a fixed linear image of a vector of `T`, finitely many rays of `T` give finitely many rays of `S`. -/
theorem rays_finite_of_reading {V W X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [AddCommGroup X] [Module ℂ X] (f : V →ₗ[ℂ] W) (hf : Function.Injective f)
    (Φ : X →ₗ[ℂ] W) {S : Set V} {T : Set X} (read : ∀ M ∈ S, ∃ g ∈ T, f M = Φ g)
    (finite : (projectiveRay ℂ '' T).Finite) : (projectiveRay ℂ '' S).Finite := by
  apply (finite.image fun ρ => (ρ.map Φ).comap f).subset
  rintro _ ⟨M, hM, rfl⟩
  obtain ⟨g, hg, e⟩ := read M hM
  refine ⟨projectiveRay ℂ g, ⟨g, hg, rfl⟩, ?_⟩
  show Submodule.comap f (Submodule.map Φ (projectiveRay ℂ g)) = projectiveRay ℂ M
  rw [← projectiveRay_map, ← e, projectiveRay_map, Submodule.comap_map_eq_of_injective hf]

namespace WordOpening

variable {n : ℕ} {R : Matrix (Fin 2 → Fin (n + 2)) (Fin 2 → Fin (n + 2)) ℂ} {square : R * R = 1}
  {braid : SatisfiesAdjacentBraid R} {self : Rᴴ = R}
  {fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0}
  {natural : SatisfiesCopyNaturality R}

local notation "H" => (Fin (n + 2) → Fin (n + 2))
local notation "I[" w "]" => Word.Index (fun _ : Bool => n + 2) w
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "U" => wordOpen R square braid self fix natural

/-- **The literal map is a fixed linear reading of the physical map**: `M ⊗ Q = U_Y (Q ⊗ g) U_Xᴴ`. -/
theorem Intertwines.kron_eq {Q : Matrix H H ℂ} (right : Q * O = Q) {X Y : Word Bool}
    {M g : Matrix I[Y] I[X] ℂ} (h : Intertwines R square braid self fix natural Q M g) :
    M ⊗ₖ Q = U Y * (Q ⊗ₖ g) * (U X)ᴴ := by
  have range := (wordOpen_projections R square braid self fix natural X).2
  unfold Intertwines at h
  rw [← h, Matrix.mul_assoc, range, ← Matrix.mul_kronecker_mul, Matrix.mul_one, right]

/-- The reading `M ↦ M ⊗ Q` is injective for `Q ≠ 0`. -/
theorem kron_right_injective {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {Q : Matrix γ δ ℂ} (hQ : Q ≠ 0) :
    Function.Injective fun M : Matrix α β ℂ => M ⊗ₖ Q := by
  intro M M' e
  obtain ⟨c, d, hcd⟩ : ∃ c d, Q c d ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (Matrix.ext h)
  ext a b
  have := congrFun (congrFun e (a, c)) (b, d)
  simp only [Matrix.kroneckerMap_apply] at this
  exact mul_right_cancel₀ hcd this

/-- **Finite type of the literal maps intertwined with physical maps of finite type** (Theorem 13.30):
if every literal map of `S` is intertwined by the opening with a physical map of `T`, and `T` has
finitely many rays, so has `S`. -/
theorem Intertwines.rays_finite {Q : Matrix H H ℂ} (right : Q * O = Q) (hQ : Q ≠ 0) {X Y : Word Bool}
    {S T : Set (Matrix I[Y] I[X] ℂ)}
    (inter : ∀ M ∈ S, ∃ g ∈ T, Intertwines R square braid self fix natural Q M g)
    (finite : (projectiveRay ℂ '' T).Finite) : (projectiveRay ℂ '' S).Finite := by
  let f : Matrix I[Y] I[X] ℂ →ₗ[ℂ] Matrix (I[Y] × H) (I[X] × H) ℂ :=
    { toFun := fun M => M ⊗ₖ Q
      map_add' := fun M M' => Matrix.add_kronecker M M' Q
      map_smul' := fun c M => Matrix.smul_kronecker c M Q }
  let Φ : Matrix I[Y] I[X] ℂ →ₗ[ℂ] Matrix (I[Y] × H) (I[X] × H) ℂ :=
    { toFun := fun g => U Y * (Q ⊗ₖ g) * (U X)ᴴ
      map_add' := fun g g' => by rw [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c g => by
        rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
        rfl }
  exact rays_finite_of_reading f (kron_right_injective hQ) Φ
    (fun M hM => by
      obtain ⟨g, hg, h⟩ := inter M hM
      exact ⟨g, hg, h.kron_eq right⟩) finite

end WordOpening

end SymPlGH.Evaluation.Frames
