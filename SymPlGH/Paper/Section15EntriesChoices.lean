module

public import SymPlGH.Paper.Section15EntriesJoin
public import SymPlGH.Paper.Section15EntriesChangeOfBasis
public import SymPlGH.Evaluation.Odd.Phase.PhaseSolveCorrect

@[expose] public section

attribute [local simp] Function.swap

/-!
# The choices do not enter the result (the proof of Lemma 15.24)

The procedure chooses an order of the products and a basis of a kernel at every join. We show that the numbers
`τ_α` of the system (15.system), and the value returned by the program of Step 4, do not depend on these choices.

*At a join.* The range of the corner projection `𝔇`, the projection and the projected candidates `𝔇 p` are defined
without the choices:
* `projected_eq_of_kernelBasis`: for **every** basis `K` of the solutions of the compressed tests (not only the
  kernel vectors that the procedure computes), `BK (K^* G K)⁻¹ K^* g = 𝔇 p`; in particular the result is the same for
  `K` and `K S` with `S` invertible.
* `projected_eq_of_reorder`: the procedure run on the candidates in another order returns the same projected
  candidates, `𝔇 p` for each `p`.

So the choices decide only which basis of the range is kept. Everything computed from a kept basis is a vector of
the range or an operator on it, written in that basis: a coordinate map, linear and injective.

*The system.* Let `X` be the space of the operators (the compressed corner acting on the range of `𝔇`), `A_j`, `M_α`,
`P₀`, `Q₀` operators, and `Φ : X → K^E` the coordinates in a kept basis.
* `coords_system_iff`: the first equation of (15.system) in the coordinates `Φ` holds iff it holds between the
  operators.
* `system_choice_free`: **the solutions `(σ, τ)` of (15.system) are the same for any two coordinate maps**.
* `tau_choice_free`: under the uniqueness of Step 4, **the numbers `τ_α` of any solution in one kept basis are those
  of any solution in another**.
* `phaseSolveProgram_choice_free`, `phaseSolveProgram_eq_of_coords`: **the program of Step 4 returns
  `∑_α conj(c_α) w_α` on the tables in every kept basis**, the hypotheses being stated once, between operators.
* `basisCoords`, `basisCoords_injective`, `phaseSolveProgram_eq_of_bases`: the coordinates of an operator in a basis
  of the range, and the same statement for two bases.

Paper: Lemma 15.24, Step 2, the step *The choices do not enter the result*, and Step 4.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix
open scoped BigOperators

/-! ## The choices at a join -/

section Join

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.RecordDatum SymPlGH.Evaluation.Odd.Record.JoinAlg
  SymPlGH.Evaluation.Odd.Record.JoinCore
open SymPlGH.Evaluation.Odd.Record.PhaseComp
open SymPlGH.Evaluation.Odd.Record.VerificationData (selFam kerFam span_selFam linearIndependent_selFam
  classThreeCycles)
open SymPlGH.Evaluation.Odd.Record.VerShared (classAverageOp permOp opCoords chainOn blockAverageOp
  rightLinVec_chainOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- The combinations `g_k = ∑_j K_{kj} B_j` of the flagged candidates with linearly independent coefficient vectors
are linearly independent. -/
theorem linearIndependent_comb_selFam {m : Type} [Fintype m] [DecidableEq m] {n r : ℕ}
    (c : Fin n → Matrix m (R.Reg × Unit) L.K) (K : Fin r → Fin (sel₁ (blocksOf R c 1)).length → L.K)
    (hK : LinearIndependent L.K K) : LinearIndependent L.K fun k => ∑ j, K k j • selFam c j := by
  rw [Fintype.linearIndependent_iff]
  intro x hz
  have hz' : ∑ j, (∑ l, x l * K l j) • selFam c j = 0 := by
    rw [← hz]
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hcoef := (Fintype.linearIndependent_iff.mp (linearIndependent_selFam c)) _ hz'
  have hk : ∑ l, x l • K l = 0 := by
    funext j
    simpa [Finset.sum_apply] using hcoef j
  exact Fintype.linearIndependent_iff.mp hK x hk

/-- **The projected candidates do not depend on the basis of the kernel**: for every linearly independent family
`K` of solutions of the compressed tests on the flagged candidates that spans all their solutions, with
`g_k = ∑_j K_{kj} B_j`, `Γ = K^* G K` the Gram matrix of `g` and `(K^* g)_k = ⟨g_k, p⟩`, the vector
`∑_k (Γ⁻¹ K^* g)_k g_k` is `𝔇 p`, for every candidate `p = c α`. -/
theorem projected_eq_of_kernelBasis (hA : A.Laws) (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f)
    (hF₁s : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂s : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = chainOn A₁ B₁ f₁ f₂)
    (hcs : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂, chainOn A₁ B₁ f₁ f₂ ∈ Submodule.span L.K (Set.range c))
    {r : ℕ} (K : Fin r → Fin (sel₁ (blocksOf R c 1)).length → L.K) (hKli : LinearIndependent L.K K)
    (hKsol : ∀ k, C.NodeTests (A₁ ++ B₁) cls (selFam c) (K k))
    (hKspan : ∀ x, C.NodeTests (A₁ ++ B₁) cls (selFam c) x → x ∈ Submodule.span L.K (Set.range K)) (α : Fin n) :
    ∑ k, ((gramMat R fun k => ∑ j, K k j • selFam c j)⁻¹ *ᵥ
        fun k => trForm R (∑ j, K k j • selFam c j) (c α)) k • ∑ j, K k j • selFam c j =
      stateMat (A₁ ++ B₁) D * c α := by
  have hcRL : ∀ j, R.RightLinVec laws (c j) := fun j => by
    obtain ⟨f₁, h₁, f₂, h₂, e⟩ := hc j
    rw [e]
    exact rightLinVec_chainOn A₁ B₁ (hF₁ f₁ h₁).1 (hF₂ f₂ h₂).1
  have hadj : R.adj (stateMat (A₁ ++ B₁) D) = stateMat (A₁ ++ B₁) D := stateMat_corner_adj hAL cls hcls D hD
  obtain ⟨hgfix, hgspan⟩ := node_family hA hAL A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ hF₁s hF₂s
    (selFam c) (fun j => hc _) (fun f₁ h₁ f₂ h₂ => by rw [span_selFam (laws := laws) c]; exact hcs f₁ h₁ f₂ h₂)
    K hKsol hKspan
  set g : Fin r → _ := fun k => ∑ j, K k j • selFam c j with hg
  have hunit : IsUnit (gramMat R g).det := isUnit_gramMat laws g (linearIndependent_comb_selFam c K hKli)
  refine eq_proj_of_gram laws (stateMat (A₁ ++ B₁) D) hadj g (fun k => (hgfix k).2) (c α) (hgspan _ (hcRL α)) _ ?_
  intro i
  have h := congrFun (show gramMat R g *ᵥ ((gramMat R g)⁻¹ *ᵥ fun k => trForm R (g k) (c α)) =
      fun k => trForm R (g k) (c α) by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]) i
  simpa [Matrix.mulVec, dotProduct, gramMat] using h

/-- **The projected candidates do not depend on the order of the candidates**: the computation of the join run on the
candidates `c ∘ σ`, in another order, returns at `α` the projected candidate `𝔇 (c (σ α))`, the one that the
computation in the first order returns at `σ α`. -/
theorem projected_eq_of_reorder (hA : A.Laws) (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f)
    (hF₁s : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂s : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = chainOn A₁ B₁ f₁ f₂)
    (hcs : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂, chainOn A₁ B₁ f₁ f₂ ∈ Submodule.span L.K (Set.range c)) {q : ℕ}
    (W : Fin q → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) → ∃ r, stateMat (A₁ ++ B₁) S = W r)
    (hW2 : ∀ r, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧ stateMat (A₁ ++ B₁) S = W r)
    (σ : Equiv.Perm (Fin n)) (α : Fin n) :
    ∑ j, coef R.conj (blocksOf R (c ∘ σ) 1) (fun r => blocksOf R (c ∘ σ) (W r)) α j • selFam (c ∘ σ) j =
      ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) (σ α) j • selFam c j := by
  have hspan : Submodule.span L.K (Set.range (c ∘ σ)) = Submodule.span L.K (Set.range c) := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have h1 := (join_projected hA hAL A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ hF₁s hF₂s (c ∘ σ)
    (fun j => hc (σ j)) (fun f₁ h₁ f₂ h₂ => by rw [hspan]; exact hcs f₁ h₁ f₂ h₂) W hW1 hW2).1 α
  have h2 := (join_projected hA hAL A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ hF₁s hF₂s c hc hcs W hW1
    hW2).1 (σ α)
  rw [← h1, ← h2]
  rfl

end Join

/-! ## The system of Step 4 in a kept basis -/

section System

open SymPlGH.Statement SymPlGH.Evaluation.Odd.Phase.Solve

variable {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K)
variable {X : Type} [AddCommMonoid X] [Module P.K X]

/-- **The first equation of (15.system) in coordinates**: for a linear injective coordinate map `Φ`,
`∑_j Φ(A_j) z_j = ∑_α t_α Φ(M_α)` entry by entry iff `∑_j z_j A_j = ∑_α t_α M_α` between the operators. -/
theorem coords_system_iff {E J n : ℕ} (Φ : X →ₗ[P.K] (Fin E → P.K)) (hΦ : Function.Injective Φ)
    (A : Fin J → X) (M : Fin n → X) (z : Fin J → P.K) (t : Fin n → P.K) :
    (∀ e, ∑ j, Φ (A j) e * z j = ∑ β, t β * Φ (M β) e) ↔ ∑ j, z j • A j = ∑ β, t β • M β := by
  rw [← hΦ.eq_iff, funext_iff]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact forall_congr' fun e => by
    rw [show ∑ j, Φ (A j) e * z j = ∑ j, z j * Φ (A j) e from Finset.sum_congr rfl fun _ _ => mul_comm _ _]

/-- **A vector equation in coordinates**: `∑_j Φ(A_j) z_j = Φ(Y)` entry by entry iff `∑_j z_j A_j = Y`. -/
theorem coords_vec_iff {E J : ℕ} (Φ : X →ₗ[P.K] (Fin E → P.K)) (hΦ : Function.Injective Φ)
    (A : Fin J → X) (Y : X) (z : Fin J → P.K) :
    (∀ e, ∑ j, Φ (A j) e * z j = Φ Y e) ↔ ∑ j, z j • A j = Y := by
  rw [← hΦ.eq_iff, funext_iff]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact forall_congr' fun e => by
    rw [show ∑ j, Φ (A j) e * z j = ∑ j, z j * Φ (A j) e from Finset.sum_congr rfl fun _ _ => mul_comm _ _]

/-- The system (15.system) for the unknowns `(σ, τ)`, written in the coordinates `Φ`: the first equation entry by
entry, the second with the checking entries `B_j` and the known entry `r`. -/
def CoordSystem {E J n : ℕ} (Φ : X →ₗ[P.K] (Fin E → P.K)) (A : Fin J → X) (M : Fin n → X) (B : Fin J → P.K)
    (r : P.K) (z : Fin J → P.K) (t : Fin n → P.K) : Prop :=
  (∀ e, ∑ j, Φ (A j) e * z j = ∑ β, t β * Φ (M β) e) ∧ ∑ j, B j * z j = r

/-- **The solutions of (15.system) do not depend on the kept basis**: for any two linear injective coordinate maps
`Φ`, `Φ'` (the coordinates of the operators in two kept bases), the system has the same solutions `(σ, τ)`. -/
theorem system_choice_free {E E' J n : ℕ} (Φ : X →ₗ[P.K] (Fin E → P.K)) (hΦ : Function.Injective Φ)
    (Φ' : X →ₗ[P.K] (Fin E' → P.K)) (hΦ' : Function.Injective Φ') (A : Fin J → X) (M : Fin n → X)
    (B : Fin J → P.K) (r : P.K) (z : Fin J → P.K) (t : Fin n → P.K) :
    CoordSystem P Φ A M B r z t ↔ CoordSystem P Φ' A M B r z t := by
  unfold CoordSystem
  rw [coords_system_iff P Φ hΦ, coords_system_iff P Φ' hΦ']

/-- **The numbers `τ_α` do not depend on the choices**: if every solution of (15.system) in the coordinates `Φ` has
`τ = c`, then so has every solution in any other coordinates `Φ'`; in particular any two solutions, in two kept bases,
have the same numbers `τ_α`. -/
theorem tau_choice_free {E E' J n : ℕ} (Φ : X →ₗ[P.K] (Fin E → P.K)) (hΦ : Function.Injective Φ)
    (Φ' : X →ₗ[P.K] (Fin E' → P.K)) (hΦ' : Function.Injective Φ') (A : Fin J → X) (M : Fin n → X)
    (B : Fin J → P.K) (r : P.K) (c : Fin n → P.K)
    (huniq : ∀ z t, CoordSystem P Φ A M B r z t → t = c) :
    (∀ z t, CoordSystem P Φ' A M B r z t → t = c) ∧
      ∀ z t z' t', CoordSystem P Φ A M B r z t → CoordSystem P Φ' A M B r z' t' → t = t' := by
  refine ⟨fun z t h => huniq z t ((system_choice_free P Φ hΦ Φ' hΦ' A M B r z t).mpr h), ?_⟩
  intro z t z' t' h h'
  rw [huniq z t h, huniq z' t' ((system_choice_free P Φ hΦ Φ' hΦ' A M B r z' t').mpr h')]

/-- **The program of Step 4 in any kept basis**: let the operators `A_j` (the actions of the list), `M_α` (the
operators `1_α M₀`), `P₀`, `Q₀` and the checking entries satisfy the hypotheses of Step 4 between operators (the
transfer of relations, the densities, the element `Z`, the uniqueness of `τ`, and the zero cases). Then for every
linear injective coordinate map `Φ` the program of Step 4 on the tables in the coordinates `Φ` returns
`∑_α conj(c_α) w_α`. -/
theorem phaseSolveProgram_choice_free {E J a' : ℕ} (Φ : X →ₗ[P.K] (Fin E → P.K)) (hΦ : Function.Injective Φ)
    (A : Fin J → X) (M : Fin (a' + 1) → X) (P0 Q0 : X) (Bxx Byy Bxy : Fin J → P.K) (ψP ψQ ov : P.K)
    (w c : Fin (a' + 1) → P.K) (μP μQ : P.K) (hψP : ψP ≠ 0) (hψQ : ψQ ≠ 0)
    (htransfer : ∀ q : Fin J → P.K, ∑ j, q j • A j = 0 → ∑ j, Bxx j * q j = 0 ∧ ∑ j, Byy j * q j = 0)
    (hP : ∃ p : Fin J → P.K, ∑ j, p j • A j = P0 ∧ ∑ j, Bxx j * p j = μP * (ψP * conj ψP))
    (hQ : ∃ q : Fin J → P.K, ∑ j, q j • A j = Q0 ∧ ∑ j, Byy j * q j = μQ * (ψQ * conj ψQ))
    (hZ : μP ≠ 0 → μQ ≠ 0 → ov ≠ 0 → ∃ z : Fin J → P.K, ∑ j, z j • A j = ∑ β, c β • M β ∧
      ∑ j, Bxy j * z j = μP * μQ * ψP * conj ov * conj ψQ)
    (hU : μP ≠ 0 → μQ ≠ 0 → ov ≠ 0 → ∀ (z : Fin J → P.K) (t : Fin (a' + 1) → P.K),
      ∑ j, z j • A j = ∑ β, t β • M β → ∑ j, Bxy j * z j = μP * μQ * ψP * conj ov * conj ψQ → t = c)
    (h0 : ov = 0 → c = 0) (hμ0 : μP = 0 ∨ μQ = 0 → c = 0) :
    (phaseSolveProgram P conj a' w).run
        (tablesOf P (fun j => Φ (A j)) (fun β => Φ (M β)) (Φ P0) (Φ Q0) Bxx Byy Bxy ψP ψQ ov) =
      ∑ α, conj (c α) * w α := by
  have h0' : ∀ (z : Fin J → P.K), (∀ e, ∑ j, Φ (A j) e * z j = 0) ↔ ∑ j, z j • A j = 0 := by
    intro z
    rw [← coords_vec_iff P Φ hΦ A 0 z, map_zero]
    rfl
  refine phaseSolveProgram_exact P conj (fun j => Φ (A j)) (fun β => Φ (M β)) (Φ P0) (Φ Q0) Bxx Byy Bxy ψP ψQ ov
    w c μP μQ hψP hψQ (fun q hq => htransfer q ((h0' q).mp hq)) ?_ ?_ ?_ ?_ h0 hμ0
  · obtain ⟨p, hp, hpB⟩ := hP
    exact ⟨p, (coords_vec_iff P Φ hΦ A P0 p).mpr hp, hpB⟩
  · obtain ⟨q, hq, hqB⟩ := hQ
    exact ⟨q, (coords_vec_iff P Φ hΦ A Q0 q).mpr hq, hqB⟩
  · intro h1 h2 h3
    obtain ⟨z, hz, hzB⟩ := hZ h1 h2 h3
    exact ⟨z, (coords_system_iff P Φ hΦ A M z c).mpr hz, hzB⟩
  · intro h1 h2 h3 z t hz hzB
    exact hU h1 h2 h3 z t ((coords_system_iff P Φ hΦ A M z t).mp hz) hzB

/-- **The result of Step 4 is the same in any two kept bases**: under the hypotheses of Step 4 between operators,
the program returns the same value on the tables in the coordinates `Φ` and in the coordinates `Φ'`. -/
theorem phaseSolveProgram_eq_of_coords {E E' J a' : ℕ} (Φ : X →ₗ[P.K] (Fin E → P.K)) (hΦ : Function.Injective Φ)
    (Φ' : X →ₗ[P.K] (Fin E' → P.K)) (hΦ' : Function.Injective Φ')
    (A : Fin J → X) (M : Fin (a' + 1) → X) (P0 Q0 : X) (Bxx Byy Bxy : Fin J → P.K) (ψP ψQ ov : P.K)
    (w c : Fin (a' + 1) → P.K) (μP μQ : P.K) (hψP : ψP ≠ 0) (hψQ : ψQ ≠ 0)
    (htransfer : ∀ q : Fin J → P.K, ∑ j, q j • A j = 0 → ∑ j, Bxx j * q j = 0 ∧ ∑ j, Byy j * q j = 0)
    (hP : ∃ p : Fin J → P.K, ∑ j, p j • A j = P0 ∧ ∑ j, Bxx j * p j = μP * (ψP * conj ψP))
    (hQ : ∃ q : Fin J → P.K, ∑ j, q j • A j = Q0 ∧ ∑ j, Byy j * q j = μQ * (ψQ * conj ψQ))
    (hZ : μP ≠ 0 → μQ ≠ 0 → ov ≠ 0 → ∃ z : Fin J → P.K, ∑ j, z j • A j = ∑ β, c β • M β ∧
      ∑ j, Bxy j * z j = μP * μQ * ψP * conj ov * conj ψQ)
    (hU : μP ≠ 0 → μQ ≠ 0 → ov ≠ 0 → ∀ (z : Fin J → P.K) (t : Fin (a' + 1) → P.K),
      ∑ j, z j • A j = ∑ β, t β • M β → ∑ j, Bxy j * z j = μP * μQ * ψP * conj ov * conj ψQ → t = c)
    (h0 : ov = 0 → c = 0) (hμ0 : μP = 0 ∨ μQ = 0 → c = 0) :
    (phaseSolveProgram P conj a' w).run
        (tablesOf P (fun j => Φ (A j)) (fun β => Φ (M β)) (Φ P0) (Φ Q0) Bxx Byy Bxy ψP ψQ ov) =
      (phaseSolveProgram P conj a' w).run
        (tablesOf P (fun j => Φ' (A j)) (fun β => Φ' (M β)) (Φ' P0) (Φ' Q0) Bxx Byy Bxy ψP ψQ ov) := by
  rw [phaseSolveProgram_choice_free P conj Φ hΦ A M P0 Q0 Bxx Byy Bxy ψP ψQ ov w c μP μQ hψP hψQ htransfer hP hQ hZ
      hU h0 hμ0,
    phaseSolveProgram_choice_free P conj Φ' hΦ' A M P0 Q0 Bxx Byy Bxy ψP ψQ ov w c μP μQ hψP hψQ htransfer hP hQ hZ
      hU h0 hμ0]

/-! ## Coordinates in a basis of the range -/

variable {Y : Type} [AddCommGroup Y] [Module P.K Y] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix entries of an operator in a basis `b`, numbered by an enumeration `e` of the pairs of basis indices, as a
linear equivalence. -/
def basisCoordsEquiv (b : Module.Basis ι P.K Y) {E : ℕ} (e : ι × ι ≃ Fin E) :
    Module.End P.K Y ≃ₗ[P.K] (Fin E → P.K) :=
  (LinearMap.toMatrix b b).trans ((LinearEquiv.curry P.K P.K ι ι).symm.trans
    (LinearEquiv.funCongrLeft P.K P.K e.symm))

/-- **The coordinates of an operator on the range in a kept basis** `b`: the entries of its matrix in `b`, numbered
by an enumeration `e` of the pairs of basis indices. -/
def basisCoords (b : Module.Basis ι P.K Y) {E : ℕ} (e : ι × ι ≃ Fin E) : Module.End P.K Y →ₗ[P.K] (Fin E → P.K) :=
  (basisCoordsEquiv P b e).toLinearMap

/-- The coordinates in a basis determine the operator. -/
theorem basisCoords_injective (b : Module.Basis ι P.K Y) {E : ℕ} (e : ι × ι ≃ Fin E) :
    Function.Injective (basisCoords P b e) :=
  (basisCoordsEquiv P b e).injective

/-- **The result of Step 4 is the same in any two bases of the range**: for two bases `b`, `b'` of the range (the
kept bases of two runs of the procedure with other choices), the program of Step 4 returns the same value on the
tables of the operators in the two bases. -/
theorem phaseSolveProgram_eq_of_bases {ι' : Type} [Fintype ι'] [DecidableEq ι'] (b : Module.Basis ι P.K Y)
    (b' : Module.Basis ι' P.K Y) {E E' J a' : ℕ} (e : ι × ι ≃ Fin E) (e' : ι' × ι' ≃ Fin E')
    (A : Fin J → Module.End P.K Y) (M : Fin (a' + 1) → Module.End P.K Y) (P0 Q0 : Module.End P.K Y)
    (Bxx Byy Bxy : Fin J → P.K) (ψP ψQ ov : P.K)
    (w c : Fin (a' + 1) → P.K) (μP μQ : P.K) (hψP : ψP ≠ 0) (hψQ : ψQ ≠ 0)
    (htransfer : ∀ q : Fin J → P.K, ∑ j, q j • A j = 0 → ∑ j, Bxx j * q j = 0 ∧ ∑ j, Byy j * q j = 0)
    (hP : ∃ p : Fin J → P.K, ∑ j, p j • A j = P0 ∧ ∑ j, Bxx j * p j = μP * (ψP * conj ψP))
    (hQ : ∃ q : Fin J → P.K, ∑ j, q j • A j = Q0 ∧ ∑ j, Byy j * q j = μQ * (ψQ * conj ψQ))
    (hZ : μP ≠ 0 → μQ ≠ 0 → ov ≠ 0 → ∃ z : Fin J → P.K, ∑ j, z j • A j = ∑ β, c β • M β ∧
      ∑ j, Bxy j * z j = μP * μQ * ψP * conj ov * conj ψQ)
    (hU : μP ≠ 0 → μQ ≠ 0 → ov ≠ 0 → ∀ (z : Fin J → P.K) (t : Fin (a' + 1) → P.K),
      ∑ j, z j • A j = ∑ β, t β • M β → ∑ j, Bxy j * z j = μP * μQ * ψP * conj ov * conj ψQ → t = c)
    (h0 : ov = 0 → c = 0) (hμ0 : μP = 0 ∨ μQ = 0 → c = 0) :
    (phaseSolveProgram P conj a' w).run
        (tablesOf P (fun j => basisCoords P b e (A j)) (fun β => basisCoords P b e (M β)) (basisCoords P b e P0)
          (basisCoords P b e Q0) Bxx Byy Bxy ψP ψQ ov) =
      (phaseSolveProgram P conj a' w).run
        (tablesOf P (fun j => basisCoords P b' e' (A j)) (fun β => basisCoords P b' e' (M β))
          (basisCoords P b' e' P0) (basisCoords P b' e' Q0) Bxx Byy Bxy ψP ψQ ov) :=
  phaseSolveProgram_eq_of_coords P conj (basisCoords P b e) (basisCoords_injective P b e) (basisCoords P b' e')
    (basisCoords_injective P b' e') A M P0 Q0 Bxx Byy Bxy ψP ψQ ov w c μP μQ hψP hψQ htransfer hP hQ hZ hU h0 hμ0

end System

end SymPlGH.Paper.Section15
