module

public import SymPlGH.Evaluation.Ordinary.ProbePasses
public import SymPlGH.Evaluation.Ordinary.ProbeTransportUnitary
public import SymPlGH.Evaluation.Ordinary.CodeChargeCalc
public import SymPlGH.Evaluation.Ordinary.ProbeOrder

@[expose] public section

attribute [local simp] Function.swap

/-!
# Rank-one maps between states of equal transport are passed by the aggregate probe

See Section 17. Let the pair move `vec X ⊗ v` to
`v ⊗ vec (T X)` for every `X` in the aggregate probe `D'` (`ProbeMoves`), with `T` a
Hilbert–Schmidt isometry of `D'` onto itself. Since the crossing of the pair over a word is an
isometry and the pinching is natural for it, `v` is also passed as a costate:
`(v* ⊗ 1) c (vec X ⊗ e_x) = conj v(x) vec (T X)` (`probe_costate`). Hence the rank-one map
`|u⟩⟨v|` between two states moved by the same transport is passed by every projection whose columns
lie in `D'` (`projPasses_ketBra_of_moves`), the aggregate probe `P_zero` included. This is the
exchange step of Lemma 17.16 at the level of matrices.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
  {C : CodeAtoms (Fin n)}

/-- The transport laws on the aggregate probe used by the costate passage: `T` keeps `D'`, has a
right inverse `T'` on `D'`, and keeps the Hilbert–Schmidt inner products of `D'`. -/
structure ProbeIso (C : CodeAtoms (Fin n)) (T : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :
    Prop where
  mem : ∀ X ∈ probeComm C, T X ∈ probeComm C
  surj : ∀ Y ∈ probeComm C, ∃ X ∈ probeComm C, T X = Y
  inner : ∀ X ∈ probeComm C, ∀ Z ∈ probeComm C,
    ∑ a, ∑ b, star (T X a b) * T Z a b = ∑ a, ∑ b, star (X a b) * Z a b

/-- The pinching fixes the vector of a matrix of the aggregate probe. -/
theorem pinch_fix_entries {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z ∈ probeComm C) (m : Fin n × Fin n) :
    ∑ k, pinchChannel C m k * Z k.1 k.2 = Z m.1 m.2 :=
  congrFun (pinch_mulVec_of_mem hZ) m

/-- A vector fixed by the pinching is the vector of a matrix of the aggregate probe. -/
theorem mem_probeComm_of_pinch {F : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ m : Fin n × Fin n, ∑ k, pinchChannel C m k * F k.1 k.2 = F m.1 m.2) : F ∈ probeComm C := by
  have e : F = ∑ a, C.P a * F * C.P a := by
    refine probe_entries_injective ?_
    rw [← pinch_mulVec]
    funext m
    exact (h m).symm
  rw [e]
  exact pinch_mem_probeComm F

variable (D PK) in
/-- The crossing of the pair over a word is an isometry. -/
theorem cpair_isometry' (X : Word Unit) :
    (Matrix.of (cpair D PK X))ᴴ * Matrix.of (cpair D PK X) = 1 :=
  crossing_isometry (codeAlphabet D PK) (codeCross D PK)
    (fun ℓ ℓ' => structuralCross_unitary D ℓ ℓ') pair X

/-- **A state moved by an isometric transport is passed as a costate** (Lemma 17.8): for `Z` in the
aggregate probe, `(v* ⊗ 1) c (vec Z ⊗ e_(x₀)) = conj v(x₀) vec (T Z)`. -/
theorem probe_costate {X : Word Unit}
    (natE : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) (pinchChannel C) X)
    {v : cI D PK X → ℂ} {T : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hv : ProbeMoves (D := D) (PK := PK) C X v T) (hT : ProbeIso C T)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z ∈ probeComm C) (x₀ : cI D PK X) (x' : Fin n × Fin n) :
    ∑ x₁, star (v x₁) * ∑ k : Fin n × Fin n, cpair D PK X (x₁, x') (k, x₀) * Z k.1 k.2 =
      star (v x₀) * T Z x'.1 x'.2 := by
  set F : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ∑ x₁, star (v x₁) *
    ∑ k : Fin n × Fin n, cpair D PK X (x₁, (i, j)) (k, x₀) * Z k.1 k.2 with hF
  set G : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => star (v x₀) * T Z i j with hG
  -- `F` lies in the aggregate probe
  have hFmem : F ∈ probeComm C := by
    refine mem_probeComm_of_pinch fun m => ?_
    have row : ∀ x₁, ∑ k : Fin n × Fin n, pinchChannel C m k *
        ∑ k' : Fin n × Fin n, cpair D PK X (x₁, k) (k', x₀) * Z k'.1 k'.2 =
        ∑ k' : Fin n × Fin n, cpair D PK X (x₁, m) (k', x₀) * Z k'.1 k'.2 := by
      intro x₁
      calc ∑ k : Fin n × Fin n, pinchChannel C m k *
            ∑ k' : Fin n × Fin n, cpair D PK X (x₁, k) (k', x₀) * Z k'.1 k'.2
          = ∑ k' : Fin n × Fin n, (∑ k, cpair D PK X (x₁, k) (k', x₀) * pinchChannel C m k) *
              Z k'.1 k'.2 := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k' : Fin n × Fin n, (∑ x, pinchChannel C x k' * cpair D PK X (x₁, m) (x, x₀)) *
              Z k'.1 k'.2 := by
            refine Finset.sum_congr rfl fun k' _ => congrArg (· * Z k'.1 k'.2) ?_
            have h := natE x₁ m k' x₀
            refine Eq.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _) (h.symm.trans ?_)
            exact Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = ∑ x, cpair D PK X (x₁, m) (x, x₀) * ∑ k', pinchChannel C x k' * Z k'.1 k'.2 := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k' _ => by ring
        _ = _ := Finset.sum_congr rfl fun x _ => by rw [pinch_fix_entries hZ x]
    calc ∑ k, pinchChannel C m k * F k.1 k.2
        = ∑ x₁, star (v x₁) * ∑ k : Fin n × Fin n, pinchChannel C m k *
            ∑ k' : Fin n × Fin n, cpair D PK X (x₁, k) (k', x₀) * Z k'.1 k'.2 := by
          simp only [hF, Matrix.of_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun k' _ => by ring
      _ = F m.1 m.2 := by simp only [row, hF, Matrix.of_apply]
  have hGmem : G ∈ probeComm C := by
    have : G = star (v x₀) • T Z := by ext i j; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (hT.mem Z hZ)
  -- equal inner products against the aggregate probe
  have inner : ∀ Y ∈ probeComm C, ∑ a, ∑ b, star (Y a b) * F a b = ∑ a, ∑ b, star (Y a b) * G a b := by
    intro Y hY
    obtain ⟨Z', hZ', rfl⟩ := hT.surj Y hY
    set cm := Matrix.of (cpair D PK X)
    let α : (Fin n × Fin n) × cI D PK X → ℂ := fun p => Z' p.1.1 p.1.2 * v p.2
    let β : (Fin n × Fin n) × cI D PK X → ℂ := fun p => if p.2 = x₀ then Z p.1.1 p.1.2 else 0
    have hα : ∀ x₁ x', (cm *ᵥ α) (x₁, x') = v x₁ * T Z' x'.1 x'.2 := by
      intro x₁ x'
      rw [← hv Z' hZ' x₁ x']
      simp only [cm, α, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y₀ _ =>
        Finset.sum_congr rfl fun x _ => by ring
    have hβ : ∀ x₁ x', (cm *ᵥ β) (x₁, x') =
        ∑ k : Fin n × Fin n, cpair D PK X (x₁, x') (k, x₀) * Z k.1 k.2 := by
      intro x₁ x'
      simp only [cm, β, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have key := inner_mulVec_of_isometry cm (cpair_isometry' D PK X) α β
    have lhs : ∑ o, star ((cm *ᵥ α) o) * (cm *ᵥ β) o =
        ∑ a, ∑ b, star (T Z' a b) * F a b := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [hα, hβ, hF, Matrix.of_apply, Finset.mul_sum, star_mul']
      exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun k _ => by ring
    have rhs : ∑ p, star (α p) * β p = star (v x₀) * ∑ a, ∑ b, star (Z' a b) * Z a b := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [α, β, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_mul']
      ring
    rw [← lhs, key, rhs, ← hT.inner Z' hZ' Z hZ]
    simp only [hG, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hzero : F - G = 0 := by
    refine entries_eq_zero_of_inner ?_
    have h1 := inner (F - G) (Submodule.sub_mem _ hFmem hGmem)
    have e : ∀ a b, star ((F - G) a b) * (F - G) a b =
        star ((F - G) a b) * F a b - star ((F - G) a b) * G a b := fun a b => by
      rw [Matrix.sub_apply, mul_sub]
    simp only [e, Finset.sum_sub_distrib, h1, sub_self]
  have := congrFun (congrFun (sub_eq_zero.mp hzero) x'.1) x'.2
  simpa [hF, hG] using this

/-- **A rank-one map between two states moved by the same isometric transport is passed by every
projection with columns in the aggregate probe** (Lemma 17.9, the exchanges). -/
theorem projPasses_ketBra_of_moves {E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hE : ∀ q, pairColumn E q ∈ probeComm C) {X Y : Word Unit}
    (natE : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) (pinchChannel C) X)
    {u : cI D PK Y → ℂ} {v : cI D PK X → ℂ} {T : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hu : ProbeMoves (D := D) (PK := PK) C Y u T) (hv : ProbeMoves (D := D) (PK := PK) C X v T)
    (hT : ProbeIso C T) :
    ProjPasses D PK E (Matrix.of fun y x => u y * star (v x)) := by
  intro y x' q x₀
  have h1 := hu (pairColumn E q) (hE q) y x'
  have h2 := probe_costate natE hv hT (hE q) x₀ x'
  calc ∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Y, cpair D PK Y (y, x') (k, y₀) * E k q *
          (u y₀ * star (v x₀))
      = (∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Y, cpair D PK Y (y, x') (k, y₀) *
          pairColumn E q k.1 k.2 * u y₀) * star (v x₀) := by
        simp only [Finset.sum_mul, pairColumn, Matrix.of_apply]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y₀ _ => by ring
    _ = u y * (star (v x₀) * T (pairColumn E q) x'.1 x'.2) := by
        rw [h1]; ring
    _ = u y * ∑ x₁, star (v x₁) * ∑ k : Fin n × Fin n, cpair D PK X (x₁, x') (k, x₀) *
          pairColumn E q k.1 k.2 := by
        rw [h2]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        simp only [Matrix.of_apply, pairColumn]
        ring

section Transport

/-- Probe isometries are closed under composition. -/
theorem ProbeIso.comp {S T : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hS : ProbeIso C S) (hT : ProbeIso C T) : ProbeIso C (S ∘ T) where
  mem X hX := hS.mem _ (hT.mem X hX)
  surj Y hY := by
    obtain ⟨Y₁, hY₁, rfl⟩ := hS.surj Y hY
    obtain ⟨X, hX, rfl⟩ := hT.surj Y₁ hY₁
    exact ⟨X, hX, rfl⟩
  inner X hX Z hZ := (hS.inner _ (hT.mem X hX) _ (hT.mem Z hZ)).trans (hT.inner X hX Z hZ)

/-- The identity is a probe isometry. -/
theorem probeIso_id : ProbeIso C id where
  mem _ hX := hX
  surj Y hY := ⟨Y, hY, rfl⟩
  inner _ _ _ _ := rfl

/-- The transport of a unit state with the transport laws is an isometry of the aggregate probe
onto itself. -/
theorem probeIso_of_laws {Y : Type} [Fintype Y] [DecidableEq Y] {c : Y × Fin n → Fin n × Y → ℂ}
    {t : Y → ℂ} (hK : KrausProbeLaws C (cableBlock c t)) (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) :
    ProbeIso C (probeTransport c t) where
  mem _ hX := probeTransport_mem hK transpose hX
  surj Y hY := ⟨probeTransportAdj c t Y, probeTransportAdj_mem hK transpose hY,
    probeTransport_transportAdj hK transpose hY⟩
  inner X _ _ hZ := probeTransport_inner hK transpose X hZ

/-- Probe moves are invariant under equality of the transports. -/
theorem probeMoves_congr {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    {Z : Word Unit} {σ : cI D PK Z → ℂ} {T T' : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (h : ProbeMoves (D := D) (PK := PK) C Z σ T) (e : ∀ X ∈ probeComm C, T X = T' X) :
    ProbeMoves (D := D) (PK := PK) C Z σ T' := by
  intro X hX y x'
  rw [h X hX y x', e X hX]

end Transport

end SymPlGH.Evaluation.Ordinary
