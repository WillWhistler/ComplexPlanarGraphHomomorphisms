module

public import SymPlGH.Hardness.Sorted.PolynomialsOneEdge
public import SymPlGH.Hardness.Sorted.CyclesNet
public import SymPlGH.Bridge.RotationContourEulerSystem

/-!
# Plane networks, cut binaries and the one-edge form at every link

Theorem 27.6 for the networks of Lemma 27.9.

* `Net.graph`, `PlaneNet`: the incidence multigraph of a network (links
  from their source, a constraint or a variable, to their target
  variable) with a rotation system of Euler measure zero whose rotation at
  each constraint is its leg order.
* `Net.cutWalsh`: the Walsh-domain table obtained by cutting the link `a`
  at its two ends (label `α` at the source end, `β` at the target end),
  the other link parameters evaluated at `s`. Its diagonal is the
  coefficient of the monomial of `α` in `Z`.
* `CutBinaries C`: in every plane network over members of the plane class
  `C`, every cut table pairing nontrivially with a Walsh kernel is a tied
  product diagonal (absorption, Section 27). This is the input from
  the plane side.
* `Net.restrictAt_Z`: the restriction of `Z` to the parameters of `a` is
  the Walsh pairing of the cut table.
* `Net.oneEdgeForm`: the one-edge form Lemma 27.7 at every link.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open MvPolynomial PlanarHom.Boolean SymPlGH.IsingProbes SymPlGH.TwoSorted
open SymPlGH.Hardness.Sorted
open scoped BigOperators Classical

variable {e : ℕ} {G : Type}
variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

namespace Net

variable (N : Net Lk Cn V)

/-- The incidence multigraph: each link runs from its source to its target
variable. -/
def graph : PlanarHom.MultiGraph (Cn ⊕ V) Lk := ⟨N.src, fun a => .inr (N.tgt a)⟩

/-- The parity condition with the link `a` cut: its source end carries
`η a`, its target end carries `β`. -/
def VarOKcut (a : Lk) (β : Cube e) (η : Lk → Cube e) : Prop :=
  ∀ (v : V) (i : Fin e), Even (∑ b, ((if N.src b = .inr v then 1 else 0) * (if η b i then 1 else 0) +
    (if N.tgt b = v then 1 else 0) * (if (if b = a then β else η b) i then 1 else 0)))

omit [Fintype Cn] [Fintype V] in
/-- A cut labelling with boundary label `η a` is admissible exactly when `η` is. -/
theorem varOKcut_self_iff (a : Lk) (η : Lk → Cube e) : N.VarOKcut a (η a) η ↔ N.VarOK η := by
  unfold VarOKcut VarOK endCount
  have h (v : V) (i : Fin e) (b : Lk) :
      (if N.src b = .inr v then 1 else 0) * (if η b i then 1 else 0) +
        (if N.tgt b = v then 1 else 0) * (if (if b = a then η a else η b) i then 1 else 0) =
      ((if N.src b = .inr v then 1 else 0) + (if N.tgt b = v then 1 else 0)) *
        (if η b i then 1 else 0) := by
    by_cases hb : b = a
    · subst hb; simp only [ite_true]; ring
    · simp only [hb, ite_false]; ring
  simp_rw [h]

/-- **The cut table** of the link `a` (Walsh domain), the other link
parameters evaluated at `s`. -/
def cutWalsh (group : Fin e → G) (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) (a : Lk)
    (s : Lk × G → ℂ) (α β : Cube e) : ℂ :=
  ∑ η : Lk → Cube e, if η a = α ∧ N.VarOKcut a β η then
    (∏ c, A c (η ∘ N.leg c)) * ∏ b, ∏ i, (if b ≠ a ∧ η b i then s (b, group i) else 1) else 0

end Net

/-- A rotation system of Euler measure zero on the incidence multigraph
whose rotation at a constraint is its leg order (Lemma 27.8, the
connected drawing on the sphere). -/
structure PlaneNet [DecidableEq Lk] (N : Net Lk Cn V) where
  rows : PlanarHom.PlanarityLRRealization.RotationRows N.graph
  plane : (SymPlGH.Bridge.RotationContour.rotationSystem rows).planarEulerMeasure = 0
  legs : ∀ c, rows.row (.inl c) = List.ofFn fun k => (N.leg c k, true)

variable {group : Fin e → G}

/-- **Cut binaries** (Section 27): in every
plane network whose constraints are Walsh transforms of members of `C`,
cutting any link at its two ends, with the other link parameters in the
coefficient field of `C`, leaves a binary which, whenever it pairs
nontrivially with a Walsh kernel `∏_i z_{g_i}^{α_i}`, has a tied product
Walsh diagonal. For the class this is absorption: the cut binary in series
with the tied edge of eigenvalues `z` is a plane binary gadget with
nonzero trace. -/
def CutBinaries (C : PlaneClass group) : Prop :=
  ∀ {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] [DecidableEq Lk]
    (N : Net Lk Cn V) (_ : PlaneNet N) (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ),
    (∀ c, ∃ Q ∈ C.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q) →
    ∀ (a : Lk) (s : Lk × G → ℂ), (∀ v, s v ∈ C.coeff) →
      (∃ z : G → ℂ, walshPairing group (binaryFourier (Matrix.of (N.cutWalsh group A a s))) z ≠ 0) →
        IsTiedProductDiagonal group (Matrix.of (N.cutWalsh group A a s))

namespace Net

variable (N : Net Lk Cn V) [DecidableEq Lk]

omit [DecidableEq Lk] in
/-- Evaluating the monomial of the degree of a labelling gives its coefficient times the parameters
    of its set bits. -/
theorem eval_monomial_deg (y : Lk × G → ℂ) (η : Lk → Cube e) (w : ℂ) :
    eval y (monomial (deg group η) w) = w * ∏ b, ∏ i, (if η b i then y (b, group i) else 1) := by
  rw [eval_monomial, deg, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · simp [Finsupp.prod_single_index]
  · simp

omit [Fintype V] in
/-- The restriction of `Z` to the parameters of the link `a` is the
Walsh pairing of its cut table. -/
theorem restrictAt_Z (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) (a : Lk) (x : Lk × G → ℂ) :
    restrictAt a x (N.Z group A) = ∑ α : Cube e, C (N.cutWalsh group A a x α α) *
      ∏ i, (if α i then X (a, group i) else 1) := by
  apply MvPolynomial.funext
  intro y
  rw [eval_restrictAt, Z, map_sum, map_sum]
  simp_rw [eval_monomial_deg, map_mul, eval_C, map_prod]
  have term (η : Lk → Cube e) :
      ∏ b, ∏ i, (if η b i then (if (b, group i).1 = a then y (b, group i) else x (b, group i))
        else 1) =
      (∏ i, (if η a i then y (a, group i) else 1)) *
        ∏ b, ∏ i, (if b ≠ a ∧ η b i then x (b, group i) else 1) := by
    have per (b : Lk) : ∏ i, (if η b i then (if (b, group i).1 = a then y (b, group i)
        else x (b, group i)) else 1) =
        (if b = a then ∏ i, (if η a i then y (a, group i) else 1) else 1) *
          ∏ i, (if b ≠ a ∧ η b i then x (b, group i) else 1) := by
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb]
    rw [Finset.prod_congr rfl fun b _ => per b, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [term]
  unfold cutWalsh
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_eq_single (η a)]
  · simp only [true_and, N.varOKcut_self_iff, wt]
    have hX : ∏ i, eval y (if η a i then X (a, group i) else 1) =
        ∏ i, (if η a i then y (a, group i) else 1) :=
      Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
    rw [hX]
    split_ifs <;> ring_nf
  · intro β _ hβ
    simp only [show ¬ (η a = β ∧ N.VarOKcut a β η) from fun h => hβ h.1.symm, ite_false]
  · simp

omit [Fintype V] in
/-- The restriction of the network polynomial at a link evaluates to the Walsh pairing of the cut
    binary. -/
theorem eval_restrictAt_Z (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) (a : Lk) (x y : Lk × G → ℂ) :
    eval y (restrictAt a x (N.Z group A)) =
      walshPairing group (binaryFourier (Matrix.of (N.cutWalsh group A a x))) fun g => y (a, g) := by
  rw [restrictAt_Z, walshPairing, binaryFourier_involution, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, eval_C, map_prod]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **One edge** (Lemma 27.7) at every link of a plane network over the
class, from the cut binaries. -/
theorem oneEdgeForm [Fintype G] {C : PlaneClass group} (P : PlaneNet N)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ C.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q)
    (hcut : CutBinaries C) (he : 0 < e) (hZ : N.Z group A ≠ 0) (a : Lk) :
    OneEdgeForm (fiberCount group) (N.Z group A) a := by
  have hinf : (C.coeff : Set ℂ).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ)) Nat.cast_injective
      fun n => natCast_mem C.coeff n
  refine oneEdgeForm_of_pointwise group he _ a hZ _ hinf fun x hxS => ?_
  by_cases hz : ∀ z, walshPairing group (binaryFourier (Matrix.of (N.cutWalsh group A a x))) z = 0
  · refine ⟨0, 0, 0, MvPolynomial.funext fun y => ?_⟩
    rw [eval_restrictAt_Z, hz]
    simp
  · push Not at hz
    obtain ⟨κ, w, hw⟩ := hcut N P A hQ a x hxS hz
    rw [← binaryFourier_involution (Matrix.of (N.cutWalsh group A a x))] at hw
    refine ⟨κ, fun g => w g false, fun g => w g true, MvPolynomial.funext fun y => ?_⟩
    rw [eval_restrictAt_Z, walshPairing_of_tied group hw]
    simp [map_prod]

end Net

end SymPlGH.Hardness.Sorted.Cycles
