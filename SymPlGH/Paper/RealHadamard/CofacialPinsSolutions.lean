module

public import SymPlGH.Paper.RealHadamard.CofacialPinsDegree
public import SymPlGH.Paper.RealHadamard.CofacialPinsGauss

@[expose] public section

noncomputable section

/-!
# The affine solution space and the phase of the twist

After the twin bits and the free `i, j` are summed (Theorem 49.1),
a labelling `ℓ : V → 𝔽₂²` (the `x` bits on the left, the `y` bits on the right)
contributes when it takes the prescribed values at the pins and satisfies the
neighbour equation at every free vertex. These labellings form the affine space
`s₀ + W`, where the direction space `W` consists of labellings vanishing at the
pins and satisfying the neighbour equation at every free vertex. The phase is
the quartic phase plus the linear terms `κᵢ · ∑_{neighbours} ℓ` of the pinned
`i, j`. With the pins on one face its third differences vanish.
-/

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement

variable {V E : Type} [Fintype E] [DecidableEq V]

section Linear

variable (G : MultiGraph V E)

theorem neighbourSum_add (ℓ ℓ' : V → ZMod 2 × ZMod 2) (v : V) :
    neighbourSum G (ℓ + ℓ') v = neighbourSum G ℓ v + neighbourSum G ℓ' v := by
  unfold neighbourSum
  have h1 : ∀ e, (if G.src e = v then (ℓ + ℓ') (G.dst e) else 0) =
      (if G.src e = v then ℓ (G.dst e) else 0) + (if G.src e = v then ℓ' (G.dst e) else 0) :=
    fun e => by split_ifs <;> simp
  have h2 : ∀ e, (if G.dst e = v then (ℓ + ℓ') (G.src e) else 0) =
      (if G.dst e = v then ℓ (G.src e) else 0) + (if G.dst e = v then ℓ' (G.src e) else 0) :=
    fun e => by split_ifs <;> simp
  simp only [h1, h2, Finset.sum_add_distrib]
  abel

theorem neighbourSum_zero (v : V) : neighbourSum G 0 v = 0 := by
  simp [neighbourSum]

theorem neighbourSum_smul (c : ZMod 2) (ℓ : V → ZMod 2 × ZMod 2) (v : V) :
    neighbourSum G (c • ℓ) v = c • neighbourSum G ℓ v := by
  unfold neighbourSum
  simp only [Pi.smul_apply, smul_add, Finset.smul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> split_ifs <;> simp

theorem neighbourSum_sub (ℓ ℓ' : V → ZMod 2 × ZMod 2) (v : V) :
    neighbourSum G (ℓ - ℓ') v = neighbourSum G ℓ v - neighbourSum G ℓ' v := by
  have h := neighbourSum_add G (ℓ - ℓ') ℓ' v
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

end Linear

/-- The direction space: labellings vanishing at the pins and satisfying the
neighbour equation at every free vertex. -/
def directionSpace (G : MultiGraph V E) (P : Finset V) :
    Submodule (ZMod 2) (V → ZMod 2 × ZMod 2) where
  carrier := {d | (∀ v ∈ P, d v = 0) ∧ ∀ v ∉ P, neighbourSum G d v = 0}
  add_mem' {d d'} hd hd' :=
    ⟨fun v hv => by simp [hd.1 v hv, hd'.1 v hv],
      fun v hv => by rw [neighbourSum_add, hd.2 v hv, hd'.2 v hv, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun v _ => neighbourSum_zero G v⟩
  smul_mem' c d hd :=
    ⟨fun v hv => by simp [hd.1 v hv],
      fun v hv => by rw [neighbourSum_smul, hd.2 v hv, smul_zero]⟩

/-- The solution set: labellings with the prescribed values `κ` at the pins that
satisfy the neighbour equation at every free vertex. -/
def solutionSet (G : MultiGraph V E) (P : Finset V) (κ : V → ZMod 2 × ZMod 2) :
    Set (V → ZMod 2 × ZMod 2) :=
  {ℓ | (∀ v ∈ P, ℓ v = κ v) ∧ ∀ v ∉ P, neighbourSum G ℓ v = 0}

theorem mem_solutionSet_iff {G : MultiGraph V E} {P : Finset V} {κ : V → ZMod 2 × ZMod 2}
    {s₀ : V → ZMod 2 × ZMod 2} (hs₀ : s₀ ∈ solutionSet G P κ) (ℓ : V → ZMod 2 × ZMod 2) :
    ℓ ∈ solutionSet G P κ ↔ ℓ - s₀ ∈ directionSpace G P := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · simp [h1 v hv, hs₀.1 v hv]
    · rw [neighbourSum_sub, h2 v hv, hs₀.2 v hv, sub_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have := h1 v hv
      rw [Pi.sub_apply, sub_eq_zero] at this
      rw [this, hs₀.1 v hv]
    · have := h2 v hv
      rw [neighbourSum_sub, hs₀.2 v hv, sub_zero] at this
      exact this

/-- The dot product on `𝔽₂²`. -/
def dot (a b : ZMod 2 × ZMod 2) : ZMod 2 := a.1 * b.1 + a.2 * b.2

/-- The linear terms of the pinned `i, j`: `∑_{p ∈ P} κ_p · (∑_{neighbours} ℓ)`. -/
def pinLinear (G : MultiGraph V E) (P : Finset V) (κ : V → ZMod 2 × ZMod 2) :
    (V → ZMod 2 × ZMod 2) →+ ZMod 2 where
  toFun ℓ := ∑ v ∈ P, dot (κ v) (neighbourSum G ℓ v)
  map_zero' := by simp [neighbourSum_zero, dot]
  map_add' ℓ ℓ' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [neighbourSum_add]
    simp only [dot, Prod.fst_add, Prod.snd_add]
    ring

/-- The phase of a labelling: the quartic phase plus the linear terms of the
pins. -/
def pinPhase (G : MultiGraph V E) (P : Finset V) (κ : V → ZMod 2 × ZMod 2)
    (ℓ : V → ZMod 2 × ZMod 2) : ZMod 2 :=
  quarticPhase G ℓ + pinLinear G P κ ℓ

theorem thirdDifferences_additive {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    (f : M →+ ZMod 2) (s₀ : M) (W : Submodule (ZMod 2) M) :
    ThirdDifferencesVanish f s₀ W := by
  intro x _ y _ z _
  simp only [sum_zmod_two, zero_smul, one_smul, map_add, map_zero, add_zero]
  generalize f s₀ = A
  generalize f x = B
  generalize f y = C
  generalize f z = D
  revert A B C D; decide

theorem thirdDifferences_add {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    {φ ψ : M → ZMod 2} {s₀ : M} {W : Submodule (ZMod 2) M}
    (hφ : ThirdDifferencesVanish φ s₀ W) (hψ : ThirdDifferencesVanish ψ s₀ W) :
    ThirdDifferencesVanish (fun x => φ x + ψ x) s₀ W := by
  intro x hx y hy z hz
  simp only [Finset.sum_add_distrib]
  rw [hφ x hx y hy z hz, hψ x hx y hy z hz, add_zero]

/-- **Degree two with cofacial pins.** If the pins of a plane bipartite multigraph
lie on one face, the phase has vanishing third differences on the solution
space. -/
theorem thirdDifferences_pinPhase [Fintype V] {G : MultiGraph V E}
    {P : Finset V} (hplane : (apexGraph G P).IsPlane) {side : V → Bool}
    (hside : G.ProperSide side) (κx κk : V → ZMod 2 × ZMod 2) {s₀ : V → ZMod 2 × ZMod 2}
    (hs₀ : s₀ ∈ solutionSet G P κx) :
    ThirdDifferencesVanish (pinPhase G P κk) s₀ (directionSpace G P) := by
  refine thirdDifferences_add ?_ (thirdDifferences_additive (pinLinear G P κk) s₀ _)
  intro x hx y hy z hz
  have h := cubeSum_quarticPhase_eq_zero hplane hside s₀ hs₀.2 ![x, y, z]
    (fun j => by fin_cases j; exacts [hx.2, hy.2, hz.2])
    (fun j => by fin_cases j; exacts [hx.1, hy.1, hz.1])
  simpa using h

end SymPlGH.Paper.RealHadamard
