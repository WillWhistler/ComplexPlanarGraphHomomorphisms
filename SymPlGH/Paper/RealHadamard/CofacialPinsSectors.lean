module

public import SymPlGH.Paper.RealHadamard.CofacialPinsFaces
public import SymPlGH.Paper.RealHadamard.CofacialPinsValue

@[expose] public section

noncomputable section

/-!
# Elimination with pins on several faces

Assign every pin to one of finitely many specified faces. The solution space is
cut into sectors by the totals of the neighbour sums over the groups of pins of
one face, shore and prescribed label (Section 49).
Each labelling lies in exactly one sector. On each sector the phase has degree at
most two, so the sum over the sector is computed by pair completion, and the
pinned partition function is the sum of these values over the `4^(number of
groups)` sectors, with the same shore, twin and `4`-per-free-vertex factors as on
one face.
-/

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example
open SymPlGH.Complexity.Structured

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype ι] [DecidableEq ι]

/-- The group keys: a face, a shore and a prescribed label. -/
abbrev GroupKey (ι : Type) := ι × Bool × (ZMod 2 × ZMod 2)

omit [Fintype V] [Fintype ι] in
theorem groupTotal_add (G : MultiGraph V E) (P : Finset V) (f : V → ι) (shore : V → Bool)
    (κx : V → ZMod 2 × ZMod 2) (key : GroupKey ι) (ℓ ℓ' : V → ZMod 2 × ZMod 2) :
    groupTotal G P f shore κx key (ℓ + ℓ') =
      groupTotal G P f shore κx key ℓ + groupTotal G P f shore κx key ℓ' := by
  unfold groupTotal
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => neighbourSum_add G ℓ ℓ' v

omit [Fintype V] [Fintype ι] in
theorem groupTotal_smul (G : MultiGraph V E) (P : Finset V) (f : V → ι) (shore : V → Bool)
    (κx : V → ZMod 2 × ZMod 2) (key : GroupKey ι) (c : ZMod 2) (ℓ : V → ZMod 2 × ZMod 2) :
    groupTotal G P f shore κx key (c • ℓ) = c • groupTotal G P f shore κx key ℓ := by
  unfold groupTotal
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ => neighbourSum_smul G c ℓ v

omit [Fintype V] [Fintype ι] in
theorem groupTotal_sub (G : MultiGraph V E) (P : Finset V) (f : V → ι) (shore : V → Bool)
    (κx : V → ZMod 2 × ZMod 2) (key : GroupKey ι) (ℓ ℓ' : V → ZMod 2 × ZMod 2) :
    groupTotal G P f shore κx key (ℓ - ℓ') =
      groupTotal G P f shore κx key ℓ - groupTotal G P f shore κx key ℓ' := by
  have h := groupTotal_add G P f shore κx key (ℓ - ℓ') ℓ'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The direction space of a sector: directions with zero total at every group. -/
def sectorDirectionSpace (G : MultiGraph V E) (P : Finset V) (f : V → ι) (shore : V → Bool)
    (κx : V → ZMod 2 × ZMod 2) : Submodule (ZMod 2) (V → ZMod 2 × ZMod 2) where
  carrier := {d | d ∈ directionSpace G P ∧ ∀ key, groupTotal G P f shore κx key d = 0}
  add_mem' {d d'} hd hd' := ⟨(directionSpace G P).add_mem hd.1 hd'.1, fun key => by
    rw [groupTotal_add, hd.2 key, hd'.2 key, add_zero]⟩
  zero_mem' := ⟨(directionSpace G P).zero_mem, fun key => by
    simpa using groupTotal_smul G P f shore κx key 0 0⟩
  smul_mem' c d hd := ⟨(directionSpace G P).smul_mem c hd.1, fun key => by
    rw [groupTotal_smul, hd.2 key, smul_zero]⟩

/-- The sector of the solution space with group totals `c`. -/
def sectorSet (G : MultiGraph V E) (P : Finset V) (f : V → ι) (shore : V → Bool)
    (κx : V → ZMod 2 × ZMod 2) (c : GroupKey ι → ZMod 2 × ZMod 2) : Set (V → ZMod 2 × ZMod 2) :=
  {ℓ | ℓ ∈ solutionSet G P κx ∧ ∀ key, groupTotal G P f shore κx key ℓ = c key}

omit [Fintype V] [Fintype ι] in
theorem mem_sectorSet_iff {G : MultiGraph V E} {P : Finset V} {f : V → ι} {shore : V → Bool}
    {κx : V → ZMod 2 × ZMod 2} {c : GroupKey ι → ZMod 2 × ZMod 2} {s₀ : V → ZMod 2 × ZMod 2}
    (hs₀ : s₀ ∈ sectorSet G P f shore κx c) (ℓ : V → ZMod 2 × ZMod 2) :
    ℓ ∈ sectorSet G P f shore κx c ↔ ℓ - s₀ ∈ sectorDirectionSpace G P f shore κx := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(mem_solutionSet_iff hs₀.1 ℓ).mp h1, fun key => ?_⟩
    rw [groupTotal_sub, h2 key, hs₀.2 key, sub_self]
  · rintro ⟨h1, h2⟩
    refine ⟨(mem_solutionSet_iff hs₀.1 ℓ).mpr h1, fun key => ?_⟩
    have := h2 key
    rw [groupTotal_sub, sub_eq_zero, hs₀.2 key] at this
    exact this

/-- The sum of `(-1)` to the phase over one sector. -/
def sectorSum (G : MultiGraph V E) (P : Finset V) (f : V → ι) (shore : V → Bool)
    (κx κk : V → ZMod 2 × ZMod 2) (c : GroupKey ι → ZMod 2 × ZMod 2) : ℤ :=
  ∑ ℓ : V → ZMod 2 × ZMod 2, if ((∀ v ∈ P, ℓ v = κx v) ∧ ∀ v ∉ P, neighbourSum G ℓ v = 0) ∧
    ∀ key, groupTotal G P f shore κx key ℓ = c key then bitSign ℤ (pinPhase G P κk ℓ) else 0

/-- Each labelling lies in exactly one sector. -/
theorem solutionSum_eq_sum_sectorSum (G : MultiGraph V E) (P : Finset V) (f : V → ι)
    (shore : V → Bool) (κx κk : V → ZMod 2 × ZMod 2) :
    solutionSum G P κx κk = ∑ c : GroupKey ι → ZMod 2 × ZMod 2, sectorSum G P f shore κx κk c := by
  unfold solutionSum sectorSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h : ∀ c : GroupKey ι → ZMod 2 × ZMod 2,
      (if ((∀ v ∈ P, ℓ v = κx v) ∧ ∀ v ∉ P, neighbourSum G ℓ v = 0) ∧
        ∀ key, groupTotal G P f shore κx key ℓ = c key then bitSign ℤ (pinPhase G P κk ℓ) else 0) =
      if (fun key => groupTotal G P f shore κx key ℓ) = c then
        (if (∀ v ∈ P, ℓ v = κx v) ∧ ∀ v ∉ P, neighbourSum G ℓ v = 0 then
          bitSign ℤ (pinPhase G P κk ℓ) else 0) else 0 := by
    intro c
    by_cases hc : (fun key => groupTotal G P f shore κx key ℓ) = c
    · rw [ite_eq_left hc]
      have : ∀ key, groupTotal G P f shore κx key ℓ = c key := fun key => congrFun hc key
      simp only [this, implies_true, and_true]
    · rw [ite_eq_right hc, ite_eq_right]
      rintro ⟨-, h2⟩
      exact hc (funext h2)
  simp_rw [h]
  rw [Finset.sum_ite_eq]
  simp

open Classical in
theorem sectorSum_eq_sum_direction {G : MultiGraph V E} {P : Finset V} {f : V → ι}
    {shore : V → Bool} {κx : V → ZMod 2 × ZMod 2} (κk : V → ZMod 2 × ZMod 2)
    {c : GroupKey ι → ZMod 2 × ZMod 2} {s₀ : V → ZMod 2 × ZMod 2}
    (hs₀ : s₀ ∈ sectorSet G P f shore κx c) :
    sectorSum G P f shore κx κk c =
      ∑ d : sectorDirectionSpace G P f shore κx, bitSign ℤ (pinPhase G P κk (s₀ + d)) := by
  unfold sectorSum
  rw [Fintype.sum_equiv (Equiv.subRight s₀) _
    (fun d => if d ∈ sectorDirectionSpace G P f shore κx then
      bitSign ℤ (pinPhase G P κk (s₀ + d)) else 0)
    (fun ℓ => by
      have hiff : (((∀ v ∈ P, ℓ v = κx v) ∧ ∀ v ∉ P, neighbourSum G ℓ v = 0) ∧
          ∀ key, groupTotal G P f shore κx key ℓ = c key) ↔
          ℓ - s₀ ∈ sectorDirectionSpace G P f shore κx := mem_sectorSet_iff hs₀ ℓ
      simp only [Equiv.subRight_apply, add_sub_cancel]
      exact if_congr hiff rfl rfl)]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun d => by simp) _

theorem sectorSum_eq_zero {G : MultiGraph V E} {P : Finset V} {f : V → ι}
    {shore : V → Bool} {κx : V → ZMod 2 × ZMod 2} (κk : V → ZMod 2 × ZMod 2)
    {c : GroupKey ι → ZMod 2 × ZMod 2} (hc : ¬ ∃ ℓ, ℓ ∈ sectorSet G P f shore κx c) :
    sectorSum G P f shore κx κk c = 0 :=
  Finset.sum_eq_zero fun ℓ _ => ite_eq_right fun h => hc ⟨ℓ, h⟩

/-- **Degree two in every sector.** -/
theorem thirdDifferences_pinPhase_sector {G : MultiGraph V E}
    {P : Finset V} (f : V → ι) (hplane : (faceApexGraph G P f).IsPlane) {side : V → Bool}
    (hside : G.ProperSide side) {shore : V → Bool} (hshore : ∀ v ∈ P, side v = shore v)
    (κx κk : V → ZMod 2 × ZMod 2) {c : GroupKey ι → ZMod 2 × ZMod 2}
    {s₀ : V → ZMod 2 × ZMod 2} (hs₀ : s₀ ∈ sectorSet G P f shore κx c) :
    ThirdDifferencesVanish (pinPhase G P κk) s₀ (sectorDirectionSpace G P f shore κx) := by
  refine thirdDifferences_add ?_ (thirdDifferences_additive (pinLinear G P κk) s₀ _)
  have hgt : ∀ key (ℓ : V → ZMod 2 × ZMod 2),
      groupTotal G P f side s₀ key ℓ = groupTotal G P f shore κx key ℓ := by
    intro key ℓ
    unfold groupTotal
    congr 1
    refine Finset.filter_congr fun v hv => ?_
    rw [hshore v hv, hs₀.1.1 v hv]
  intro x hx y hy z hz
  have h := cubeSum_quarticPhase_eq_zero_faces f hplane hside s₀ hs₀.1.2 ![x, y, z]
    (fun j => by fin_cases j; exacts [hx.1.2, hy.1.2, hz.1.2])
    (fun j => by fin_cases j; exacts [hx.1.1, hy.1.1, hz.1.1])
    (fun j key => by
      rw [hgt]
      fin_cases j; exacts [hx.2 key, hy.2 key, hz.2 key])
  simpa using h

open Classical in
/-- **Elimination with pins on several faces: the evaluation formula.** Let the pins
`P` of a plane multigraph lie on the faces `f`, and prescribe their colours `κ` for
the twinned double of the twist. For every sector `c` with a labelling, let
`sc c` be a labelling in it, and let `b` be a basis of the sector direction space.
Then the pinned partition function is the number of agreeing shore choices, times
the twin factor, times `4` per free vertex, times the sum over the sectors of
`(-1)^φ(sc c)` and the value of the pair-completion elimination on `b`. -/
theorem pinnedPartitionFunction_twist_faces
    {H : Matrix (Fin 16) (Fin 16) ℤ} {dec : Fin 16 ≃ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)}
    (hH : ∀ a b, H a b = bitSign ℤ (twistExponent (dec a) (dec b))) {G : MultiGraph V E}
    {P : Finset V} (f : V → ι) (hplane : (faceApexGraph G P f).IsPlane) (κ : V → Colour 16)
    {K : Type} [CommRing K] (ι₀ : K) (hι : ι₀ ^ 2 = -1)
    (sc : (GroupKey ι → ZMod 2 × ZMod 2) → V → ZMod 2 × ZMod 2)
    (hsc : ∀ c, (∃ ℓ, ℓ ∈ sectorSet G P f (fun v => (κ v).1) (pinLabelBits dec κ) c) →
      sc c ∈ sectorSet G P f (fun v => (κ v).1) (pinLabelBits dec κ) c) {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2)
      (sectorDirectionSpace G P f (fun v => (κ v).1) (pinLabelBits dec κ))) :
    ((pinnedPartitionFunction G (twinnedDouble H) P κ : ℤ) : K) =
      shoreCount G P (fun v => (κ v).1) * twinFactor G P (fun v => (κ v).2.2) * 4 ^ Pᶜ.card *
        ∑ c : GroupKey ι → ZMod 2 × ZMod 2,
          if ∃ ℓ, ℓ ∈ sectorSet G P f (fun v => (κ v).1) (pinLabelBits dec κ) c then
            bitSign K (pinPhase G P (pinIndexBits dec κ) (sc c)) *
              gaussianPairValue ι₀ (booleanFullPhaseGaussianPair
                (booleanMatrixOfFn (polarMatrix (pinPhase G P (pinIndexBits dec κ)) (sc c)
                    fun i => (b i : V → ZMod 2 × ZMod 2)),
                  List.ofFn (phaseRow (pinPhase G P (pinIndexBits dec κ)) (sc c)
                    fun i => (b i : V → ZMod 2 × ZMod 2))))
          else 0 := by
  classical
  rw [pinnedPartitionFunction_eq_solutionSum hH G P κ,
    solutionSum_eq_sum_sectorSum G P f (fun v => (κ v).1)]
  by_cases hc : shoreCount G P (fun v => (κ v).1) = 0
  · simp [hc]
  obtain ⟨side, hside⟩ := Finset.card_ne_zero.mp hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hside
  have hsum : ((∑ c : GroupKey ι → ZMod 2 × ZMod 2,
      sectorSum G P f (fun v => (κ v).1) (pinLabelBits dec κ) (pinIndexBits dec κ) c : ℤ) : K) =
      ∑ c : GroupKey ι → ZMod 2 × ZMod 2,
        if ∃ ℓ, ℓ ∈ sectorSet G P f (fun v => (κ v).1) (pinLabelBits dec κ) c then
          bitSign K (pinPhase G P (pinIndexBits dec κ) (sc c)) *
            gaussianPairValue ι₀ (booleanFullPhaseGaussianPair
              (booleanMatrixOfFn (polarMatrix (pinPhase G P (pinIndexBits dec κ)) (sc c)
                  fun i => (b i : V → ZMod 2 × ZMod 2)),
                List.ofFn (phaseRow (pinPhase G P (pinIndexBits dec κ)) (sc c)
                  fun i => (b i : V → ZMod 2 × ZMod 2))))
        else 0 := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hne : ∃ ℓ, ℓ ∈ sectorSet G P f (fun v => (κ v).1) (pinLabelBits dec κ) c
    · rw [ite_eq_left hne, sectorSum_eq_sum_direction (pinIndexBits dec κ) (hsc c hne),
          Int.cast_sum]
      simp only [cast_bitSign]
      exact sum_bitSign_eq_gaussianPair ι₀ hι (thirdDifferences_pinPhase_sector f hplane
        hside.1 hside.2 _ (pinIndexBits dec κ) (hsc c hne)) b
    · rw [ite_eq_right hne, sectorSum_eq_zero (pinIndexBits dec κ) hne, Int.cast_zero]
  rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, hsum]
  push_cast
  ring

end SymPlGH.Paper.RealHadamard
