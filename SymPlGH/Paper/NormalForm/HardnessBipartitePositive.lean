module

public import SymPlGH.Paper.NormalForm.HardnessPositive
public import SymPlGH.Paper.NormalForm.HardnessMapBipartite
public import SymPlGH.Paper.NormalForm.Basic

/-!
# A bipartite normal form passes to the purification, with positive magnitudes

The bipartite counterpart of `HardnessPositive`. A bipartite normal form passes
along an embedding of fields (`BipartiteNormalForm.map`). For a purification `B` of a rectangular
block `A` with a bipartite normal form, the scalar times the two first
magnitudes, the magnitudes of each side divided by the first one and the
couplings are images under the map `J` back from `B`; their preimages give a
bipartite normal form of `B` over `ℂ` with positive rational magnitudes on both
sides, the roots of unity of the magnitudes moved into the phases of their side
(`BipartiteNormalForm.positiveForm`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Formula
  SymPlGH.Paper.Choices
open scoped BigOperators

namespace BipartiteNormalForm

section Map

variable {K L : Type} [Field K] [Field L] (f : K →+* L) (hf : Function.Injective f)
  {X Y : Type} {A : X → Y → K}

/-- **A bipartite normal form passes along an embedding of fields.** -/
@[reducible] def map (F : BipartiteNormalForm A) : BipartiteNormalForm (fun x y => f (A x y)) where
  bits := F.bits
  order := F.order
  rowTwins := F.rowTwins
  colTwins := F.colTwins
  order_pos := F.order_pos
  rowTwins_pos := F.rowTwins_pos
  colTwins_pos := F.colTwins_pos
  rowColour := F.rowColour
  colColour := F.colColour
  scale := f F.scale
  scale_ne_zero := (map_ne_zero f).mpr F.scale_ne_zero
  coupling j := f (F.coupling j)
  coupling_ne_zero j := (map_ne_zero f).mpr (F.coupling_ne_zero j)
  coupling_pow_four_ne_one j := by
    rw [← map_pow, ← map_one f]
    exact fun h => F.coupling_pow_four_ne_one j (hf h)
  hadamard a b := f (F.hadamard a b)
  hadamard_isRootHadamard := by
    refine ⟨fun a b => (isOfFinOrder_map_iff f hf _).mpr (F.hadamard_isRootHadamard.1 a b),
      fun a b => ?_⟩
    have h := congrArg f (F.hadamard_isRootHadamard.2 a b)
    rw [map_sum] at h
    simp only [map_mul, map_inv₀] at h
    rw [h]
    split_ifs <;> simp
  rowMagnitude k := f (F.rowMagnitude k)
  colMagnitude k := f (F.colMagnitude k)
  rowMagnitude_reduced := by
    refine ⟨fun k => (map_ne_zero f).mpr (F.rowMagnitude_reduced.1 k), fun k l h => ?_⟩
    rw [← map_div₀, isOfFinOrder_map_iff f hf] at h
    show f (F.rowMagnitude k) = f (F.rowMagnitude l)
    rw [F.rowMagnitude_reduced.2 k l h]
  colMagnitude_reduced := by
    refine ⟨fun k => (map_ne_zero f).mpr (F.colMagnitude_reduced.1 k), fun k l h => ?_⟩
    rw [← map_div₀, isOfFinOrder_map_iff f hf] at h
    show f (F.colMagnitude k) = f (F.colMagnitude l)
    rw [F.colMagnitude_reduced.2 k l h]
  rowPhase s a k := f (F.rowPhase s a k)
  colPhase s a k := f (F.colPhase s a k)
  rowPhase_root s a k := (isOfFinOrder_map_iff f hf _).mpr (F.rowPhase_root s a k)
  colPhase_root s a k := (isOfFinOrder_map_iff f hf _).mpr (F.colPhase_root s a k)
  entry s a k s' a' k' := by
    rw [F.entry s a k s' a' k']
    simp only [map_mul, map_gridFactor]
  rowProfileLaw d := by
    obtain ⟨π, hπ⟩ := F.rowProfileLaw d
    refine ⟨onImage f π, fun a => ?_⟩
    obtain ⟨ε, hε, h⟩ := hπ a
    refine ⟨f ε, ?_, ?_⟩
    · rcases hε with hε | rfl
      · exact Or.inl ((isOfFinOrder_map_iff f hf _).mpr hε)
      · exact Or.inr (map_zero f)
    · rw [phaseProfile_map_eq f hf, h, onImage_smul]
  rowSignLaw d := by
    obtain ⟨b, hb⟩ := F.rowSignLaw d
    refine ⟨b, fun s a => ?_⟩
    rw [phaseProfile_map_eq f hf, phaseProfile_map_eq f hf, hb s a, onImage_smul,
      map_signCharacter]
  colProfileLaw d := by
    obtain ⟨π, hπ⟩ := F.colProfileLaw d
    refine ⟨onImage f π, fun a => ?_⟩
    obtain ⟨ε, hε, h⟩ := hπ a
    refine ⟨f ε, ?_, ?_⟩
    · rcases hε with hε | rfl
      · exact Or.inl ((isOfFinOrder_map_iff f hf _).mpr hε)
      · exact Or.inr (map_zero f)
    · rw [phaseProfile_map_eq f hf, h, onImage_smul]
  colSignLaw d := by
    obtain ⟨b, hb⟩ := F.colSignLaw d
    refine ⟨b, fun s a => ?_⟩
    rw [phaseProfile_map_eq f hf, phaseProfile_map_eq f hf, hb s a, onImage_smul,
      map_signCharacter]

end Map



end BipartiteNormalForm

/-! ### The magnitudes of one side in the group of `J` -/

section Side

variable {l r : ℕ} {A B : Fin l → Fin r → ℂ} {T : BackTransport B A} {t : ℕ}
  (ρ : Fin t → ℂ) (k₀ : Fin t) (hρ : ∀ k, InJ T (ρ k / ρ k₀))

/-- The preimage `ζ_k r_k` of `ρ_k / ρ_{k₀}`. -/
def sideWeight (k : Fin t) : ℂ := (hρ k).choose

theorem sideWeight_spec (k : Fin t) :
    IsPurified T.π (sideWeight ρ k₀ hρ k) ∧ transport T.π T.γ (sideWeight ρ k₀ hρ k) = ρ k / ρ k₀ :=
  (hρ k).choose_spec

/-- The root of unity `ζ_k`. -/
def sideRoot (k : Fin t) : ℂ := (sideWeight_spec ρ k₀ hρ k).1.choose

/-- The exponent of the positive rational `r_k`. -/
def sideExponent (k : Fin t) : T.U := (sideWeight_spec ρ k₀ hρ k).1.choose_spec.2.choose

/-- The positive rational magnitude `r_k`. -/
def sideMagnitude (k : Fin t) : ℂ := (((T.π (sideExponent ρ k₀ hρ k) : ℚˣ) : ℚ) : ℂ)

theorem sideRoot_torsion (k : Fin t) : IsOfFinOrder (sideRoot ρ k₀ hρ k) :=
  (sideWeight_spec ρ k₀ hρ k).1.choose_spec.1

theorem sideWeight_eq (k : Fin t) :
    sideWeight ρ k₀ hρ k = sideRoot ρ k₀ hρ k * sideMagnitude ρ k₀ hρ k :=
  (sideWeight_spec ρ k₀ hρ k).1.choose_spec.2.choose_spec

theorem sideMagnitude_ne_zero (k : Fin t) : sideMagnitude ρ k₀ hρ k ≠ 0 := by
  unfold sideMagnitude
  exact_mod_cast (T.positive _).ne'

variable (red : MagnitudesReduced ρ)

include red in
theorem sideMagnitude_eq_iff (k k' : Fin t) :
    sideMagnitude ρ k₀ hρ k = sideMagnitude ρ k₀ hρ k' ↔ ρ k = ρ k' := by
  have hc := red.1 k₀
  constructor
  · intro h
    have hw : sideWeight ρ k₀ hρ k / sideWeight ρ k₀ hρ k' =
      sideRoot ρ k₀ hρ k / sideRoot ρ k₀ hρ k' := by
      rw [sideWeight_eq, sideWeight_eq, h]
      field_simp [sideMagnitude_ne_zero ρ k₀ hρ k']
    have tors : IsOfFinOrder (sideRoot ρ k₀ hρ k / sideRoot ρ k₀ hρ k') := by
      obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (sideRoot_torsion ρ k₀ hρ k)
      obtain ⟨n', hn', hp'⟩ := isOfFinOrder_iff_pow_eq_one.mp (sideRoot_torsion ρ k₀ hρ k')
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n * n', Nat.mul_pos hn hn', ?_⟩
      rw [div_pow, pow_mul, hp, one_pow, mul_comm, pow_mul, hp', one_pow, div_one]
    have hJ : transport T.π T.γ (sideWeight ρ k₀ hρ k / sideWeight ρ k₀ hρ k') = ρ k / ρ k' := by
      rw [transport_div T.injective T.positive (sideWeight_spec ρ k₀ hρ k).1
        (sideWeight_spec ρ k₀ hρ k').1, (sideWeight_spec ρ k₀ hρ k).2,
        (sideWeight_spec ρ k₀ hρ k').2]
      field_simp
    have h2 : ρ k / ρ k' = sideRoot ρ k₀ hρ k / sideRoot ρ k₀ hρ k' := by
      rw [← hJ, hw, transport_isOfFinOrder T.injective T.positive tors]
    exact red.2 k k' (h2 ▸ tors)
  · intro h
    have hJ : transport T.π T.γ (sideWeight ρ k₀ hρ k) =
      transport T.π T.γ (sideWeight ρ k₀ hρ k') := by
      rw [(sideWeight_spec ρ k₀ hρ k).2, (sideWeight_spec ρ k₀ hρ k').2, h]
    have hw := T.transport_injective (sideWeight_spec ρ k₀ hρ k).1 (sideWeight_spec ρ k₀ hρ k').1 hJ
    rw [sideWeight_eq, sideWeight_eq] at hw
    unfold sideMagnitude
    obtain ⟨hu, -⟩ := purified_unique T.injective T.positive (sideRoot_torsion ρ k₀ hρ k)
      (sideRoot_torsion ρ k₀ hρ k') hw
    rw [hu]

include red in
theorem sideRoot_eq (k k' : Fin t) (h : sideMagnitude ρ k₀ hρ k = sideMagnitude ρ k₀ hρ k') :
    sideRoot ρ k₀ hρ k = sideRoot ρ k₀ hρ k' := by
  have h' := (sideMagnitude_eq_iff ρ k₀ hρ red k k').mp h
  have hJ : transport T.π T.γ (sideWeight ρ k₀ hρ k) =
    transport T.π T.γ (sideWeight ρ k₀ hρ k') := by
    rw [(sideWeight_spec ρ k₀ hρ k).2, (sideWeight_spec ρ k₀ hρ k').2, h']
  have hw := T.transport_injective (sideWeight_spec ρ k₀ hρ k).1 (sideWeight_spec ρ k₀ hρ k').1 hJ
  rw [sideWeight_eq, sideWeight_eq] at hw
  exact (purified_unique T.injective T.positive (sideRoot_torsion ρ k₀ hρ k)
    (sideRoot_torsion ρ k₀ hρ k') hw).2

open Classical in
/-- A function of the magnitude, read at the positive magnitudes and multiplied
by `ζ^d`. -/
def sideProfile (d : ℕ) (P : ℂ → ℂ) (v : ℂ) : ℂ :=
  if h : ∃ k, sideMagnitude ρ k₀ hρ k = v then sideRoot ρ k₀ hρ h.choose ^ d * P (ρ h.choose) else 0

theorem sideProfile_smul (d : ℕ) (P : ℂ → ℂ) (ε : ℂ) :
    sideProfile ρ k₀ hρ d (ε • P) = ε • sideProfile ρ k₀ hρ d P := by
  classical
  funext v
  by_cases h : ∃ k, sideMagnitude ρ k₀ hρ k = v
  · simp only [sideProfile, dite_eq_left h, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [sideProfile, dite_eq_right h, Pi.smul_apply, smul_eq_mul, mul_zero]

include red in
theorem phaseProfile_side {e m : ℕ} (P : (Fin e → Fin 2) → Fin m → Fin t → ℂ) (s a) (d : ℕ) :
    phaseProfile (fun s a k => sideRoot ρ k₀ hρ k * P s a k) (sideMagnitude ρ k₀ hρ) s a d =
      sideProfile ρ k₀ hρ d (phaseProfile P ρ s a d) := by
  classical
  funext v
  unfold sideProfile
  split_ifs with h
  · unfold phaseProfile
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have iff : sideMagnitude ρ k₀ hρ k = v ↔ ρ k = ρ h.choose := by
      have := sideMagnitude_eq_iff ρ k₀ hρ red k h.choose
      rw [h.choose_spec] at this
      exact this
    by_cases hk : sideMagnitude ρ k₀ hρ k = v
    · rw [ite_eq_left hk, ite_eq_left (iff.mp hk), mul_pow,
        sideRoot_eq ρ k₀ hρ red k h.choose (hk.trans h.choose_spec.symm)]
    · rw [ite_eq_right hk, ite_eq_right (fun h' => hk (iff.mpr h')), mul_zero]
  · unfold phaseProfile
    exact Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => absurd ⟨k, hk⟩ h

theorem sideMagnitude_reduced : MagnitudesReduced (sideMagnitude ρ k₀ hρ) := by
  refine ⟨sideMagnitude_ne_zero ρ k₀ hρ, fun k l h => ?_⟩
  have hq : 0 < ((T.π (sideExponent ρ k₀ hρ k) : ℚˣ) : ℚ) /
      ((T.π (sideExponent ρ k₀ hρ l) : ℚˣ) : ℚ) := div_pos (T.positive _) (T.positive _)
  have h1 := eq_one_of_pos_of_isOfFinOrder hq (by unfold sideMagnitude at h; push_cast; exact h)
  unfold sideMagnitude
  rw [div_eq_one_iff_eq (T.positive _).ne'] at h1
  rw [h1]

end Side


/-! ### The positive bipartite form on the purification -/

section PositiveB

variable {l r : ℕ} {A B : Fin l → Fin r → ℂ} {T : BackTransport B A}

namespace BipartiteNormalForm

variable (F : BipartiteNormalForm A)

theorem inJ_rowMagnitude (k : Fin F.rowTwins) :
    InJ T (F.rowMagnitude k / F.rowMagnitude F.firstRowTwin) := by
  set a := F.firstIndex
  set k₀ := F.firstRowTwin
  set k₀' := F.firstColTwin
  have e1 := F.entry 0 a k 0 a k₀'
  have e0 := F.entry 0 a k₀ 0 a k₀'
  have hρ := F.rowMagnitude_reduced.1 k₀
  have hρ' := F.colMagnitude_reduced.1 k₀'
  have hθ := F.rowPhase_ne_zero 0 a k
  have hθ₀ := F.rowPhase_ne_zero 0 a k₀
  have hθ' := F.colPhase_ne_zero 0 a k₀'
  have hH := F.hadamard_ne_zero a a
  have hsc := F.scale_ne_zero
  have key : F.rowMagnitude k / F.rowMagnitude k₀ =
      A (F.rowColour.symm (0, a, k)) (F.colColour.symm (0, a, k₀')) /
        A (F.rowColour.symm (0, a, k₀)) (F.colColour.symm (0, a, k₀')) * F.rowPhase 0 a k₀ /
          F.rowPhase 0 a k := by
    rw [e1, e0, gridFactor_self]
    field_simp
  rw [key]
  exact inJ_div T (inJ_mul T (inJ_div T (inJ_entry T _ _) (inJ_entry T _ _))
    (inJ_root T (F.rowPhase_root _ _ _))) (inJ_root T (F.rowPhase_root _ _ _))

theorem inJ_colMagnitude (k : Fin F.colTwins) :
    InJ T (F.colMagnitude k / F.colMagnitude F.firstColTwin) := by
  set a := F.firstIndex
  set k₀ := F.firstRowTwin
  set k₀' := F.firstColTwin
  have e1 := F.entry 0 a k₀ 0 a k
  have e0 := F.entry 0 a k₀ 0 a k₀'
  have hρ := F.rowMagnitude_reduced.1 k₀
  have hρ' := F.colMagnitude_reduced.1 k₀'
  have hθ := F.colPhase_ne_zero 0 a k
  have hθ₀ := F.rowPhase_ne_zero 0 a k₀
  have hθ' := F.colPhase_ne_zero 0 a k₀'
  have hH := F.hadamard_ne_zero a a
  have hsc := F.scale_ne_zero
  have key : F.colMagnitude k / F.colMagnitude k₀' =
      A (F.rowColour.symm (0, a, k₀)) (F.colColour.symm (0, a, k)) /
        A (F.rowColour.symm (0, a, k₀)) (F.colColour.symm (0, a, k₀')) * F.colPhase 0 a k₀' /
          F.colPhase 0 a k := by
    rw [e1, e0, gridFactor_self]
    field_simp
  rw [key]
  exact inJ_div T (inJ_mul T (inJ_div T (inJ_entry T _ _) (inJ_entry T _ _))
    (inJ_root T (F.colPhase_root _ _ _))) (inJ_root T (F.colPhase_root _ _ _))

theorem inJ_scale :
    InJ T (F.scale * F.rowMagnitude F.firstRowTwin * F.colMagnitude F.firstColTwin) := by
  set a := F.firstIndex
  set k₀ := F.firstRowTwin
  set k₀' := F.firstColTwin
  have e0 := F.entry 0 a k₀ 0 a k₀'
  have hθ₀ := F.rowPhase_ne_zero 0 a k₀
  have hθ' := F.colPhase_ne_zero 0 a k₀'
  have hH := F.hadamard_ne_zero a a
  have key : F.scale * F.rowMagnitude k₀ * F.colMagnitude k₀' =
      A (F.rowColour.symm (0, a, k₀)) (F.colColour.symm (0, a, k₀')) /
        (F.hadamard a a * F.rowPhase 0 a k₀ * F.colPhase 0 a k₀') := by
    rw [e0, gridFactor_self]
    field_simp
  rw [key]
  exact inJ_div T (inJ_entry T _ _) (inJ_mul T (inJ_mul T
    (inJ_root T (F.hadamard_isRootHadamard.1 a a)) (inJ_root T (F.rowPhase_root _ _ _)))
    (inJ_root T (F.colPhase_root _ _ _)))

theorem inJ_coupling (j : Fin F.bits) : InJ T (F.coupling j) := by
  set a := F.firstIndex
  set k₀ := F.firstRowTwin
  set k₀' := F.firstColTwin
  have e1 := F.entry (Pi.single j 1) a k₀ 0 a k₀'
  have e0 := F.entry 0 a k₀ 0 a k₀'
  have hρ := F.rowMagnitude_reduced.1 k₀
  have hρ' := F.colMagnitude_reduced.1 k₀'
  have hθ := F.rowPhase_ne_zero (Pi.single j 1) a k₀
  have hθ₀ := F.rowPhase_ne_zero 0 a k₀
  have hθ' := F.colPhase_ne_zero 0 a k₀'
  have hH := F.hadamard_ne_zero a a
  have hsc := F.scale_ne_zero
  have key : F.coupling j =
      A (F.rowColour.symm (Pi.single j 1, a, k₀)) (F.colColour.symm (0, a, k₀')) /
        A (F.rowColour.symm (0, a, k₀)) (F.colColour.symm (0, a, k₀')) * F.rowPhase 0 a k₀ /
          F.rowPhase (Pi.single j 1) a k₀ := by
    rw [e1, e0, gridFactor_self, gridFactor_single_zero]
    field_simp
  rw [key]
  exact inJ_div T (inJ_mul T (inJ_div T (inJ_entry T _ _) (inJ_entry T _ _))
    (inJ_root T (F.rowPhase_root _ _ _))) (inJ_root T (F.rowPhase_root _ _ _))

/-- The preimage of the scalar times the two first magnitudes. -/
def posScale : ℂ := (F.inJ_scale (T := T)).choose

/-- The preimage of a coupling. -/
def posCoupling (j : Fin F.bits) : ℂ := (F.inJ_coupling (T := T) j).choose

/-- **The bipartite normal form of the purification, with positive magnitudes.** -/
@[reducible] def positiveForm : BipartiteNormalForm B where
  bits := F.bits
  order := F.order
  rowTwins := F.rowTwins
  colTwins := F.colTwins
  order_pos := F.order_pos
  rowTwins_pos := F.rowTwins_pos
  colTwins_pos := F.colTwins_pos
  rowColour := F.rowColour
  colColour := F.colColour
  scale := F.posScale (T := T)
  scale_ne_zero := isPurified_ne_zero T.π T.positive (F.inJ_scale (T := T)).choose_spec.1
  coupling := F.posCoupling (T := T)
  coupling_ne_zero j := isPurified_ne_zero T.π T.positive (F.inJ_coupling (T := T) j).choose_spec.1
  coupling_pow_four_ne_one j := by
    intro h
    have hs : IsPurified T.π (F.posCoupling (T := T) j) ∧
        transport T.π T.γ (F.posCoupling (T := T) j) = F.coupling j :=
      (F.inJ_coupling (T := T) j).choose_spec
    have h' := congrArg (transport T.π T.γ) h
    rw [transport_pow T.injective T.positive hs.1, hs.2,
      transport_isOfFinOrder T.injective T.positive IsOfFinOrder.one] at h'
    exact F.coupling_pow_four_ne_one j h'
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  rowMagnitude := sideMagnitude (T := T) F.rowMagnitude F.firstRowTwin F.inJ_rowMagnitude
  colMagnitude := sideMagnitude (T := T) F.colMagnitude F.firstColTwin F.inJ_colMagnitude
  rowMagnitude_reduced := sideMagnitude_reduced _ _ _
  colMagnitude_reduced := sideMagnitude_reduced _ _ _
  rowPhase s a k := sideRoot (T := T) F.rowMagnitude F.firstRowTwin F.inJ_rowMagnitude k *
    F.rowPhase s a k
  colPhase s a k := sideRoot (T := T) F.colMagnitude F.firstColTwin F.inJ_colMagnitude k *
    F.colPhase s a k
  rowPhase_root s a k := (sideRoot_torsion _ _ _ k).mul (F.rowPhase_root s a k)
  colPhase_root s a k := (sideRoot_torsion _ _ _ k).mul (F.colPhase_root s a k)
  entry s a k s' a' k' := by
    set P := F.posScale (T := T)
    set Gr := gridFactor (F.posCoupling (T := T)) s s'
    set Z := F.hadamard a a' * F.rowPhase s a k * F.colPhase s' a' k'
    set W := sideWeight (T := T) F.rowMagnitude F.firstRowTwin F.inJ_rowMagnitude k
    set W' := sideWeight (T := T) F.colMagnitude F.firstColTwin F.inJ_colMagnitude k'
    have hZ : IsOfFinOrder Z :=
      ((F.hadamard_isRootHadamard.1 a a').mul (F.rowPhase_root s a k)).mul
        (F.colPhase_root s' a' k')
    have hP := (F.inJ_scale (T := T)).choose_spec.1
    have hG := transport_gridFactor T (F.posCoupling (T := T))
      (fun j => (F.inJ_coupling (T := T) j).choose_spec.1) s s'
    have hW := (sideWeight_spec (T := T) F.rowMagnitude F.firstRowTwin F.inJ_rowMagnitude k).1
    have hW' := (sideWeight_spec (T := T) F.colMagnitude F.firstColTwin F.inJ_colMagnitude k').1
    have hZp := isPurified_of_isOfFinOrder T.π hZ
    have hRHS : P * Gr * F.hadamard a a' *
        sideMagnitude (T := T) F.rowMagnitude F.firstRowTwin F.inJ_rowMagnitude k *
        sideMagnitude (T := T) F.colMagnitude F.firstColTwin F.inJ_colMagnitude k' *
        (sideRoot (T := T) F.rowMagnitude F.firstRowTwin F.inJ_rowMagnitude k * F.rowPhase s a k) *
        (sideRoot (T := T) F.colMagnitude F.firstColTwin F.inJ_colMagnitude k' *
          F.colPhase s' a' k') =
        P * Gr * Z * W * W' := by
      simp only [W, W', Z, sideWeight_eq]
      ring
    rw [hRHS]
    have p1 := isPurified_mul T.π hP hG.1
    have p2 := isPurified_mul T.π p1 hZp
    have p3 := isPurified_mul T.π p2 hW
    apply T.transport_injective (T.purified _ _) (isPurified_mul T.π p3 hW')
    rw [T.entry, F.entry, transport_mul T.injective T.positive p3 hW',
      transport_mul T.injective T.positive p2 hW, transport_mul T.injective T.positive p1 hZp,
      transport_mul T.injective T.positive hP hG.1, hG.2, (F.inJ_scale (T := T)).choose_spec.2,
      (sideWeight_spec (T := T) F.rowMagnitude F.firstRowTwin F.inJ_rowMagnitude k).2,
      (sideWeight_spec (T := T) F.colMagnitude F.firstColTwin F.inJ_colMagnitude k').2,
      transport_isOfFinOrder T.injective T.positive hZ]
    have hc := F.rowMagnitude_reduced.1 F.firstRowTwin
    have hc' := F.colMagnitude_reduced.1 F.firstColTwin
    have hcp : (fun j => transport T.π T.γ (F.posCoupling (T := T) j)) = F.coupling :=
      funext fun j => (F.inJ_coupling (T := T) j).choose_spec.2
    rw [hcp]
    simp only [Z]
    field_simp
  rowProfileLaw d := by
    obtain ⟨π, hπ⟩ := F.rowProfileLaw d
    refine ⟨sideProfile (T := T) F.rowMagnitude F.firstRowTwin F.inJ_rowMagnitude d π, fun a => ?_⟩
    obtain ⟨ε, hε, h⟩ := hπ a
    exact ⟨ε, hε, by rw [phaseProfile_side _ _ _ F.rowMagnitude_reduced, h, sideProfile_smul]⟩
  rowSignLaw d := by
    obtain ⟨b, hb⟩ := F.rowSignLaw d
    refine ⟨b, fun s a => ?_⟩
    rw [phaseProfile_side _ _ _ F.rowMagnitude_reduced,
      phaseProfile_side _ _ _ F.rowMagnitude_reduced,
      hb s a, sideProfile_smul]
  colProfileLaw d := by
    obtain ⟨π, hπ⟩ := F.colProfileLaw d
    refine ⟨sideProfile (T := T) F.colMagnitude F.firstColTwin F.inJ_colMagnitude d π, fun a => ?_⟩
    obtain ⟨ε, hε, h⟩ := hπ a
    exact ⟨ε, hε, by rw [phaseProfile_side _ _ _ F.colMagnitude_reduced, h, sideProfile_smul]⟩
  colSignLaw d := by
    obtain ⟨b, hb⟩ := F.colSignLaw d
    refine ⟨b, fun s a => ?_⟩
    rw [phaseProfile_side _ _ _ F.colMagnitude_reduced,
      phaseProfile_side _ _ _ F.colMagnitude_reduced,
      hb s a, sideProfile_smul]

end BipartiteNormalForm

end PositiveB

end SymPlGH.Paper
