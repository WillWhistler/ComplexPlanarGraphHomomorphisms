module

public import SymPlGH.Paper.NormalForm.HardnessTransport
public import SymPlGH.Paper.NormalForm.HardnessMap
public import SymPlGH.Paper.Formula.Entry

/-!
# A normal form passes to the purification, with positive magnitudes

Lemma 18.4 against a normal form (the first two steps of the proof that
a normal form passes the reduction). Let `A` be a zero-free table with a normal
form `F` and `B` a purification of `A`, with the map `J` back from `B` to `A`.

* A normal form passes along an embedding of fields (`NormalForm.map`).
* After dividing the magnitudes by the first one, the scalar, the magnitudes
  and the couplings are products of entries and roots of unity, hence images
  under `J` of elements of its group (`NormalForm.inJ_scale` and companions).
* Their preimages give a normal form of `B` over `ℂ` whose magnitudes are
  positive rationals `r_k`: the preimage of `ρ_k / ρ_0` is `ζ_k r_k` with a
  root of unity `ζ_k`, and `ζ_k` moves into the phases. Two twins have equal
  `r` exactly when they have equal `ρ`, and then equal `ζ`, so the profiles of
  the new phases are those of `F` with the component of `ρ` multiplied by
  `ζ_ρ^d`, and the two laws hold (`NormalForm.positiveForm`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Formula
  SymPlGH.Paper.Choices
open scoped BigOperators

/-! ### A normal form along an embedding -/

section Map

variable {K L : Type} [Field K] [Field L] (f : K →+* L) (hf : Function.Injective f)

open Classical in
/-- A function on `K` read on `L` through `f` (zero off the image). -/
def onImage (π : K → K) (v : L) : L :=
  if h : ∃ r, f r = v then f (π h.choose) else 0

include hf in
theorem phaseProfile_map_eq {e m t : ℕ} (phase : (Fin e → Fin 2) → Fin m → Fin t → K)
    (magnitude : Fin t → K) (s a d) :
    phaseProfile (fun s a k => f (phase s a k)) (fun k => f (magnitude k)) s a d =
      onImage f (phaseProfile phase magnitude s a d) := by
  classical
  funext v
  unfold onImage
  split_ifs with h
  · rw [map_phaseProfile f hf, h.choose_spec]
  · unfold phaseProfile
    refine Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => absurd ⟨_, hk⟩ h

theorem onImage_smul (π : K → K) (ε : K) : onImage f (ε • π) = f ε • onImage f π := by
  classical
  funext v
  by_cases h : ∃ r, f r = v
  · simp only [onImage, dite_eq_left h, Pi.smul_apply, smul_eq_mul, map_mul]
  · simp only [onImage, dite_eq_right h, Pi.smul_apply, smul_eq_mul, mul_zero]

namespace NormalForm

variable {X : Type} {A : X → X → K}

/-- **A normal form passes along an embedding of fields.** -/
@[reducible] def map (F : NormalForm A) : NormalForm (fun x y => f (A x y)) where
  bits := F.bits
  order := F.order
  twins := F.twins
  order_pos := F.order_pos
  twins_pos := F.twins_pos
  colour := F.colour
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
  hadamard_symm a b := by rw [F.hadamard_symm]
  magnitude k := f (F.magnitude k)
  magnitude_reduced := by
    refine ⟨fun k => (map_ne_zero f).mpr (F.magnitude_reduced.1 k), fun k l h => ?_⟩
    rw [← map_div₀, isOfFinOrder_map_iff f hf] at h
    show f (F.magnitude k) = f (F.magnitude l)
    rw [F.magnitude_reduced.2 k l h]
  phase s a k := f (F.phase s a k)
  phase_root s a k := (isOfFinOrder_map_iff f hf _).mpr (F.phase_root s a k)
  entry s a k s' a' k' := by
    rw [F.entry s a k s' a' k']
    simp only [map_mul, map_gridFactor]
  profileLaw d := by
    obtain ⟨π, hπ⟩ := F.profileLaw d
    refine ⟨onImage f π, fun a => ?_⟩
    obtain ⟨ε, hε, h⟩ := hπ a
    refine ⟨f ε, ?_, ?_⟩
    · rcases hε with hε | rfl
      · exact Or.inl ((isOfFinOrder_map_iff f hf _).mpr hε)
      · exact Or.inr (map_zero f)
    · rw [phaseProfile_map_eq f hf, h, onImage_smul]
  signLaw d := by
    obtain ⟨b, hb⟩ := F.signLaw d
    refine ⟨b, fun s a => ?_⟩
    rw [phaseProfile_map_eq f hf, phaseProfile_map_eq f hf, hb s a, onImage_smul,
      map_signCharacter]

end NormalForm

end Map

/-! ### The data of a normal form in the group of `J` -/

section Group

section Closure

variable {l r : ℕ} {A B : Fin l → Fin r → ℂ} (T : BackTransport B A)

/-- `z` is the image under `J` of an element of its group. -/
def InJ (z : ℂ) : Prop := ∃ w, IsPurified T.π w ∧ transport T.π T.γ w = z

theorem inJ_mul {z z' : ℂ} (h : InJ T z) (h' : InJ T z') : InJ T (z * z') := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  exact ⟨w * w', isPurified_mul T.π hw hw', transport_mul T.injective T.positive hw hw'⟩

theorem inJ_div {z z' : ℂ} (h : InJ T z) (h' : InJ T z') : InJ T (z / z') := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  exact ⟨w / w', isPurified_div T.π hw hw', transport_div T.injective T.positive hw hw'⟩

theorem inJ_root {ζ : ℂ} (h : IsOfFinOrder ζ) : InJ T ζ :=
  ⟨ζ, isPurified_of_isOfFinOrder T.π h, transport_isOfFinOrder T.injective T.positive h⟩

theorem inJ_entry (x : Fin l) (y : Fin r) : InJ T (A x y) := ⟨B x y, T.purified x y, T.entry x y⟩

theorem transport_gridFactor {e : ℕ} (κ : Fin e → ℂ) (hκ : ∀ j, IsPurified T.π (κ j))
    (s u : Fin e → Fin 2) :
    IsPurified T.π (gridFactor κ s u) ∧
      transport T.π T.γ (gridFactor κ s u) = gridFactor (fun j => transport T.π T.γ (κ j)) s u := by
  have each : ∀ j ∈ Finset.univ, IsPurified T.π (if s j = u j then 1 else κ j) := by
    intro j _
    split_ifs
    · exact isPurified_one T.π
    · exact hκ j
  refine ⟨isPurified_prod _ _ each, ?_⟩
  unfold gridFactor
  rw [transport_prod T.injective T.positive _ _ each]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact transport_isOfFinOrder T.injective T.positive IsOfFinOrder.one
  · rfl

end Closure

variable {q : ℕ} {A B : Fin q → Fin q → ℂ} {T : BackTransport B A}

namespace NormalForm

variable (F : NormalForm A)


theorem inJ_magnitude (k : Fin F.twins) : InJ T (F.magnitude k / F.magnitude F.firstTwin) := by
  set a := F.firstIndex
  set k₀ := F.firstTwin
  have e1 := F.entry 0 a k 0 a k₀
  have e0 := F.entry 0 a k₀ 0 a k₀
  have hρ := F.magnitude_reduced.1 k₀
  have hθ := F.phase_ne_zero 0 a k
  have hθ₀ := F.phase_ne_zero 0 a k₀
  have hH := F.hadamard_ne_zero a a
  have hsc := F.scale_ne_zero
  have key : F.magnitude k / F.magnitude k₀ =
      A (F.colour.symm (0, a, k)) (F.colour.symm (0, a, k₀)) /
        A (F.colour.symm (0, a, k₀)) (F.colour.symm (0, a, k₀)) * F.phase 0 a k₀ /
          F.phase 0 a k := by
    rw [e1, e0, gridFactor_self]
    field_simp
  rw [key]
  exact inJ_div T (inJ_mul T (inJ_div T (inJ_entry T _ _) (inJ_entry T _ _))
    (inJ_root T (F.phase_root _ _ _))) (inJ_root T (F.phase_root _ _ _))

theorem inJ_scale : InJ T (F.scale * F.magnitude F.firstTwin ^ 2) := by
  set a := F.firstIndex
  set k₀ := F.firstTwin
  have e0 := F.entry 0 a k₀ 0 a k₀
  have hθ₀ := F.phase_ne_zero 0 a k₀
  have hH := F.hadamard_ne_zero a a
  have key : F.scale * F.magnitude k₀ ^ 2 =
      A (F.colour.symm (0, a, k₀)) (F.colour.symm (0, a, k₀)) /
        (F.hadamard a a * F.phase 0 a k₀ ^ 2) := by
    rw [e0, gridFactor_self]
    field_simp
  rw [key]
  have h2 : InJ T (F.phase 0 a k₀ ^ 2) := by
    rw [pow_two]
    exact inJ_mul T (inJ_root T (F.phase_root _ _ _)) (inJ_root T (F.phase_root _ _ _))
  exact inJ_div T (inJ_entry T _ _) (inJ_mul T (inJ_root T (F.hadamard_isRootHadamard.1 a a)) h2)

theorem inJ_coupling (j : Fin F.bits) : InJ T (F.coupling j) := by
  set a := F.firstIndex
  set k₀ := F.firstTwin
  have e1 := F.entry (Pi.single j 1) a k₀ 0 a k₀
  have e0 := F.entry 0 a k₀ 0 a k₀
  have hρ := F.magnitude_reduced.1 k₀
  have hθ := F.phase_ne_zero (Pi.single j 1) a k₀
  have hθ₀ := F.phase_ne_zero 0 a k₀
  have hH := F.hadamard_ne_zero a a
  have hsc := F.scale_ne_zero
  have key : F.coupling j =
      A (F.colour.symm (Pi.single j 1, a, k₀)) (F.colour.symm (0, a, k₀)) /
        A (F.colour.symm (0, a, k₀)) (F.colour.symm (0, a, k₀)) * F.phase 0 a k₀ /
          F.phase (Pi.single j 1) a k₀ := by
    rw [e1, e0, gridFactor_self, gridFactor_single_zero]
    field_simp
  rw [key]
  exact inJ_div T (inJ_mul T (inJ_div T (inJ_entry T _ _) (inJ_entry T _ _))
    (inJ_root T (F.phase_root _ _ _))) (inJ_root T (F.phase_root _ _ _))

end NormalForm

end Group

/-! ### The positive form on the purification -/

section Positive

variable {q : ℕ} {A B : Fin q → Fin q → ℂ} (T : BackTransport B A)

namespace NormalForm

variable {T} (F : NormalForm A)

/-- The preimage of the scalar times the square of the first magnitude. -/
def posScale : ℂ := (F.inJ_scale (T := T)).choose

/-- The preimage of a coupling. -/
def posCoupling (j : Fin F.bits) : ℂ := (F.inJ_coupling (T := T) j).choose

/-- The preimage `ζ_k r_k` of `ρ_k / ρ_0`. -/
def posWeight (k : Fin F.twins) : ℂ := (F.inJ_magnitude (T := T) k).choose

theorem posScale_spec :
    IsPurified T.π (F.posScale (T := T)) ∧
      transport T.π T.γ (F.posScale (T := T)) = F.scale * F.magnitude F.firstTwin ^ 2 :=
  (F.inJ_scale (T := T)).choose_spec

theorem posCoupling_spec (j) :
    IsPurified T.π (F.posCoupling (T := T) j) ∧
      transport T.π T.γ (F.posCoupling (T := T) j) = F.coupling j :=
  (F.inJ_coupling (T := T) j).choose_spec

theorem posWeight_spec (k) :
    IsPurified T.π (F.posWeight (T := T) k) ∧
      transport T.π T.γ (F.posWeight (T := T) k) = F.magnitude k / F.magnitude F.firstTwin :=
  (F.inJ_magnitude (T := T) k).choose_spec

/-- The root of unity `ζ_k` of `ζ_k r_k`. -/
def posRoot (k : Fin F.twins) : ℂ := ((F.posWeight_spec (T := T) k).1).choose

/-- The exponent of the positive rational `r_k` of `ζ_k r_k`. -/
def posExponent (k : Fin F.twins) : T.U := ((F.posWeight_spec (T := T) k).1).choose_spec.2.choose

/-- The positive rational magnitude `r_k`. -/
def posMagnitude (k : Fin F.twins) : ℂ := (((T.π (F.posExponent (T := T) k) : ℚˣ) : ℚ) : ℂ)

theorem posRoot_torsion (k) : IsOfFinOrder (F.posRoot (T := T) k) :=
  ((F.posWeight_spec (T := T) k).1).choose_spec.1

theorem posWeight_eq (k) :
    F.posWeight (T := T) k = F.posRoot (T := T) k * F.posMagnitude (T := T) k :=
  ((F.posWeight_spec (T := T) k).1).choose_spec.2.choose_spec

theorem posMagnitude_ne_zero (k) : F.posMagnitude (T := T) k ≠ 0 := by
  unfold posMagnitude
  exact_mod_cast (T.positive _).ne'

/-- Equal positive magnitudes exactly for equal magnitudes. -/
theorem posMagnitude_eq_iff (k k' : Fin F.twins) :
    F.posMagnitude (T := T) k = F.posMagnitude (T := T) k' ↔ F.magnitude k = F.magnitude k' := by
  have hc := F.magnitude_reduced.1 F.firstTwin
  constructor
  · intro h
    have hu : F.posExponent (T := T) k = F.posExponent (T := T) k' := by
      apply T.injective
      apply Units.ext
      unfold posMagnitude at h
      exact_mod_cast h
    have hw : F.posWeight (T := T) k / F.posWeight (T := T) k' =
        F.posRoot (T := T) k / F.posRoot (T := T) k' := by
      rw [F.posWeight_eq, F.posWeight_eq, h]
      field_simp [F.posMagnitude_ne_zero (T := T) k']
    have tors : IsOfFinOrder (F.posRoot (T := T) k / F.posRoot (T := T) k') := by
      obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (F.posRoot_torsion (T := T) k)
      obtain ⟨n', hn', hp'⟩ := isOfFinOrder_iff_pow_eq_one.mp (F.posRoot_torsion (T := T) k')
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n * n', Nat.mul_pos hn hn', ?_⟩
      rw [div_pow, pow_mul, hp, one_pow, mul_comm, pow_mul, hp', one_pow, div_one]
    have hJ : transport T.π T.γ (F.posWeight (T := T) k / F.posWeight (T := T) k') =
        F.magnitude k / F.magnitude k' := by
      rw [transport_div T.injective T.positive (F.posWeight_spec (T := T) k).1
        (F.posWeight_spec (T := T) k').1, (F.posWeight_spec (T := T) k).2,
        (F.posWeight_spec (T := T) k').2]
      field_simp
    have h2 : F.magnitude k / F.magnitude k' = F.posRoot (T := T) k / F.posRoot (T := T) k' := by
      rw [← hJ, hw, transport_isOfFinOrder T.injective T.positive tors]
    exact F.magnitude_reduced.2 k k' (h2 ▸ tors)
  · intro h
    have hJ : transport T.π T.γ (F.posWeight (T := T) k) =
      transport T.π T.γ (F.posWeight (T := T) k') := by
      rw [(F.posWeight_spec (T := T) k).2, (F.posWeight_spec (T := T) k').2, h]
    have hw := T.transport_injective (F.posWeight_spec (T := T) k).1
      (F.posWeight_spec (T := T) k').1 hJ
    rw [F.posWeight_eq, F.posWeight_eq] at hw
    unfold posMagnitude at hw ⊢
    obtain ⟨hu, -⟩ := purified_unique T.injective T.positive (F.posRoot_torsion (T := T) k)
      (F.posRoot_torsion (T := T) k') hw
    rw [hu]

/-- Equal positive magnitudes have equal roots of unity. -/
theorem posRoot_eq (k k' : Fin F.twins) (h : F.posMagnitude (T := T) k =
      F.posMagnitude (T := T) k') :
    F.posRoot (T := T) k = F.posRoot (T := T) k' := by
  have h' := (F.posMagnitude_eq_iff k k').mp h
  have hJ : transport T.π T.γ (F.posWeight (T := T) k) =
    transport T.π T.γ (F.posWeight (T := T) k') := by
    rw [(F.posWeight_spec (T := T) k).2, (F.posWeight_spec (T := T) k').2, h']
  have hw := T.transport_injective (F.posWeight_spec (T := T) k).1
    (F.posWeight_spec (T := T) k').1 hJ
  rw [F.posWeight_eq, F.posWeight_eq] at hw
  exact (purified_unique T.injective T.positive (F.posRoot_torsion (T := T) k)
    (F.posRoot_torsion (T := T) k') hw).2

open Classical in
/-- A function of the magnitude of `F`, read at the positive magnitudes and
multiplied by `ζ^d`. -/
def posProfile (d : ℕ) (P : ℂ → ℂ) (v : ℂ) : ℂ :=
  if h : ∃ k, F.posMagnitude (T := T) k = v then
    F.posRoot (T := T) h.choose ^ d * P (F.magnitude h.choose) else 0

theorem posProfile_smul (d : ℕ) (P : ℂ → ℂ) (ε : ℂ) :
    F.posProfile (T := T) d (ε • P) = ε • F.posProfile (T := T) d P := by
  classical
  funext v
  by_cases h : ∃ k, F.posMagnitude (T := T) k = v
  · simp only [posProfile, dite_eq_left h, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [posProfile, dite_eq_right h, Pi.smul_apply, smul_eq_mul, mul_zero]

/-- The profiles of the new phases. -/
theorem phaseProfile_pos (s a) (d : ℕ) :
    phaseProfile (fun s a k => F.posRoot (T := T) k * F.phase s a k)
      (F.posMagnitude (T := T)) s a d =
      F.posProfile (T := T) d (phaseProfile F.phase F.magnitude s a d) := by
  classical
  funext v
  unfold posProfile
  split_ifs with h
  · unfold phaseProfile
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have iff : F.posMagnitude (T := T) k = v ↔ F.magnitude k = F.magnitude h.choose := by
      have := F.posMagnitude_eq_iff (T := T) k h.choose
      rw [h.choose_spec] at this
      exact this
    by_cases hk : F.posMagnitude (T := T) k = v
    · rw [ite_eq_left hk, ite_eq_left (iff.mp hk), mul_pow,
        F.posRoot_eq k h.choose (hk.trans h.choose_spec.symm)]
    · rw [ite_eq_right hk, ite_eq_right (fun h' => hk (iff.mpr h')), mul_zero]
  · unfold phaseProfile
    exact Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => absurd ⟨k, hk⟩ h

/-- **The normal form of the purification, with positive magnitudes.** -/
@[reducible] def positiveForm : NormalForm B where
  bits := F.bits
  order := F.order
  twins := F.twins
  order_pos := F.order_pos
  twins_pos := F.twins_pos
  colour := F.colour
  scale := F.posScale (T := T)
  scale_ne_zero := isPurified_ne_zero T.π T.positive (F.posScale_spec (T := T)).1
  coupling := F.posCoupling (T := T)
  coupling_ne_zero j := isPurified_ne_zero T.π T.positive (F.posCoupling_spec (T := T) j).1
  coupling_pow_four_ne_one j := by
    intro h
    have hκ := (F.posCoupling_spec (T := T) j).1
    have h' := congrArg (transport T.π T.γ) h
    rw [transport_pow T.injective T.positive hκ, (F.posCoupling_spec (T := T) j).2,
      transport_isOfFinOrder T.injective T.positive IsOfFinOrder.one] at h'
    exact F.coupling_pow_four_ne_one j h'
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  hadamard_symm := F.hadamard_symm
  magnitude := F.posMagnitude (T := T)
  magnitude_reduced := by
    refine ⟨F.posMagnitude_ne_zero (T := T), fun k l h => ?_⟩
    have hq : 0 < ((T.π (F.posExponent (T := T) k) : ℚˣ) : ℚ) /
        ((T.π (F.posExponent (T := T) l) : ℚˣ) : ℚ) := div_pos (T.positive _) (T.positive _)
    have h1 := eq_one_of_pos_of_isOfFinOrder hq (by unfold posMagnitude at h; push_cast; exact h)
    unfold posMagnitude
    rw [div_eq_one_iff_eq (T.positive _).ne'] at h1
    rw [h1]
  phase s a k := F.posRoot (T := T) k * F.phase s a k
  phase_root s a k := (F.posRoot_torsion (T := T) k).mul (F.phase_root s a k)
  entry s a k s' a' k' := by
    set P := F.posScale (T := T)
    set Gr := gridFactor (F.posCoupling (T := T)) s s'
    set Z := F.hadamard a a' * F.phase s a k * F.phase s' a' k'
    set W := F.posWeight (T := T) k
    set W' := F.posWeight (T := T) k'
    have hZ : IsOfFinOrder Z :=
      ((F.hadamard_isRootHadamard.1 a a').mul (F.phase_root s a k)).mul (F.phase_root s' a' k')
    have hP := (F.posScale_spec (T := T)).1
    have hG := transport_gridFactor T (F.posCoupling (T := T))
      (fun j => (F.posCoupling_spec j).1) s s'
    have hW := (F.posWeight_spec (T := T) k).1
    have hW' := (F.posWeight_spec (T := T) k').1
    have hZp := isPurified_of_isOfFinOrder T.π hZ
    have hRHS : P * Gr * F.hadamard a a' * F.posMagnitude (T := T) k * F.posMagnitude (T := T) k' *
        (F.posRoot (T := T) k * F.phase s a k) * (F.posRoot (T := T) k' * F.phase s' a' k') =
        P * Gr * Z * W * W' := by
      simp only [W, W', Z, F.posWeight_eq]
      ring
    rw [hRHS]
    have p1 := isPurified_mul T.π hP hG.1
    have p2 := isPurified_mul T.π p1 hZp
    have p3 := isPurified_mul T.π p2 hW
    apply T.transport_injective (T.purified _ _) (isPurified_mul T.π p3 hW')
    rw [T.entry, F.entry, transport_mul T.injective T.positive p3 hW',
      transport_mul T.injective T.positive p2 hW, transport_mul T.injective T.positive p1 hZp,
      transport_mul T.injective T.positive hP hG.1, hG.2, (F.posScale_spec (T := T)).2,
      (F.posWeight_spec (T := T) k).2, (F.posWeight_spec (T := T) k').2,
      transport_isOfFinOrder T.injective T.positive hZ]
    have hc := F.magnitude_reduced.1 F.firstTwin
    have hcp : (fun j => transport T.π T.γ (F.posCoupling (T := T) j)) = F.coupling :=
      funext fun j => (F.posCoupling_spec (T := T) j).2
    rw [hcp]
    simp only [Z]
    field_simp
  profileLaw d := by
    obtain ⟨π, hπ⟩ := F.profileLaw d
    refine ⟨F.posProfile (T := T) d π, fun a => ?_⟩
    obtain ⟨ε, hε, h⟩ := hπ a
    exact ⟨ε, hε, by rw [F.phaseProfile_pos, h, F.posProfile_smul]⟩
  signLaw d := by
    obtain ⟨b, hb⟩ := F.signLaw d
    refine ⟨b, fun s a => ?_⟩
    rw [F.phaseProfile_pos, F.phaseProfile_pos, hb s a, F.posProfile_smul]

end NormalForm

end Positive

end SymPlGH.Paper
