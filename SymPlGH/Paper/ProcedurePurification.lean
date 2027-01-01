module

public import SymPlGH.Paper.Choices.Defs
public import SymPlGH.Paper.NormalForm.Defs
public import SymPlGH.Structure.Sheet.Normalize

/-!
# Purification preserves normal forms

Let `A` and `B` be zero-free tables with the same multiplicative relations
(`SameRelations`): a product of integral powers of entries is a root of
unity for one table exactly when it is for the other, with the same value.
This is the case when `B` is a purification of `A` (`IsPurification`).

The numbers `ζ ∏ A(x, y)^{v(x, y)}` with `ζ` a root of unity form a group
`Γ̂_A`, and `ζ ∏ A^v ↦ ζ ∏ B^v` is a well-defined injective homomorphism
`σ : Γ̂_A → Γ̂_B` that fixes the roots of unity and sends a number to a root
of unity only if it is one (`transfer`). The scalar, the couplings and the
magnitudes of a normal form of `A`, once one magnitude on each side is made
`1` by a scalar move, lie in `Γ̂_A`: they are quotients of entries times roots
of unity. Applying `σ` to them, and keeping the colours, the Hadamard factor
and the phases, gives a normal form of `B` (`NormalForm.transfer`). The
profiles are the same, the component at a magnitude `ρ` becoming the
component at `σ(ρ)`. Since the relation is symmetric, `A` has a normal form
exactly when `B` has one (`hasNormalForm_iff_of_sameRelations`, and
`hasNormalForm_iff_of_isPurification` for a purification of a block). The
same holds for bipartite normal forms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Paper.Choices SymPlGH.Structure SymPlGH.Structure.Grid
open scoped BigOperators

variable {l r : ℕ}

/-! ### The transfer map -/

section Transfer

variable {A B : Fin l → Fin r → ℂ}

/-- The group `Γ̂_A`: roots of unity times products of integral powers of
entries. -/
def InGroup (A : Fin l → Fin r → ℂ) (z : ℂ) : Prop :=
  ∃ (v : Fin l → Fin r → ℤ) (ζ : ℂ), IsOfFinOrder ζ ∧ z = ζ * entryProduct A v

open Classical in
/-- **The transfer `σ : Γ̂_A → Γ̂_B`**, `ζ ∏ A^v ↦ ζ ∏ B^v` (zero outside `Γ̂_A`). -/
def transfer (A B : Fin l → Fin r → ℂ) (z : ℂ) : ℂ :=
  if h : InGroup A z then h.choose_spec.choose * entryProduct B h.choose else 0

variable (hA : ∀ x y, A x y ≠ 0) (hB : ∀ x y, B x y ≠ 0) (h : SameRelations A B)
include hA hB h

theorem transfer_spec {v : Fin l → Fin r → ℤ} {ζ : ℂ} (hζ : IsOfFinOrder ζ) :
    transfer A B (ζ * entryProduct A v) = ζ * entryProduct B v := by
  have hin : InGroup A (ζ * entryProduct A v) := ⟨v, ζ, hζ, rfl⟩
  unfold transfer
  rw [dite_eq_left hin]
  obtain ⟨hζ', e⟩ := hin.choose_spec.choose_spec
  set v' := hin.choose
  set ζ' := hin.choose_spec.choose
  have hζ0 := hζ.isUnit.ne_zero
  have hζ'0 := hζ'.isUnit.ne_zero
  -- `A^{v' - v} = ζ/ζ'`, a root of unity
  have eA : entryProduct A (v' - v) = ζ / ζ' := by
    rw [entryProduct_sub hA, div_eq_div_iff (entryProduct_ne_zero hA v) hζ'0]
    linear_combination -e
  have tA : IsOfFinOrder (entryProduct A (v' - v)) := by rw [eA]; exact tors_div hζ hζ'
  have eB : entryProduct B (v' - v) = ζ / ζ' := by rw [← (h (v' - v)).2 tA, eA]
  rw [entryProduct_sub hB, div_eq_div_iff (entryProduct_ne_zero hB v) hζ'0] at eB
  linear_combination eB

omit hB h in
theorem inGroup_mul {z w : ℂ} (hz : InGroup A z) (hw : InGroup A w) : InGroup A (z * w) := by
  obtain ⟨v, ζ, hζ, rfl⟩ := hz
  obtain ⟨v', ζ', hζ', rfl⟩ := hw
  exact ⟨v + v', ζ * ζ', hζ.mul hζ', by rw [entryProduct_add hA]; ring⟩

omit hB h in
theorem inGroup_inv {z : ℂ} (hz : InGroup A z) : InGroup A z⁻¹ := by
  obtain ⟨v, ζ, hζ, rfl⟩ := hz
  exact ⟨-v, ζ⁻¹, tors_inv hζ, by rw [entryProduct_neg hA, mul_inv]⟩

omit hB h in
theorem inGroup_div {z w : ℂ} (hz : InGroup A z) (hw : InGroup A w) : InGroup A (z / w) := by
  rw [div_eq_mul_inv]; exact inGroup_mul hA hz (inGroup_inv hA hw)

omit hA hB h in
theorem inGroup_torsion {ζ : ℂ} (hζ : IsOfFinOrder ζ) : InGroup A ζ :=
  ⟨0, ζ, hζ, by rw [entryProduct_zero, mul_one]⟩

omit hA hB h in
theorem inGroup_entry (x : Fin l) (y : Fin r) : InGroup A (A x y) :=
  ⟨unitVector x y, 1, IsOfFinOrder.one, by rw [entryProduct_unitVector, one_mul]⟩

theorem transfer_mul {z w : ℂ} (hz : InGroup A z) (hw : InGroup A w) :
    transfer A B (z * w) = transfer A B z * transfer A B w := by
  obtain ⟨v, ζ, hζ, rfl⟩ := hz
  obtain ⟨v', ζ', hζ', rfl⟩ := hw
  have e : ζ * entryProduct A v * (ζ' * entryProduct A v') =
    (ζ * ζ') * entryProduct A (v + v') := by
    rw [entryProduct_add hA]; ring
  rw [e, transfer_spec hA hB h (hζ.mul hζ'), transfer_spec hA hB h hζ, transfer_spec hA hB h hζ',
    entryProduct_add hB]
  ring

theorem transfer_torsion {ζ : ℂ} (hζ : IsOfFinOrder ζ) : transfer A B ζ = ζ := by
  have := transfer_spec hA hB h (v := 0) hζ
  rwa [entryProduct_zero, mul_one, entryProduct_zero, mul_one] at this

theorem transfer_entry (x : Fin l) (y : Fin r) : transfer A B (A x y) = B x y := by
  have := transfer_spec hA hB h (v := unitVector x y) IsOfFinOrder.one
  rwa [one_mul, entryProduct_unitVector, one_mul, entryProduct_unitVector] at this

theorem transfer_ne_zero {z : ℂ} (hz : InGroup A z) : transfer A B z ≠ 0 := by
  obtain ⟨v, ζ, hζ, rfl⟩ := hz
  rw [transfer_spec hA hB h hζ]
  exact mul_ne_zero (hζ.isUnit.ne_zero) (entryProduct_ne_zero hB v)

theorem transfer_inv {z : ℂ} (hz : InGroup A z) : transfer A B z⁻¹ = (transfer A B z)⁻¹ := by
  have hz0 : z ≠ 0 := by
    obtain ⟨v, ζ, hζ, rfl⟩ := hz
    exact mul_ne_zero (hζ.isUnit.ne_zero) (entryProduct_ne_zero hA v)
  have e := transfer_mul hA hB h hz (inGroup_inv hA hz)
  rw [mul_inv_cancel₀ hz0, transfer_torsion hA hB h IsOfFinOrder.one] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem transfer_div {z w : ℂ} (hz : InGroup A z) (hw : InGroup A w) :
    transfer A B (z / w) = transfer A B z / transfer A B w := by
  rw [div_eq_mul_inv, transfer_mul hA hB h hz (inGroup_inv hA hw), transfer_inv hA hB h hw,
    div_eq_mul_inv]

/-- `σ` sends a number to a root of unity exactly when it is one. -/
theorem isOfFinOrder_transfer_iff {z : ℂ} (hz : InGroup A z) :
    IsOfFinOrder (transfer A B z) ↔ IsOfFinOrder z := by
  obtain ⟨v, ζ, hζ, rfl⟩ := hz
  rw [transfer_spec hA hB h hζ]
  have key : ∀ (w : ℂ), IsOfFinOrder (ζ * w) ↔ IsOfFinOrder w := fun w =>
    ⟨fun hw => by
      have e : ζ⁻¹ * (ζ * w) = w := by
        rw [← mul_assoc, inv_mul_cancel₀ (hζ.isUnit.ne_zero), one_mul]
      rw [← e]; exact (tors_inv hζ).mul hw, fun hw => hζ.mul hw⟩
  rw [key, key]
  exact (h v).1.symm

/-- `σ` is injective on `Γ̂_A`. -/
theorem transfer_injective {z w : ℂ} (hz : InGroup A z) (hw : InGroup A w)
    (e : transfer A B z = transfer A B w) : z = w := by
  have hq := inGroup_div hA hz hw
  have hw0 := transfer_ne_zero hA hB h hw
  have one : transfer A B (z / w) = 1 := by rw [transfer_div hA hB h hz hw, e, div_self hw0]
  have t : IsOfFinOrder (z / w) :=
    (isOfFinOrder_transfer_iff hA hB h hq).mp (by rw [one]; exact IsOfFinOrder.one)
  have := transfer_torsion hA hB h t
  rw [one] at this
  have hw0' : w ≠ 0 := by
    obtain ⟨v, ζ, hζ, rfl⟩ := hw
    exact mul_ne_zero (hζ.isUnit.ne_zero) (entryProduct_ne_zero hA v)
  exact (div_eq_one_iff_eq hw0').mp this.symm

theorem transfer_prod {n : Type} [Fintype n] (f : n → ℂ) (hf : ∀ i, InGroup A (f i)) :
    InGroup A (∏ i, f i) ∧ transfer A B (∏ i, f i) = ∏ i, transfer A B (f i) := by
  classical
  suffices H : ∀ s : Finset n, InGroup A (∏ i ∈ s, f i) ∧
      transfer A B (∏ i ∈ s, f i) = ∏ i ∈ s, transfer A B (f i) from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨inGroup_torsion IsOfFinOrder.one, transfer_torsion hA hB h IsOfFinOrder.one⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨inGroup_mul hA (hf i) ih.1, by rw [transfer_mul hA hB h (hf i) ih.1, ih.2]⟩

/-- The Ising factor is carried to the Ising factor of the transferred couplings. -/
theorem transfer_gridFactor {e : ℕ} (κ : Fin e → ℂ) (hκ : ∀ j, InGroup A (κ j))
    (s s' : Fin e → Fin 2) :
    InGroup A (gridFactor κ s s') ∧
      transfer A B (gridFactor κ s s') = gridFactor (fun j => transfer A B (κ j)) s s' := by
  have hf : ∀ ν, InGroup A (if s ν = s' ν then 1 else κ ν) := fun ν => by
    split_ifs
    · exact inGroup_torsion IsOfFinOrder.one
    · exact hκ ν
  obtain ⟨h1, h2⟩ := transfer_prod hA hB h _ hf
  refine ⟨h1, ?_⟩
  unfold gridFactor
  rw [h2]
  refine Finset.prod_congr rfl fun ν _ => ?_
  split_ifs
  · exact transfer_torsion hA hB h IsOfFinOrder.one
  · rfl

end Transfer

/-! ### Profiles under a change of magnitudes with the same pattern -/

section Profiles

variable {K : Type} [Field K] {e m t : ℕ}

open Classical in
/-- Reindex a function on magnitudes `g` to the magnitudes `g'`: the value at
`g' k` is the value at `g k` (zero away from the values of `g'`). -/
def reindexProfile (g g' : Fin t → K) (f : K → K) : K → K := fun r =>
  if h : ∃ k, g' k = r then f (g h.choose) else 0

theorem reindexProfile_smul (g g' : Fin t → K) (c : K) (f : K → K) :
    reindexProfile g g' (c • f) = c • reindexProfile g g' f := by
  classical
  funext r
  by_cases hr : ∃ k, g' k = r
  · simp only [reindexProfile, dite_eq_left hr, Pi.smul_apply, smul_eq_mul]
  · simp only [reindexProfile, dite_eq_right hr, Pi.smul_apply, smul_eq_mul, mul_zero]

theorem phaseProfile_reindex (θ : (Fin e → Fin 2) → Fin m → Fin t → K) {g g' : Fin t → K}
    (hg : ∀ k l, g' k = g' l ↔ g k = g l) (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) :
    phaseProfile θ g' s a d = reindexProfile g g' (phaseProfile θ g s a d) := by
  classical
  funext r
  unfold reindexProfile phaseProfile
  split_ifs with hr
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : (g' k = r ↔ g k = g hr.choose) := by
      constructor
      · intro hk; exact (hg k _).mp (hk.trans hr.choose_spec.symm)
      · intro hk; exact ((hg k _).mpr hk).trans hr.choose_spec
    by_cases hk : g' k = r
    · rw [ite_eq_left hk, ite_eq_left (e1.mp hk)]
    · rw [ite_eq_right hk, ite_eq_right (mt e1.mpr hk)]
  · push Not at hr
    exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (hr k)]

theorem profileLaw_reindex {θ : (Fin e → Fin 2) → Fin m → Fin t → K} {g g' : Fin t → K}
    (hg : ∀ k l, g' k = g' l ↔ g k = g l) (law : ProfileLaw θ g) : ProfileLaw θ g' := by
  intro d
  obtain ⟨π, hπ⟩ := law d
  refine ⟨reindexProfile g g' π, fun a => ?_⟩
  obtain ⟨ε, hε, e⟩ := hπ a
  exact ⟨ε, hε, by rw [phaseProfile_reindex θ hg, e, reindexProfile_smul]⟩

theorem signLaw_reindex {θ : (Fin e → Fin 2) → Fin m → Fin t → K} {g g' : Fin t → K}
    (hg : ∀ k l, g' k = g' l ↔ g k = g l) (law : SignLaw θ g) : SignLaw θ g' := by
  intro d
  obtain ⟨b, hb⟩ := law d
  refine ⟨b, fun s a => ?_⟩
  rw [phaseProfile_reindex θ hg, phaseProfile_reindex θ hg, hb, reindexProfile_smul]

end Profiles

/-! ### Normal forms -/

end SymPlGH.Paper.Procedure

namespace SymPlGH.Paper.NormalForm

open SymPlGH.Paper.Choices SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Procedure

variable {q : ℕ} {A B : Fin q → Fin q → ℂ}

variable (F : SymPlGH.Paper.NormalForm A)

/-- The colour with the given triple. -/
abbrev purCol (s : Fin F.bits → Fin 2) (a : Fin F.order) (k : Fin F.twins) : Fin q :=
  F.colour.symm (s, a, k)

/-- The base twin number. -/
def purTwin : Fin F.twins := ⟨0, F.twins_pos⟩

/-- The base index. -/
def purIndex : Fin F.order := ⟨0, F.order_pos⟩

theorem purPhase_ne_zero (s a k) : F.phase s a k ≠ 0 := (F.phase_root s a k).isUnit.ne_zero

theorem purHadamard_ne_zero (a b) : F.hadamard a b ≠ 0 :=
  (F.hadamard_isRootHadamard.1 a b).isUnit.ne_zero

theorem purMagnitude_ne_zero (k) : F.magnitude k ≠ 0 := F.magnitude_reduced.1 k

/-- The Ising factor at the bit vector with the single bit `j` against `0`. -/
theorem purGridFactor_single {e : ℕ} (κ : Fin e → ℂ) (j : Fin e) :
    gridFactor κ (Pi.single j 1) 0 = κ j := by
  unfold gridFactor
  rw [Finset.prod_eq_single j]
  · simp
  · intro ν _ hν; simp [hν]
  · simp

/-- The normalised magnitude `ρ_k/ρ_{k₀}`. -/
def purMagnitude (k : Fin F.twins) : ℂ := F.magnitude k / F.magnitude F.purTwin

/-- The normalised scalar `λ ρ_{k₀}²`. -/
def purScale : ℂ := F.scale * F.magnitude F.purTwin ^ 2

theorem purEntry (s a k s' a' k') :
    A (F.purCol s a k) (F.purCol s' a' k') =
      F.purScale * gridFactor F.coupling s s' * F.hadamard a a' * F.purMagnitude k *
        F.purMagnitude k' * F.phase s a k * F.phase s' a' k' := by
  rw [F.entry]
  unfold purScale purMagnitude
  field_simp [F.purMagnitude_ne_zero F.purTwin]

section InGroup

variable (hA : ∀ x y, A x y ≠ 0) (hB : ∀ x y, B x y ≠ 0) (h : SameRelations A B)
include hA hB h

omit hB h in
theorem purMagnitude_inGroup (k : Fin F.twins) : InGroup A (F.purMagnitude k) := by
  have e : F.purMagnitude k =
      A (F.purCol 0 F.purIndex k) (F.purCol 0 F.purIndex F.purTwin) / A
        (F.purCol 0 F.purIndex F.purTwin) (F.purCol 0 F.purIndex F.purTwin) *
        (F.phase 0 F.purIndex F.purTwin / F.phase 0 F.purIndex k) := by
    rw [F.entry, F.entry]
    unfold purMagnitude
    simp only [gridFactor_self]
    field_simp [F.purMagnitude_ne_zero, F.purPhase_ne_zero, F.purHadamard_ne_zero, F.scale_ne_zero]
  rw [e]
  exact inGroup_mul hA (inGroup_div hA (inGroup_entry _ _) (inGroup_entry _ _))
    (inGroup_torsion (tors_div (F.phase_root _ _ _) (F.phase_root _ _ _)))

omit hB h in
theorem purScale_inGroup : InGroup A F.purScale := by
  have e : F.purScale = A (F.purCol 0 F.purIndex F.purTwin) (F.purCol 0 F.purIndex F.purTwin) /
      (F.hadamard F.purIndex F.purIndex * F.phase 0 F.purIndex F.purTwin ^ 2) := by
    rw [F.entry]
    unfold purScale
    simp only [gridFactor_self]
    field_simp [F.purPhase_ne_zero, F.purHadamard_ne_zero]
  rw [e]
  exact inGroup_div hA (inGroup_entry _ _)
    (inGroup_torsion ((F.hadamard_isRootHadamard.1 _ _).mul (F.phase_root _ _ _).pow))

omit hB h in
theorem purCoupling_inGroup (j : Fin F.bits) : InGroup A (F.coupling j) := by
  have e : F.coupling j =
      A (F.purCol (Pi.single j 1) F.purIndex F.purTwin) (F.purCol 0 F.purIndex F.purTwin) /
          A (F.purCol 0 F.purIndex F.purTwin) (F.purCol 0 F.purIndex F.purTwin) *
        (F.phase 0 F.purIndex F.purTwin / F.phase (Pi.single j 1) F.purIndex F.purTwin) := by
    rw [F.entry, F.entry, purGridFactor_single, gridFactor_self]
    field_simp [F.purMagnitude_ne_zero, F.purPhase_ne_zero, F.purHadamard_ne_zero, F.scale_ne_zero]
  rw [e]
  exact inGroup_mul hA (inGroup_div hA (inGroup_entry _ _) (inGroup_entry _ _))
    (inGroup_torsion (tors_div (F.phase_root _ _ _) (F.phase_root _ _ _)))

/-- `σ` keeps the pattern of equal magnitudes. -/
theorem purTransfer_pattern (k l : Fin F.twins) :
    Procedure.transfer A B (F.purMagnitude k) = Procedure.transfer A B (F.purMagnitude l) ↔
      F.magnitude k = F.magnitude l := by
  constructor
  · intro e
    have := transfer_injective hA hB h (F.purMagnitude_inGroup hA k)
      (F.purMagnitude_inGroup hA l) e
    unfold purMagnitude at this
    exact (F.purMagnitude_ne_zero _).isUnit.div_left_inj.mp this
  · intro e; unfold purMagnitude; rw [e]

/-- **A normal form carried across `σ`.** The scalar, couplings and normalised
magnitudes are transferred; colours, Hadamard factor and phases are kept. -/
def transferForm : SymPlGH.Paper.NormalForm B where
  bits := F.bits
  order := F.order
  twins := F.twins
  order_pos := F.order_pos
  twins_pos := F.twins_pos
  colour := F.colour
  scale := Procedure.transfer A B F.purScale
  scale_ne_zero := transfer_ne_zero hA hB h (F.purScale_inGroup hA)
  coupling := fun j => Procedure.transfer A B (F.coupling j)
  coupling_ne_zero := fun j => transfer_ne_zero hA hB h (F.purCoupling_inGroup hA j)
  coupling_pow_four_ne_one := fun j e4 => by
    have hc := F.purCoupling_inGroup hA j
    have hc4 : InGroup A (F.coupling j ^ 4) := by
      rw [pow_succ, pow_succ, pow_succ, pow_one]
      exact inGroup_mul hA (inGroup_mul hA (inGroup_mul hA hc hc) hc) hc
    have t : Procedure.transfer A B (F.coupling j ^ 4) = transfer A B 1 := by
      rw [transfer_torsion hA hB h IsOfFinOrder.one, ← e4, pow_succ, pow_succ, pow_succ, pow_one,
        pow_succ, pow_succ, pow_succ, pow_one,
        transfer_mul hA hB h (inGroup_mul hA (inGroup_mul hA hc hc) hc) hc,
        transfer_mul hA hB h (inGroup_mul hA hc hc) hc, transfer_mul hA hB h hc hc]
    exact F.coupling_pow_four_ne_one j
      (transfer_injective hA hB h hc4 (inGroup_torsion IsOfFinOrder.one) t)
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  hadamard_symm := F.hadamard_symm
  magnitude := fun k => Procedure.transfer A B (F.purMagnitude k)
  magnitude_reduced := by
    refine ⟨fun k => transfer_ne_zero hA hB h (F.purMagnitude_inGroup hA k), fun k k' ht => ?_⟩
    have hk := F.purMagnitude_inGroup hA k
    have hk' := F.purMagnitude_inGroup hA k'
    rw [← transfer_div hA hB h hk hk', isOfFinOrder_transfer_iff hA hB h
      (inGroup_div hA hk hk')] at ht
    have hm : F.magnitude k / F.magnitude k' = F.purMagnitude k / F.purMagnitude k' := by
      unfold purMagnitude
      rw [div_div_div_cancel_right₀ (F.purMagnitude_ne_zero F.purTwin)]
    rw [← hm] at ht
    have e := F.magnitude_reduced.2 k k' ht
    show Procedure.transfer A B (F.purMagnitude k) = Procedure.transfer A B (F.purMagnitude k')
    unfold purMagnitude
    rw [e]
  phase := F.phase
  phase_root := F.phase_root
  entry := by
    intro s a k s' a' k'
    rw [← transfer_entry hA hB h, F.purEntry]
    have hS := F.purScale_inGroup hA
    have hG := transfer_gridFactor hA hB h F.coupling (F.purCoupling_inGroup hA) s s'
    have hH := inGroup_torsion (A := A) (F.hadamard_isRootHadamard.1 a a')
    have hk := F.purMagnitude_inGroup hA k
    have hk' := F.purMagnitude_inGroup hA k'
    have hp := inGroup_torsion (A := A) (F.phase_root s a k)
    have hp' := inGroup_torsion (A := A) (F.phase_root s' a' k')
    have m : ∀ {z w : ℂ}, InGroup A z → InGroup A w → InGroup A (z * w) :=
      fun hz hw => inGroup_mul hA hz hw
    rw [transfer_mul hA hB h (m (m (m (m (m hS hG.1) hH) hk) hk') hp) hp',
      transfer_mul hA hB h (m (m (m (m hS hG.1) hH) hk) hk') hp,
      transfer_mul hA hB h (m (m (m hS hG.1) hH) hk) hk',
      transfer_mul hA hB h (m (m hS hG.1) hH) hk,
      transfer_mul hA hB h (m hS hG.1) hH,
      transfer_mul hA hB h hS hG.1, hG.2,
      transfer_torsion hA hB h (F.hadamard_isRootHadamard.1 a a'),
      transfer_torsion hA hB h (F.phase_root s a k),
      transfer_torsion hA hB h (F.phase_root s' a' k')]
  profileLaw := profileLaw_reindex (F.purTransfer_pattern hA hB h) F.profileLaw
  signLaw := signLaw_reindex (F.purTransfer_pattern hA hB h) F.signLaw

end InGroup

end SymPlGH.Paper.NormalForm

namespace SymPlGH.Paper.BipartiteNormalForm

open SymPlGH.Paper.Choices SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Procedure

variable {l r : ℕ} {A B : Fin l → Fin r → ℂ}

variable (F : SymPlGH.Paper.BipartiteNormalForm A)

/-- The row with the given triple. -/
abbrev purRow (s : Fin F.bits → Fin 2) (a : Fin F.order) (k : Fin F.rowTwins) : Fin l :=
  F.rowColour.symm (s, a, k)

/-- The column with the given triple. -/
abbrev purCol (s : Fin F.bits → Fin 2) (a : Fin F.order) (k : Fin F.colTwins) : Fin r :=
  F.colColour.symm (s, a, k)

/-- The base twin numbers and index. -/
def purRowTwin : Fin F.rowTwins := ⟨0, F.rowTwins_pos⟩
def purColTwin : Fin F.colTwins := ⟨0, F.colTwins_pos⟩
def purIndex : Fin F.order := ⟨0, F.order_pos⟩

theorem purRowPhase_ne_zero (s a k) : F.rowPhase s a k ≠ 0 :=
  (F.rowPhase_root s a k).isUnit.ne_zero
theorem purColPhase_ne_zero (s a k) : F.colPhase s a k ≠ 0 :=
  (F.colPhase_root s a k).isUnit.ne_zero
theorem purHadamard_ne_zero (a b) : F.hadamard a b ≠ 0 :=
  (F.hadamard_isRootHadamard.1 a b).isUnit.ne_zero
theorem purRowMagnitude_ne_zero (k) : F.rowMagnitude k ≠ 0 := F.rowMagnitude_reduced.1 k
theorem purColMagnitude_ne_zero (k) : F.colMagnitude k ≠ 0 := F.colMagnitude_reduced.1 k

/-- The normalised magnitudes and scalar. -/
def purRowMagnitude (k : Fin F.rowTwins) : ℂ := F.rowMagnitude k / F.rowMagnitude F.purRowTwin
def purColMagnitude (k : Fin F.colTwins) : ℂ := F.colMagnitude k / F.colMagnitude F.purColTwin
def purScale : ℂ := F.scale * F.rowMagnitude F.purRowTwin * F.colMagnitude F.purColTwin

theorem purEntry (s a k s' a' k') :
    A (F.purRow s a k) (F.purCol s' a' k') =
      F.purScale * gridFactor F.coupling s s' * F.hadamard a a' * F.purRowMagnitude k *
        F.purColMagnitude k' * F.rowPhase s a k * F.colPhase s' a' k' := by
  rw [F.entry]
  unfold purScale purRowMagnitude purColMagnitude
  field_simp [F.purRowMagnitude_ne_zero F.purRowTwin, F.purColMagnitude_ne_zero F.purColTwin]

section InGroup

variable (hA : ∀ x y, A x y ≠ 0) (hB : ∀ x y, B x y ≠ 0) (h : SameRelations A B)
include hA hB h

omit hB h in
theorem purRowMagnitude_inGroup (k : Fin F.rowTwins) : InGroup A (F.purRowMagnitude k) := by
  have e : F.purRowMagnitude k =
      A (F.purRow 0 F.purIndex k) (F.purCol 0 F.purIndex F.purColTwin) /
          A (F.purRow 0 F.purIndex F.purRowTwin) (F.purCol 0 F.purIndex F.purColTwin) *
        (F.rowPhase 0 F.purIndex F.purRowTwin / F.rowPhase 0 F.purIndex k) := by
    rw [F.entry, F.entry]
    unfold purRowMagnitude
    simp only [gridFactor_self]
    field_simp [F.purRowMagnitude_ne_zero, F.purColMagnitude_ne_zero, F.purRowPhase_ne_zero,
      F.purColPhase_ne_zero, F.purHadamard_ne_zero, F.scale_ne_zero]
  rw [e]
  exact inGroup_mul hA (inGroup_div hA (inGroup_entry _ _) (inGroup_entry _ _))
    (inGroup_torsion (tors_div (F.rowPhase_root _ _ _) (F.rowPhase_root _ _ _)))

omit hB h in
theorem purColMagnitude_inGroup (k : Fin F.colTwins) : InGroup A (F.purColMagnitude k) := by
  have e : F.purColMagnitude k =
      A (F.purRow 0 F.purIndex F.purRowTwin) (F.purCol 0 F.purIndex k) /
          A (F.purRow 0 F.purIndex F.purRowTwin) (F.purCol 0 F.purIndex F.purColTwin) *
        (F.colPhase 0 F.purIndex F.purColTwin / F.colPhase 0 F.purIndex k) := by
    rw [F.entry, F.entry]
    unfold purColMagnitude
    simp only [gridFactor_self]
    field_simp [F.purRowMagnitude_ne_zero, F.purColMagnitude_ne_zero, F.purRowPhase_ne_zero,
      F.purColPhase_ne_zero, F.purHadamard_ne_zero, F.scale_ne_zero]
  rw [e]
  exact inGroup_mul hA (inGroup_div hA (inGroup_entry _ _) (inGroup_entry _ _))
    (inGroup_torsion (tors_div (F.colPhase_root _ _ _) (F.colPhase_root _ _ _)))

omit hB h in
theorem purScale_inGroup : InGroup A F.purScale := by
  have e : F.purScale = A (F.purRow 0 F.purIndex F.purRowTwin)
    (F.purCol 0 F.purIndex F.purColTwin) /
      (F.hadamard F.purIndex F.purIndex * F.rowPhase 0 F.purIndex F.purRowTwin *
        F.colPhase 0 F.purIndex F.purColTwin) := by
    rw [F.entry]
    unfold purScale
    simp only [gridFactor_self]
    field_simp [F.purRowPhase_ne_zero, F.purColPhase_ne_zero, F.purHadamard_ne_zero]
  rw [e]
  exact inGroup_div hA (inGroup_entry _ _) (inGroup_torsion
    (((F.hadamard_isRootHadamard.1 _ _).mul (F.rowPhase_root _ _ _)).mul (F.colPhase_root _ _ _)))

omit hB h in
theorem purCoupling_inGroup (j : Fin F.bits) : InGroup A (F.coupling j) := by
  have e : F.coupling j =
      A (F.purRow (Pi.single j 1) F.purIndex F.purRowTwin) (F.purCol 0 F.purIndex F.purColTwin) /
          A (F.purRow 0 F.purIndex F.purRowTwin) (F.purCol 0 F.purIndex F.purColTwin) *
        (F.rowPhase 0 F.purIndex F.purRowTwin / F.rowPhase (Pi.single j 1) F.purIndex
          F.purRowTwin) := by
    rw [F.entry, F.entry, NormalForm.purGridFactor_single, gridFactor_self]
    field_simp [F.purRowMagnitude_ne_zero, F.purColMagnitude_ne_zero, F.purRowPhase_ne_zero,
      F.purColPhase_ne_zero, F.purHadamard_ne_zero, F.scale_ne_zero]
  rw [e]
  exact inGroup_mul hA (inGroup_div hA (inGroup_entry _ _) (inGroup_entry _ _))
    (inGroup_torsion (tors_div (F.rowPhase_root _ _ _) (F.rowPhase_root _ _ _)))

theorem purRowTransfer_pattern (k k' : Fin F.rowTwins) :
    Procedure.transfer A B (F.purRowMagnitude k) = Procedure.transfer A B (F.purRowMagnitude k') ↔
      F.rowMagnitude k = F.rowMagnitude k' := by
  constructor
  · intro e
    have := transfer_injective hA hB h (F.purRowMagnitude_inGroup hA k)
      (F.purRowMagnitude_inGroup hA k') e
    unfold purRowMagnitude at this
    exact (F.purRowMagnitude_ne_zero _).isUnit.div_left_inj.mp this
  · intro e; unfold purRowMagnitude; rw [e]

theorem purColTransfer_pattern (k k' : Fin F.colTwins) :
    Procedure.transfer A B (F.purColMagnitude k) = Procedure.transfer A B (F.purColMagnitude k') ↔
      F.colMagnitude k = F.colMagnitude k' := by
  constructor
  · intro e
    have := transfer_injective hA hB h (F.purColMagnitude_inGroup hA k)
      (F.purColMagnitude_inGroup hA k') e
    unfold purColMagnitude at this
    exact (F.purColMagnitude_ne_zero _).isUnit.div_left_inj.mp this
  · intro e; unfold purColMagnitude; rw [e]

theorem purReduced_of {t : ℕ} {ρ' : Fin t → ℂ} (hin : ∀ k, InGroup A (ρ' k))
    (hρ : ∀ k k', IsOfFinOrder (ρ' k / ρ' k') → ρ' k = ρ' k') :
    MagnitudesReduced (fun k => Procedure.transfer A B (ρ' k)) := by
  refine ⟨fun k => transfer_ne_zero hA hB h (hin k), fun k k' ht => ?_⟩
  rw [← transfer_div hA hB h (hin k) (hin k'),
    isOfFinOrder_transfer_iff hA hB h (inGroup_div hA (hin k) (hin k'))] at ht
  simp only [hρ k k' ht]

omit hA hB h in
theorem pur_row_reduced (k k' : Fin F.rowTwins)
    (ht : IsOfFinOrder (F.purRowMagnitude k / F.purRowMagnitude k')) :
    F.purRowMagnitude k = F.purRowMagnitude k' := by
  have hm : F.rowMagnitude k / F.rowMagnitude k' = F.purRowMagnitude k / F.purRowMagnitude k' := by
    unfold purRowMagnitude; rw [div_div_div_cancel_right₀ (F.purRowMagnitude_ne_zero _)]
  rw [← hm] at ht
  unfold purRowMagnitude; rw [F.rowMagnitude_reduced.2 k k' ht]

omit hA hB h in
theorem pur_col_reduced (k k' : Fin F.colTwins)
    (ht : IsOfFinOrder (F.purColMagnitude k / F.purColMagnitude k')) :
    F.purColMagnitude k = F.purColMagnitude k' := by
  have hm : F.colMagnitude k / F.colMagnitude k' = F.purColMagnitude k / F.purColMagnitude k' := by
    unfold purColMagnitude; rw [div_div_div_cancel_right₀ (F.purColMagnitude_ne_zero _)]
  rw [← hm] at ht
  unfold purColMagnitude; rw [F.colMagnitude_reduced.2 k k' ht]

theorem purCoupling_pow_four (j : Fin F.bits) : Procedure.transfer A B (F.coupling j) ^ 4 ≠ 1 := by
  intro e4
  have hc := F.purCoupling_inGroup hA j
  have m : ∀ {z w : ℂ}, InGroup A z → InGroup A w → InGroup A (z * w) :=
    fun hz hw => inGroup_mul hA hz hw
  have hc4 : InGroup A (F.coupling j ^ 4) := by
    rw [pow_succ, pow_succ, pow_succ, pow_one]; exact m (m (m hc hc) hc) hc
  have t : Procedure.transfer A B (F.coupling j ^ 4) = Procedure.transfer A B 1 := by
    rw [transfer_torsion hA hB h IsOfFinOrder.one, ← e4, pow_succ, pow_succ, pow_succ, pow_one,
      pow_succ, pow_succ, pow_succ, pow_one,
      transfer_mul hA hB h (m (m hc hc) hc) hc, transfer_mul hA hB h (m hc hc) hc,
      transfer_mul hA hB h hc hc]
  exact F.coupling_pow_four_ne_one j
    (transfer_injective hA hB h hc4 (inGroup_torsion IsOfFinOrder.one) t)

/-- **A bipartite normal form carried across `σ`.** -/
def transferForm : SymPlGH.Paper.BipartiteNormalForm B where
  bits := F.bits
  order := F.order
  rowTwins := F.rowTwins
  colTwins := F.colTwins
  order_pos := F.order_pos
  rowTwins_pos := F.rowTwins_pos
  colTwins_pos := F.colTwins_pos
  rowColour := F.rowColour
  colColour := F.colColour
  scale := Procedure.transfer A B F.purScale
  scale_ne_zero := transfer_ne_zero hA hB h (F.purScale_inGroup hA)
  coupling := fun j => Procedure.transfer A B (F.coupling j)
  coupling_ne_zero := fun j => transfer_ne_zero hA hB h (F.purCoupling_inGroup hA j)
  coupling_pow_four_ne_one := F.purCoupling_pow_four hA hB h
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  rowMagnitude := fun k => Procedure.transfer A B (F.purRowMagnitude k)
  colMagnitude := fun k => Procedure.transfer A B (F.purColMagnitude k)
  rowMagnitude_reduced := purReduced_of hA hB h (F.purRowMagnitude_inGroup hA) F.pur_row_reduced
  colMagnitude_reduced := purReduced_of hA hB h (F.purColMagnitude_inGroup hA) F.pur_col_reduced
  rowPhase := F.rowPhase
  colPhase := F.colPhase
  rowPhase_root := F.rowPhase_root
  colPhase_root := F.colPhase_root
  entry := by
    intro s a k s' a' k'
    rw [← transfer_entry hA hB h, F.purEntry]
    have hS := F.purScale_inGroup hA
    have hG := transfer_gridFactor hA hB h F.coupling (F.purCoupling_inGroup hA) s s'
    have hH := inGroup_torsion (A := A) (F.hadamard_isRootHadamard.1 a a')
    have hk := F.purRowMagnitude_inGroup hA k
    have hk' := F.purColMagnitude_inGroup hA k'
    have hp := inGroup_torsion (A := A) (F.rowPhase_root s a k)
    have hp' := inGroup_torsion (A := A) (F.colPhase_root s' a' k')
    have m : ∀ {z w : ℂ}, InGroup A z → InGroup A w → InGroup A (z * w) :=
      fun hz hw => inGroup_mul hA hz hw
    rw [transfer_mul hA hB h (m (m (m (m (m hS hG.1) hH) hk) hk') hp) hp',
      transfer_mul hA hB h (m (m (m (m hS hG.1) hH) hk) hk') hp,
      transfer_mul hA hB h (m (m (m hS hG.1) hH) hk) hk',
      transfer_mul hA hB h (m (m hS hG.1) hH) hk,
      transfer_mul hA hB h (m hS hG.1) hH,
      transfer_mul hA hB h hS hG.1, hG.2,
      transfer_torsion hA hB h (F.hadamard_isRootHadamard.1 a a'),
      transfer_torsion hA hB h (F.rowPhase_root s a k),
      transfer_torsion hA hB h (F.colPhase_root s' a' k')]
  rowProfileLaw := profileLaw_reindex (F.purRowTransfer_pattern hA hB h) F.rowProfileLaw
  rowSignLaw := signLaw_reindex (F.purRowTransfer_pattern hA hB h) F.rowSignLaw
  colProfileLaw := profileLaw_reindex (F.purColTransfer_pattern hA hB h) F.colProfileLaw
  colSignLaw := signLaw_reindex (F.purColTransfer_pattern hA hB h) F.colSignLaw

end InGroup

end SymPlGH.Paper.BipartiteNormalForm

namespace SymPlGH.Paper.Procedure

open SymPlGH.Paper.Choices

variable {l r : ℕ}

/-- **Normal forms across equal relations.** Two zero-free tables with the same
multiplicative relations have a normal form together. -/
theorem hasNormalForm_iff_of_sameRelations {q : ℕ} {A B : Fin q → Fin q → ℂ}
    (hA : ∀ x y, A x y ≠ 0) (hB : ∀ x y, B x y ≠ 0) (h : SameRelations A B) :
    HasNormalForm A ↔ HasNormalForm B :=
  ⟨fun ⟨F⟩ => ⟨F.transferForm hA hB h⟩, fun ⟨F⟩ => ⟨F.transferForm hB hA (h.symm)⟩⟩

/-- **Bipartite normal forms across equal relations.** -/
theorem hasBipartiteNormalForm_iff_of_sameRelations {A B : Fin l → Fin r → ℂ}
    (hA : ∀ x y, A x y ≠ 0) (hB : ∀ x y, B x y ≠ 0) (h : SameRelations A B) :
    HasBipartiteNormalForm A ↔ HasBipartiteNormalForm B :=
  ⟨fun ⟨F⟩ => ⟨F.transferForm hA hB h⟩, fun ⟨F⟩ => ⟨F.transferForm hB hA (h.symm)⟩⟩

/-- **Purification preserves normal forms.** A block (no zero entry) has a
normal form exactly when a purification of it has one. -/
theorem hasNormalForm_iff_of_isPurification {q : ℕ} {A B : Fin q → Fin q → ℂ}
    (hA : ∀ x y, A x y ≠ 0) (h : IsPurification A B) : HasNormalForm A ↔ HasNormalForm B :=
  hasNormalForm_iff_of_sameRelations hA h.1 h.2.2

/-- **Purification preserves bipartite normal forms.** -/
theorem hasBipartiteNormalForm_iff_of_isPurification {A B : Fin l → Fin r → ℂ}
    (hA : ∀ x y, A x y ≠ 0) (h : IsPurification A B) :
    HasBipartiteNormalForm A ↔ HasBipartiteNormalForm B :=
  hasBipartiteNormalForm_iff_of_sameRelations hA h.1 h.2.2

/-- A zero entry is not excluded by a purification relation: `(0)` and `(2)`
have the same relations, `(2)` has a normal form and `(0)` has none. So the
block hypothesis `A ≠ 0` entrywise is needed above. -/
theorem sameRelations_zero_two :
    SameRelations (fun (_ : Fin 1) (_ : Fin 1) => (0 : ℂ)) (fun _ _ => 2) := by
  intro v
  have e : ∀ (c : ℂ), entryProduct (fun (_ : Fin 1) (_ : Fin 1) => c) v = c ^ (v 0 0) := by
    intro c; simp [entryProduct]
  rw [e, e]
  by_cases hv : v 0 0 = 0
  · simp [hv]
  · have h0 : (0 : ℂ) ^ v 0 0 = 0 := zero_zpow _ hv
    have h2 : ¬ IsOfFinOrder ((2 : ℂ) ^ v 0 0) := by
      intro ht
      have hn := SymPlGH.Structure.norm_tors ht
      rw [norm_zpow, Complex.norm_ofNat] at hn
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · exact (zpow_lt_one_of_neg₀ one_lt_two hlt).ne hn
      · exact (one_lt_zpow₀ one_lt_two hgt).ne' hn
    have nz : ¬ IsOfFinOrder (0 : ℂ) := fun ht => ht.isUnit.ne_zero rfl
    rw [h0]
    exact ⟨⟨fun ht => absurd ht nz, fun ht => absurd ht h2⟩, fun ht => absurd ht nz⟩

end SymPlGH.Paper.Procedure
