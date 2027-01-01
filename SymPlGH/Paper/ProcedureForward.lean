module

public import SymPlGH.Paper.ProcedurePurification
public import SymPlGH.Paper.ProcedureQuotient
public import SymPlGH.Paper.Choices.Producers

/-!
# Carrying a normal form forward to the purification and to the block without
magnitudes

Let `A` be a block with a normal form and `B` a purification of `A`.

* **Forward to the purification** (`NormalForm.forwardForm`): `B` has a normal
  form with the colours, bit vectors, indices, twin numbers, Hadamard factor
  of the form of `A`, with positive rational magnitudes, and with phases that
  differ from those of `A` by roots of unity depending on the magnitude of
  the twin only (`forwardForm_phase`, `forwardForm_magnitude`). The
  transfer `σ` of the scalar, couplings and magnitudes gives roots of unity
  times positive rationals; the roots of unity, the same for equal
  magnitudes, are moved into the phases.
* **Forward to the block without magnitudes** (`NormalForm.unitForm`): for
  any normal form, the block with the magnitudes of its colours divided out,
  `A(x, y)/(ρ_x ρ_y)`, has a normal form with the same data and every
  magnitude equal to one; its profiles are the sums of the components of
  the profiles of the form.

The bipartite versions are `BipartiteNormalForm.forwardForm` and
`BipartiteNormalForm.unitForm`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Paper.Choices SymPlGH.Structure SymPlGH.Structure.Grid
open scoped BigOperators

variable {l r : ℕ}

/-! ### Purified numbers -/

/-- A number of the group of a purified table is a root of unity times a
positive rational. -/
theorem InGroup.purified {B : Fin l → Fin r → ℂ}
    (hB : ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ B x y = φ * c) {w : ℂ}
    (hw : InGroup B w) : ∃ (τ : ℂ) (c : ℚ), IsOfFinOrder τ ∧ 0 < c ∧ w = τ * c := by
  choose φ c hφ hc hBe using hB
  obtain ⟨v, ζ, hζ, rfl⟩ := hw
  have eB : B = fun x y => φ x y * ((c x y : ℚ) : ℂ) := funext fun x => funext fun y => hBe x y
  refine ⟨ζ * entryProduct φ v, ∏ x, ∏ y, c x y ^ v x y, hζ.mul (entryProduct_isOfFinOrder hφ v),
    Finset.prod_pos fun x _ => Finset.prod_pos fun y _ => zpow_pos (hc x y) _, ?_⟩
  rw [eB, entryProduct_mul, mul_assoc]
  congr 1
  unfold entryProduct
  push_cast
  rfl

theorem transfer_inGroup {A B : Fin l → Fin r → ℂ} (hA : ∀ x y, A x y ≠ 0) (hB : ∀ x y, B x y ≠ 0)
    (h : SameRelations A B) {z : ℂ} (hz : InGroup A z) : InGroup B (transfer A B z) := by
  obtain ⟨v, ζ, hζ, rfl⟩ := hz
  rw [transfer_spec hA hB h hζ]
  exact ⟨v, ζ, hζ, rfl⟩

/-- A positive rational root of unity is one. -/
theorem eq_of_isOfFinOrder_div_rat {c c' : ℚ} (hc : 0 < c) (hc' : 0 < c')
    (h : IsOfFinOrder ((c : ℂ) / c')) : c = c' := by
  have n := norm_tors h
  rw [norm_div, Complex.norm_ratCast, Complex.norm_ratCast, abs_of_pos (by exact_mod_cast hc),
    abs_of_pos (by exact_mod_cast hc'), div_eq_one_iff_eq (by positivity)] at n
  exact_mod_cast n

/-! ### Merging the magnitudes -/

section Merge

variable {X : Type} [Fintype X] {e m : ℕ} (word : X → Fin e → Bool)
  (index : X → Fin m) (mag θ : X → ℂ)

open Classical in
/-- The profile with all its components added into the component `1`. -/
def mergeProfile (P : ℂ → ℂ) : ℂ → ℂ := fun v =>
  if v = 1 then ∑ v' ∈ Finset.univ.image mag, P v' else 0

theorem mergeProfile_smul (c : ℂ) (P : ℂ → ℂ) :
    mergeProfile mag (c • P) = c • mergeProfile mag P := by
  classical
  funext v
  by_cases hv : v = 1
  · simp [mergeProfile, hv, Finset.mul_sum]
  · simp [mergeProfile, hv]

theorem colourProfile_merge (s : Fin e → Bool) (a : Fin m) (d : ℕ) :
    colourProfile word index (fun _ => 1) θ s a d =
      mergeProfile mag (colourProfile word index mag θ s a d) := by
  classical
  funext v
  by_cases hv : v = 1
  · subst hv
    simp only [mergeProfile, ite_true, colourProfile, and_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (mag x)]
    · by_cases hc : word x = s ∧ index x = a
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2, rfl⟩]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)]
    · intro v _ hv'
      rw [ite_eq_right (fun h => hv' h.2.2.symm)]
    · intro h; exact absurd (Finset.mem_image_of_mem mag (Finset.mem_univ x)) h
  · simp only [mergeProfile, ite_eq_right hv, colourProfile]
    exact Finset.sum_eq_zero fun x _ => by rw [ite_eq_right (fun h => hv h.2.2.symm)]

/-- **The laws survive merging all magnitudes into one.** -/
theorem colourLaws_merge (hP : ColourProfileLaw word index mag θ)
    (hS : ColourSignLaw word index mag θ) :
    ColourProfileLaw word index (fun _ => 1) θ ∧ ColourSignLaw word index (fun _ => 1) θ := by
  constructor
  · intro d
    obtain ⟨p, hp⟩ := hP d
    refine ⟨mergeProfile mag p, fun a => ?_⟩
    obtain ⟨ε, hε, he⟩ := hp a
    exact ⟨ε, hε, by rw [colourProfile_merge word index mag, he, mergeProfile_smul]⟩
  · intro d
    obtain ⟨b, hb⟩ := hS d
    exact ⟨b, fun s a => by
      rw [colourProfile_merge word index mag, colourProfile_merge word index mag, hb,
        mergeProfile_smul]⟩

end Merge

/-! ### One side: magnitudes that are roots of unity times positive rationals -/

section Side

variable {e m t : ℕ}

/-- The root of unity of a magnitude written as a root of unity times a positive
rational. -/
def purRoot {mag : Fin t → ℂ}
    (h : ∀ k, ∃ (τ : ℂ) (c : ℚ), IsOfFinOrder τ ∧ 0 < c ∧ mag k = τ * c) (k : Fin t) : ℂ :=
  (h k).choose

/-- The positive rational of a magnitude written as a root of unity times a
positive rational. -/
def purRat {mag : Fin t → ℂ}
    (h : ∀ k, ∃ (τ : ℂ) (c : ℚ), IsOfFinOrder τ ∧ 0 < c ∧ mag k = τ * c) (k : Fin t) : ℚ :=
  (h k).choose_spec.choose

variable {mag : Fin t → ℂ} (h : ∀ k, ∃ (τ : ℂ) (c : ℚ), IsOfFinOrder τ ∧ 0 < c ∧ mag k = τ * c)

theorem purRoot_torsion (k : Fin t) : IsOfFinOrder (purRoot h k) :=
  (h k).choose_spec.choose_spec.1

theorem purRat_pos (k : Fin t) : 0 < purRat h k :=
  (h k).choose_spec.choose_spec.2.1

theorem purRoot_mul_purRat (k : Fin t) : mag k = purRoot h k * purRat h k :=
  (h k).choose_spec.choose_spec.2.2

/-- Positive rational magnitudes are reduced. -/
theorem magnitudesReduced_ratCast {c : Fin t → ℚ} (hc : ∀ k, 0 < c k) :
    MagnitudesReduced (fun k => (c k : ℂ)) :=
  ⟨fun k => by show (c k : ℂ) ≠ 0; exact_mod_cast (hc k).ne', fun k k' ht => by
    exact congrArg (fun c : ℚ => (c : ℂ)) (eq_of_isOfFinOrder_div_rat (hc k) (hc k') ht)⟩

/-- For reduced magnitudes, the rationals are equal exactly when the magnitudes
are. -/
theorem purRat_eq_iff (hred : MagnitudesReduced mag) (k k' : Fin t) :
    (purRat h k : ℂ) = purRat h k' ↔ mag k = mag k' := by
  have hτ := purRoot_torsion h
  have hτ0 : ∀ k, purRoot h k ≠ 0 := fun k => (hτ k).isUnit.ne_zero
  have hc0 : ∀ k, (purRat h k : ℂ) ≠ 0 := fun k => by exact_mod_cast (purRat_pos h k).ne'
  constructor
  · intro e
    apply hred.2
    rw [purRoot_mul_purRat h k, purRoot_mul_purRat h k', e, mul_div_mul_right _ _ (hc0 k')]
    exact tors_div (hτ k) (hτ k')
  · intro e
    have q : (purRat h k : ℂ) / purRat h k' = purRoot h k' / purRoot h k := by
      have e' := e
      rw [purRoot_mul_purRat h k, purRoot_mul_purRat h k'] at e'
      have := hc0 k; have := hc0 k'; have := hτ0 k; have := hτ0 k'
      field_simp
      linear_combination e'
    have t : IsOfFinOrder ((purRat h k : ℂ) / purRat h k') := by
      rw [q]; exact tors_div (hτ k') (hτ k)
    exact congrArg (fun c : ℚ => (c : ℂ))
      (eq_of_isOfFinOrder_div_rat (purRat_pos h k) (purRat_pos h k') t)

/-- The root of unity depends on the magnitude only. -/
theorem purRoot_eq_of_eq (hred : MagnitudesReduced mag) {k k' : Fin t} (e : mag k = mag k') :
    purRoot h k = purRoot h k' := by
  have hc := (purRat_eq_iff h hred k k').mpr e
  have e' : purRoot h k * (purRat h k : ℂ) = purRoot h k' * purRat h k' :=
    (purRoot_mul_purRat h k).symm.trans (e.trans (purRoot_mul_purRat h k'))
  rw [hc] at e'
  exact mul_right_cancel₀ (by exact_mod_cast (purRat_pos h k').ne') e'

open Classical in
/-- The rational as a function of the magnitude. -/
def purRatFun (v : ℂ) : ℂ := if hv : ∃ k, mag k = v then (purRat h hv.choose : ℂ) else v

open Classical in
/-- The root of unity as a function of the magnitude. -/
def purRootFun (v : ℂ) : ℂ := if hv : ∃ k, mag k = v then purRoot h hv.choose else 1

theorem purRatFun_apply (hred : MagnitudesReduced mag) (k : Fin t) :
    purRatFun h (mag k) = purRat h k := by
  have hex : ∃ k', mag k' = mag k := ⟨k, rfl⟩
  unfold purRatFun
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (purRat_eq_iff h hred _ _).mpr hex.choose_spec

theorem purRootFun_apply (hred : MagnitudesReduced mag) (k : Fin t) :
    purRootFun h (mag k) = purRoot h k := by
  have hex : ∃ k', mag k' = mag k := ⟨k, rfl⟩
  unfold purRootFun
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact purRoot_eq_of_eq h hred hex.choose_spec

/-- **One side carried forward to positive rational magnitudes**: if reduced
magnitudes `ρ_k = τ_k c_k` are roots of unity times positive rationals, the
two laws for the phases `θ` and the magnitudes `ρ` give the two laws for the
phases `τ_k θ_{(s,a,k)}` and the magnitudes `c_k`. -/
theorem laws_purified (phase : (Fin e → Fin 2) → Fin m → Fin t → ℂ) (hred : MagnitudesReduced mag)
    (hP : ProfileLaw phase mag) (hS : SignLaw phase mag) :
    ProfileLaw (fun s a k => purRoot h k * phase s a k) (fun k => (purRat h k : ℂ)) ∧
      SignLaw (fun s a k => purRoot h k * phase s a k) (fun k => (purRat h k : ℂ)) := by
  set colour := Equiv.refl ((Fin e → Fin 2) × Fin m × Fin t)
  have Gp := (profileLaw_iff colour phase mag).mp hP
  have Gs := (signLaw_iff colour phase mag).mp hS
  obtain ⟨h1, h2⟩ := colourLaws_rescale (colourWord colour) (colourIndex colour)
    (colourMag colour mag) (colourPhase colour phase) (purRatFun h) (purRootFun h)
    (fun x y e => by
      simp only [colourMag, purRatFun_apply h hred] at e
      exact (purRat_eq_iff h hred _ _).mp e) (fun _ => 1) (fun _ => IsOfFinOrder.one)
    (fun _ => false) Gp Gs
  have em : (fun x => purRatFun h (colourMag colour mag x)) =
      colourMag colour (fun k => (purRat h k : ℂ)) := by
    funext x; simp only [colourMag, purRatFun_apply h hred]
  have ep : (fun x => (fun _ => (1 : ℂ)) (colourIndex colour x) *
      wordSign (fun _ => false) (colourWord colour x) *
        purRootFun h (colourMag colour mag x) * colourPhase colour phase x) =
      colourPhase colour (fun s a k => purRoot h k * phase s a k) := by
    funext x; simp [colourMag, colourPhase, purRootFun_apply h hred, wordSign]
  rw [em, ep] at h1 h2
  exact ⟨(profileLaw_iff _ _ _).mpr h1, (signLaw_iff _ _ _).mpr h2⟩

end Side

/-- **One side with its magnitudes divided out**: the two laws for the phases
`θ` and any magnitudes give the two laws for the same phases with every
magnitude one. -/
theorem laws_unit {e m t : ℕ} (phase : (Fin e → Fin 2) → Fin m → Fin t → ℂ) (mag : Fin t → ℂ)
    (hP : ProfileLaw phase mag) (hS : SignLaw phase mag) :
    ProfileLaw phase (fun _ => (1 : ℂ)) ∧ SignLaw phase (fun _ => (1 : ℂ)) := by
  set colour := Equiv.refl ((Fin e → Fin 2) × Fin m × Fin t)
  have Fp := (profileLaw_iff colour phase mag).mp hP
  have Fs := (signLaw_iff colour phase mag).mp hS
  obtain ⟨h1, h2⟩ := colourLaws_merge _ _ _ _ Fp Fs
  exact ⟨(profileLaw_iff colour phase (fun _ => 1)).mpr h1,
    (signLaw_iff colour phase (fun _ => 1)).mpr h2⟩


end SymPlGH.Paper.Procedure

/-! ### Nonbipartite forms -/

namespace SymPlGH.Paper.NormalForm

open SymPlGH.Paper.Choices SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Procedure
open scoped BigOperators

variable {q : ℕ} {A B : Fin q → Fin q → ℂ}

section Forward

variable (F : SymPlGH.Paper.NormalForm A) (hA : ∀ x y, A x y ≠ 0) (hB : ∀ x y, B x y ≠ 0)
  (hpur : ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ B x y = φ * c) (hR : SameRelations A B)
include hA hB hpur hR

/-- The magnitudes transferred to the purification. -/
def fwdTm (k : Fin F.twins) : ℂ := Procedure.transfer A B (F.purMagnitude k)

omit hpur in
theorem fwdTm_reduced : MagnitudesReduced (F.fwdTm (B := B)) :=
  (F.transferForm hA hB hR).magnitude_reduced

theorem fwd_purified (k : Fin F.twins) : ∃ (τ : ℂ) (c : ℚ), IsOfFinOrder τ ∧ 0 < c ∧
    F.fwdTm (B := B) k = τ * c :=
  InGroup.purified hpur (transfer_inGroup hA hB hR (F.purMagnitude_inGroup hA k))

/-- The root of unity of a magnitude. -/
def fwdRoot (k : Fin F.twins) : ℂ := (F.fwd_purified hA hB hpur hR k).choose

/-- The positive rational magnitude. -/
def fwdMag (k : Fin F.twins) : ℚ := (F.fwd_purified hA hB hpur hR k).choose_spec.choose

theorem fwdRoot_torsion (k) : IsOfFinOrder (F.fwdRoot hA hB hpur hR k) :=
  (F.fwd_purified hA hB hpur hR k).choose_spec.choose_spec.1

theorem fwdMag_pos (k) : 0 < F.fwdMag hA hB hpur hR k :=
    (F.fwd_purified hA hB hpur hR k).choose_spec.choose_spec.2.1

theorem fwd_eq (k) : F.fwdTm (B := B) k = F.fwdRoot hA hB hpur hR k * F.fwdMag hA hB hpur hR k :=
  (F.fwd_purified hA hB hpur hR k).choose_spec.choose_spec.2.2

/-- Equal rational magnitudes come from equal transferred magnitudes. -/
theorem fwd_pattern (k k' : Fin F.twins) :
    (F.fwdMag hA hB hpur hR k : ℂ) = F.fwdMag hA hB hpur hR k' ↔
      F.fwdTm (B := B) k = F.fwdTm (B := B) k' := by
  have hτ := F.fwdRoot_torsion hA hB hpur hR
  have hτ0 : ∀ k, F.fwdRoot hA hB hpur hR k ≠ 0 := fun k => (hτ k).isUnit.ne_zero
  have hc0 : ∀ k, (F.fwdMag hA hB hpur hR k : ℂ) ≠ 0 := fun k => by
    exact_mod_cast (F.fwdMag_pos hA hB hpur hR k).ne'
  constructor
  · intro e
    apply (F.fwdTm_reduced hA hB hR).2
    rw [F.fwd_eq hA hB hpur hR, F.fwd_eq hA hB hpur hR, e, mul_div_mul_right _ _ (hc0 k')]
    exact tors_div (hτ k) (hτ k')
  · intro e
    have t : IsOfFinOrder ((F.fwdMag hA hB hpur hR k : ℂ) / F.fwdMag hA hB hpur hR k') := by
      have q : (F.fwdMag hA hB hpur hR k : ℂ) / F.fwdMag hA hB hpur hR k' =
        F.fwdRoot hA hB hpur hR k' / F.fwdRoot hA hB hpur hR k := by
        have e' := e
        rw [F.fwd_eq hA hB hpur hR, F.fwd_eq hA hB hpur hR] at e'
        have := hc0 k; have := hc0 k'; have := hτ0 k; have := hτ0 k'
        field_simp
        linear_combination e'
      rw [q]; exact tors_div (hτ k') (hτ k)
    exact_mod_cast congrArg (fun c : ℚ => (c : ℂ))
      (eq_of_isOfFinOrder_div_rat (F.fwdMag_pos hA hB hpur hR k) (F.fwdMag_pos hA hB hpur hR k') t)

open Classical in
/-- The rational magnitude as a function of the transferred one. -/
def fwdMagFun (v : ℂ) : ℂ :=
  if h : ∃ k, F.fwdTm (B := B) k = v then (F.fwdMag hA hB hpur hR h.choose : ℂ) else v

open Classical in
/-- The root of unity as a function of the transferred magnitude. -/
def fwdRootFun (v : ℂ) : ℂ :=
  if h : ∃ k, F.fwdTm (B := B) k = v then F.fwdRoot hA hB hpur hR h.choose else 1

theorem forward_laws :
    ProfileLaw (fun s a k => F.fwdRoot hA hB hpur hR k * F.phase s a k)
      (fun k => (F.fwdMag hA hB hpur hR k : ℂ)) ∧
      SignLaw (fun s a k => F.fwdRoot hA hB hpur hR k * F.phase s a k)
        (fun k => (F.fwdMag hA hB hpur hR k : ℂ)) := by
  have Gp0 : ProfileLaw F.phase (F.fwdTm (B := B)) := (F.transferForm hA hB hR).profileLaw
  have Gs0 : SignLaw F.phase (F.fwdTm (B := B)) := (F.transferForm hA hB hR).signLaw
  exact laws_purified (F.fwd_purified hA hB hpur hR) F.phase (F.fwdTm_reduced hA hB hR) Gp0 Gs0

/-- **The normal form carried forward to the purification**: positive rational
magnitudes, the phases multiplied by the roots of unity of the magnitudes. -/
def forwardForm : SymPlGH.Paper.NormalForm B where
  bits := F.bits
  order := F.order
  twins := F.twins
  order_pos := F.order_pos
  twins_pos := F.twins_pos
  colour := F.colour
  scale := Procedure.transfer A B F.purScale
  scale_ne_zero := (F.transferForm hA hB hR).scale_ne_zero
  coupling j := Procedure.transfer A B (F.coupling j)
  coupling_ne_zero j := (F.transferForm hA hB hR).coupling_ne_zero j
  coupling_pow_four_ne_one j := (F.transferForm hA hB hR).coupling_pow_four_ne_one j
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  hadamard_symm := F.hadamard_symm
  magnitude k := F.fwdMag hA hB hpur hR k
  magnitude_reduced := ⟨fun k => by
      show (F.fwdMag hA hB hpur hR k : ℂ) ≠ 0
      exact_mod_cast (F.fwdMag_pos hA hB hpur hR k).ne', fun k k' t => by
    show (F.fwdMag hA hB hpur hR k : ℂ) = F.fwdMag hA hB hpur hR k'
    exact congrArg (fun c : ℚ => (c : ℂ))
      (eq_of_isOfFinOrder_div_rat (F.fwdMag_pos hA hB hpur hR k) (F.fwdMag_pos hA hB hpur hR k') t)⟩
  phase s a k := F.fwdRoot hA hB hpur hR k * F.phase s a k
  phase_root s a k := (F.fwdRoot_torsion hA hB hpur hR k).mul (F.phase_root s a k)
  entry s a k s' a' k' := by
    have hent := (F.transferForm hA hB hR).entry s a k s' a' k'
    change B (F.colour.symm (s, a, k)) (F.colour.symm (s', a', k')) =
      Procedure.transfer A B F.purScale * gridFactor
        (fun j => Procedure.transfer A B (F.coupling j)) s s' *
        F.hadamard a a' * F.fwdTm (B := B) k * F.fwdTm (B := B) k' * F.phase s a k *
          F.phase s' a' k' at hent
    rw [hent, F.fwd_eq hA hB hpur hR, F.fwd_eq hA hB hpur hR]
    ring
  profileLaw := (F.forward_laws hA hB hpur hR).1
  signLaw := (F.forward_laws hA hB hpur hR).2

end Forward

/-- The colour form of the profile law with unit magnitudes. -/
theorem unit_laws (F : SymPlGH.Paper.NormalForm A) :
    ProfileLaw F.phase (fun _ => (1 : ℂ)) ∧ SignLaw F.phase (fun _ => (1 : ℂ)) :=
  laws_unit F.phase F.magnitude F.profileLaw F.signLaw

/-- **The block without magnitudes**: `A(x, y)/(ρ_x ρ_y)` with `ρ_x` the
magnitude of the colour `x`. -/
def unitTable (F : SymPlGH.Paper.NormalForm A) : Fin q → Fin q → ℂ := fun x y =>
  A x y / (colourMag F.colour F.magnitude x * colourMag F.colour F.magnitude y)

/-- **A normal form carried forward to the block without magnitudes**: the same
data, every magnitude one. -/
def unitForm (F : SymPlGH.Paper.NormalForm A) : SymPlGH.Paper.NormalForm F.unitTable where
  bits := F.bits
  order := F.order
  twins := F.twins
  order_pos := F.order_pos
  twins_pos := F.twins_pos
  colour := F.colour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  hadamard_symm := F.hadamard_symm
  magnitude _ := 1
  magnitude_reduced := ⟨fun _ => one_ne_zero, fun _ _ _ => rfl⟩
  phase := F.phase
  phase_root := F.phase_root
  entry s a k s' a' k' := by
    unfold unitTable
    rw [F.entry]
    simp only [colourMag, Equiv.apply_symm_apply]
    have h1 := F.magnitude_reduced.1 k
    have h2 := F.magnitude_reduced.1 k'
    field_simp
  profileLaw := F.unit_laws.1
  signLaw := F.unit_laws.2

/-- **Carrying a normal form forward**: the purification of a block in normal
form has a normal form with positive rational magnitudes and the same colours,
bit vectors, indices, twin numbers and Hadamard factor, and the purification
with these magnitudes divided out has one with every magnitude one. -/
theorem hasNormalForm_forward (F : SymPlGH.Paper.NormalForm A) (hA : ∀ x y, A x y ≠ 0)
    (hP : IsPurification A B) :
    HasNormalForm B ∧ HasNormalForm (F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitTable :=
  ⟨⟨F.forwardForm hA hP.1 hP.2.1 hP.2.2⟩, ⟨(F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitForm⟩⟩

end SymPlGH.Paper.NormalForm

