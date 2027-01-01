module

public import SymPlGH.Evaluation.Odd.Entrance

/-!
# Flatness of the support pair from finite type at one leg on each side

Lemma 15.8 of the paper. A leg of a one-terminal gadget is its side and its current
(the degree of the terminal minus the grades of the weights at it, modulo the order of
that side). Finite type at one leg means that the nonzero values of the one-terminal
gadgets with that leg lie on finitely many lines.

For a selected unary `U`, copying `1 + j m` copies of `U` together, with `m` the order of
its side, gives the entrywise power `U^(1 + j m)` on the leg of `U` itself. Finite type at
that one leg makes two of these powers proportional, so every quotient of two nonzero
entries of `U` is a root of unity. From the normalised roots, the support indicator on a
leg of current zero and the inverse (the conjugate, in the complex embedding) on the
opposite leg are products of copies of `U`, as in the library.

For the support pair with the weight at degree one on the right (`w` of grade one on the
right and `Hw` of grade `-1` on the left), the two legs are `R_{-1}` and `L_1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

namespace ResidueBoundaryGadget

/-- The lines of the nonzero values of the one-terminal gadgets on the side `side` whose
terminal has current `u`: the leg `(side, u)`. -/
def legRays (R : ResiduePalette P) (side : Bool) (u : ZMod (R.shoreOrder side)) :
    Set (Submodule P.field.K ((Fin 1 → Fin l ⊕ Fin r) → P.field.K)) :=
  {ray | ∃ G : ResidueBoundaryGadget R (fun _ : Fin 1 => side),
    G.unaryCurrent = u ∧ G.tensor ≠ 0 ∧ projectiveRay P.field.K G.tensor = ray}

/-- Finite type at the one leg `(side, u)`. -/
def FiniteTypeAtLeg (R : ResiduePalette P) (side : Bool) (u : ZMod (R.shoreOrder side)) : Prop :=
  (legRays R side u).Finite

theorem legRays_subset_rays (R : ResiduePalette P) (side : Bool) (u : ZMod (R.shoreOrder side)) :
    legRays R side u ⊆ rays R (fun _ : Fin 1 => side) := by
  rintro _ ⟨G, _, live, rfl⟩
  exact ⟨G, live, rfl⟩

/-- Finite type at all one-terminal words gives finite type at each leg. -/
theorem finiteTypeAtLeg_of_rays {u : ZMod (R.shoreOrder side)}
    (finite : (rays R (fun _ : Fin 1 => side)).Finite) : FiniteTypeAtLeg R side u :=
  finite.subset (legRays_subset_rays R side u)

/-- Copying `k + 1` copies of a one-terminal gadget gives the entrywise power, with
`k + 1` times the current. -/
theorem exists_unaryPower_current (G : ResidueBoundaryGadget R (fun _ : Fin 1 => side)) (k : ℕ) :
    ∃ H : ResidueBoundaryGadget R (fun _ : Fin 1 => side),
      (∀ t, H.tensor t = G.tensor t ^ (k + 1)) ∧
        H.unaryCurrent = ((k + 1 : ℕ) : ZMod (R.shoreOrder side)) * G.unaryCurrent := by
  induction k with
  | zero => exact ⟨G, fun t => (pow_one _).symm, by simp⟩
  | succ k ih =>
    obtain ⟨H, read, current⟩ := ih
    refine ⟨H.joinUnaryMarked G, fun t => ?_, ?_⟩
    · rw [joinUnaryMarked_tensor, read]
      exact (pow_succ (G.tensor t) (k + 1)).symm
    · rw [joinUnaryMarked_current, current]
      push_cast
      ring

/-- The powers `G^(1 + j m)`, with `m` the order of the side, lie on the leg of `G`. -/
theorem exists_unaryPower_onLeg (G : ResidueBoundaryGadget R (fun _ : Fin 1 => side)) (j : ℕ) :
    ∃ H : ResidueBoundaryGadget R (fun _ : Fin 1 => side),
      (∀ t, H.tensor t = G.tensor t ^ (j * R.shoreOrder side + 1)) ∧
        H.unaryCurrent = G.unaryCurrent := by
  obtain ⟨H, read, current⟩ := G.exists_unaryPower_current (j * R.shoreOrder side)
  refine ⟨H, read, ?_⟩
  rw [current]
  push_cast
  simp

/-- Two proportional powers `f^(i m + 1)` and `f^(j m + 1)` of a table make every quotient of
two nonzero entries a root of unity. -/
theorem ratio_isOfFinOrder_of_progression {F β : Type*} [Field F] (f : β → F) (m : ℕ)
    (hm : 0 < m) (tables : ℕ → β → F) (htable : ∀ j a, tables j a = f a ^ (j * m + 1))
    (hfinite : (Set.range fun j => projectiveRay F (tables j)).Finite)
    {a b : β} (ha : f a ≠ 0) (hb : f b ≠ 0) : IsOfFinOrder (f a / f b) := by
  let ray (j : ℕ) : hfinite.toFinset := ⟨projectiveRay F (tables j), by simp⟩
  obtain ⟨i, j, hij, hray⟩ := Finite.exists_ne_map_eq_of_infinite ray
  have hcollision : ∃ i j : ℕ, i < j ∧ projectiveRay F (tables i) = projectiveRay F (tables j) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, congrArg Subtype.val hray⟩
    · exact ⟨j, i, h, congrArg Subtype.val hray.symm⟩
  obtain ⟨i, j, hij, hray⟩ := hcollision
  obtain ⟨c, hc⟩ := (projectiveRay_eq_iff F (tables i) (tables j)).mp hray
  have hentry (z : β) (hz : f z ≠ 0) : f z ^ ((j - i) * m) = (c : F) := by
    have hvalue : (c : F) * f z ^ (i * m + 1) = f z ^ (j * m + 1) := by
      have h := congrFun hc z
      simpa only [Units.smul_def, Pi.smul_apply, smul_eq_mul, htable] using h
    have hexp : j * m + 1 = (i * m + 1) + (j - i) * m := by
      have : j = i + (j - i) := by omega
      conv_lhs => rw [this]
      ring
    have hpow : f z ^ (j * m + 1) = f z ^ (i * m + 1) * f z ^ ((j - i) * m) := by
      rw [hexp, pow_add]
    rw [hpow] at hvalue
    apply mul_left_cancel₀ (pow_ne_zero (i * m + 1) hz)
    rw [← hvalue, mul_comm]
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨(j - i) * m, Nat.mul_pos (by omega) hm, ?_⟩
  rw [div_pow, hentry a ha, hentry b hb, div_self (Units.ne_zero c)]

/-- Finite type at the leg of a one-terminal gadget makes the quotient of any two of its
nonzero entries a root of unity. -/
theorem unary_ratio_isOfFinOrder_atLeg (G : ResidueBoundaryGadget R (fun _ : Fin 1 => side))
    (finite : FiniteTypeAtLeg R side G.unaryCurrent) (a b : Fin 1 → Fin l ⊕ Fin r)
    (liveA : G.tensor a ≠ 0) (liveB : G.tensor b ≠ 0) :
    IsOfFinOrder (G.tensor a / G.tensor b) := by
  choose powers read current using G.exists_unaryPower_onLeg
  apply ratio_isOfFinOrder_of_progression G.tensor (R.shoreOrder side) (R.shoreOrder_pos side)
    (fun j => (powers j).tensor) read _ liveA liveB
  apply (finite.insert ⊥).subset
  rintro _ ⟨j, rfl⟩
  by_cases live : (powers j).tensor = 0
  · dsimp only
    rw [live]
    exact Set.mem_insert_iff.mpr (Or.inl (by simp [projectiveRay]))
  · exact Set.mem_insert_of_mem _ ⟨powers j, current j, live, rfl⟩

/-- Normalisation by one live entry at finite type at the leg of the gadget: the normalised
entries are zero or roots of unity of one common order, of complex norm one. -/
theorem exists_unary_rootNormalization_atLeg (G : ResidueBoundaryGadget R (fun _ : Fin 1 => side))
    (finite : FiniteTypeAtLeg R side G.unaryCurrent) (base : Fin 1 → Fin l ⊕ Fin r)
    (live : G.tensor base ≠ 0) :
    ∃ period : ℕ, 0 < period ∧
      ∀ pins, let z := G.tensor pins / G.tensor base
        (z = 0 ↔ G.tensor pins = 0) ∧ (z = 0 ∨ z ^ period = 1) ∧
        (z ≠ 0 → ‖P.field.complexEmbedding z‖ = 1) := by
  let support := {pins : Fin 1 → Fin l ⊕ Fin r // G.tensor pins ≠ 0}
  let coeff (pins : support) := G.tensor pins.1 / G.tensor base
  obtain ⟨N, positive, root⟩ := exists_uniform_pow_eq_one_of_finite coeff
    (fun pins => G.unary_ratio_isOfFinOrder_atLeg finite pins.1 base pins.2 live)
  refine ⟨N, positive, ?_⟩
  intro pins
  have zeros : G.tensor pins / G.tensor base = 0 ↔ G.tensor pins = 0 := by
    simp only [div_eq_zero_iff, live, or_false]
  dsimp only
  refine ⟨zeros, ?_, ?_⟩
  · by_cases h : G.tensor pins = 0
    · exact Or.inl (zeros.mpr h)
    · exact Or.inr (root ⟨pins, h⟩)
  · intro nonzero
    have rootInC : P.field.complexEmbedding (G.tensor pins / G.tensor base) ^ N = 1 := by
      rw [← map_pow, root ⟨pins, fun h => nonzero (zeros.mpr h)⟩, map_one]
    exact Complex.norm_eq_one_of_pow_eq_one rootInC positive.ne'

end ResidueBoundaryGadget

namespace SelectedUnary

variable (U : SelectedUnary R side)

/-- Finite type at the leg of a selected unary gives a common root order of its
normalised table, with its zeros kept. -/
theorem exists_normalizedRoots_atLeg
    (finite : ResidueBoundaryGadget.FiniteTypeAtLeg R side U.gadget.unaryCurrent) :
    ∃ period : ℕ, 0 < period ∧ ∀ x,
      (U.normalized x = 0 ↔ U.gadget.tensor (fun _ => x.val) = 0) ∧
      (U.normalized x = 0 ∨ U.normalized x ^ period = 1) := by
  obtain ⟨period, pos, roots⟩ :=
    U.gadget.exists_unary_rootNormalization_atLeg finite (fun _ => U.base.val) U.live
  exact ⟨period, pos, fun x => ⟨(roots (fun _ => x.val)).1, (roots (fun _ => x.val)).2.1⟩⟩

/-- The support indicator of the unary, on a leg of current zero, from its normalised roots. -/
theorem exists_neutralSupportIndicator_ofRoots {period : ℕ} (positive : 0 < period)
    (roots : ∀ x, (U.normalized x = 0 ↔ U.gadget.tensor (fun _ => x.val) = 0) ∧
      (U.normalized x = 0 ∨ U.normalized x ^ period = 1)) :
    Nonempty (PlacedUnaryField R side 0
      (fun x => if U.gadget.tensor (fun _ => x.val) = 0 then 0 else 1)) := by
  let count := period * R.shoreOrder side
  let word := List.replicate count ()
  let grade := fun _ : Unit => U.grade
  let table := fun _ : Unit => U.normalized
  have neutral : (word.map grade).sum = 0 := by
    change (List.replicate count () |>.map grade).sum = 0
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    simp only [count, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul]
  have indicator (x : Colour l r side) : (word.map (fun i => table i x)).prod =
      if U.gadget.tensor (fun _ => x.val) = 0 then 0 else 1 := by
    simp only [word, List.map_replicate, List.prod_replicate, table]
    obtain ⟨zero, root | root⟩ := roots x
    · rw [ite_eq_left (zero.mp root), root,
        zero_pow (Nat.mul_pos positive (R.shoreOrder_pos side)).ne']
    · have live : U.gadget.tensor (fun _ => x.val) ≠ 0 := by
        intro killed
        have normalizedZero := zero.mpr killed
        rw [normalizedZero, zero_pow positive.ne'] at root
        exact zero_ne_one root
      dsimp only [count]
      rw [ite_eq_right live, pow_mul, root, one_pow]
  let original := PlacedUnaryField.ofWordFamily grade table (fun _ => U.placement) word
  exact ⟨neutral ▸ (funext indicator) ▸ original⟩

/-- The inverse of the normalised unary on the opposite leg, its norms, and the identity of
the inverse with the complex conjugate, from its normalised roots. -/
theorem exists_oppositeChargeConjugate_ofRoots {period : ℕ} (positive : 0 < period)
    (roots : ∀ x, (U.normalized x = 0 ↔ U.gadget.tensor (fun _ => x.val) = 0) ∧
      (U.normalized x = 0 ∨ U.normalized x ^ period = 1)) :
    Nonempty (PlacedUnaryField R side (-U.grade) (fun x => (U.normalized x)⁻¹)) ∧
      (∀ x, ‖P.field.complexEmbedding (U.normalized x)‖ =
        if U.gadget.tensor (fun _ => x.val) = 0 then 0 else 1) ∧
      (∀ x, P.field.complexEmbedding ((U.normalized x)⁻¹) =
        star (P.field.complexEmbedding (U.normalized x))) := by
  let multiple := (2 * period) * R.shoreOrder side
  have many : 1 < multiple := by
    have lower : 2 ≤ 2 * period := by omega
    exact lt_of_lt_of_le (by decide)
      (lower.trans (Nat.le_mul_of_pos_right (2 * period) (R.shoreOrder_pos side)))
  let n := multiple - 1
  have exactCount : n + 1 = multiple := Nat.sub_add_cancel (Nat.le_of_lt many)
  have pos : 0 < n := by omega
  let word := List.replicate n ()
  let grade := fun _ : Unit => U.grade
  let value := fun _ : Unit => U.normalized
  have charge : (word.map grade).sum = -U.grade := by
    have cycles : (multiple : ZMod (R.shoreOrder side)) = 0 := by
      simp only [multiple, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have cast : (n : ZMod (R.shoreOrder side)) + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, exactCount, cycles]
    change (List.replicate n () |>.map grade).sum = -U.grade
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, eq_neg_of_add_eq_zero_left cast,
      neg_mul, one_mul]
  have whole (x : Colour l r side) (root : U.normalized x ^ period = 1) :
      U.normalized x ^ multiple = 1 := by
    change U.normalized x ^ ((2 * period) * R.shoreOrder side) = 1
    rw [mul_comm 2 period, pow_mul, pow_mul, root, one_pow, one_pow]
  have reciprocal (x : Colour l r side) :
      (word.map (fun i => value i x)).prod = (U.normalized x)⁻¹ := by
    simp only [word, List.map_replicate, List.prod_replicate, value]
    rcases (roots x).2 with h | h
    · rw [h, zero_pow pos.ne', inv_zero]
    · apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, exactCount, whole x h]
  let placed := PlacedUnaryField.ofWordFamily grade value (fun _ => U.placement) word
  refine ⟨⟨charge ▸ (funext reciprocal) ▸ placed⟩, ?_⟩
  constructor
  · intro x
    rcases (roots x).2 with h | h
    · simp only [h, map_zero, norm_zero, ite_eq_left ((roots x).1.mp h)]
    · have nz : U.normalized x ≠ 0 := by
        intro gone
        rw [gone, zero_pow positive.ne'] at h
        exact zero_ne_one h
      rw [ite_eq_right ((roots x).1.not.mp nz)]
      exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, h, map_one]) positive.ne'
  · intro x
    rcases (roots x).2 with h | h
    · simp only [h, inv_zero, map_zero, star_zero]
    · rw [map_inv₀]
      have root : (P.field.complexEmbedding (U.normalized x)) ^ period = 1 := by
        rw [← map_pow, h, map_one]
      have unit : ‖P.field.complexEmbedding (U.normalized x)‖ = 1 :=
        Complex.norm_eq_one_of_pow_eq_one root positive.ne'
      exact Complex.inv_eq_conj unit

/-- **Flatness of one unary at its own leg.** Finite type at the leg of a selected unary
gives its flat normalisation: the support indicator on a leg of current zero, the inverse of
the normalised table on the opposite leg, norm one on the support, and the inverse equal to
the conjugate. -/
theorem flatSupportResources_atLeg
    (finite : ResidueBoundaryGadget.FiniteTypeAtLeg R side U.gadget.unaryCurrent) :
    U.FlatSupportResources := by
  obtain ⟨period, positive, roots⟩ := U.exists_normalizedRoots_atLeg finite
  obtain ⟨opposite, norm, conjugate⟩ := U.exists_oppositeChargeConjugate_ofRoots positive roots
  exact ⟨U.exists_neutralSupportIndicator_ofRoots positive roots, opposite, norm, conjugate⟩

theorem unaryCurrent_eq_neg_grade : U.gadget.unaryCurrent = -U.grade := by
  simp [grade]

end SelectedUnary

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **Lemma 15.8 (flatness; the support pair).** Let the weight at degree one be on the
right: `pair.right` is `w`, of grade one, and `pair.left` is `Hw`, of grade `-1`. If the
instance has finite type at one leg `R_{-1}` and at one leg `L_1`, then both `w` and `Hw`
are flat on their supports: their normalised entries are roots of unity of norm one, and
the support indicators (on legs of current zero) and the conjugates are realised. -/
theorem OddSupportPair.flatSupportResources_atLegs (pair : OddSupportPair R)
    (right_grade : pair.right.grade = 1) (left_grade : pair.left.grade = -1)
    (finiteRight : FiniteTypeAtLeg R true (-1)) (finiteLeft : FiniteTypeAtLeg R false 1) :
    pair.left.FlatSupportResources ∧ pair.right.FlatSupportResources := by
  refine ⟨pair.left.flatSupportResources_atLeg ?_, pair.right.flatSupportResources_atLeg ?_⟩
  · rw [pair.left.unaryCurrent_eq_neg_grade, left_grade, neg_neg]; exact finiteLeft
  · rw [pair.right.unaryCurrent_eq_neg_grade, right_grade]; exact finiteRight

/-- **Lemma 15.8**, the roots: under finite type at the legs `R_{-1}` and `L_1`, the
quotients of the nonzero entries of `w` and of `Hw` are roots of unity of one common order. -/
theorem OddSupportPair.exists_normalizedRoots_atLegs (pair : OddSupportPair R)
    (right_grade : pair.right.grade = 1) (left_grade : pair.left.grade = -1)
    (finiteRight : FiniteTypeAtLeg R true (-1)) (finiteLeft : FiniteTypeAtLeg R false 1) :
    (∃ period : ℕ, 0 < period ∧ ∀ x,
      (pair.right.normalized x = 0 ↔ pair.right.gadget.tensor (fun _ => x.val) = 0) ∧
      (pair.right.normalized x = 0 ∨ pair.right.normalized x ^ period = 1)) ∧
    (∃ period : ℕ, 0 < period ∧ ∀ x,
      (pair.left.normalized x = 0 ↔ pair.left.gadget.tensor (fun _ => x.val) = 0) ∧
      (pair.left.normalized x = 0 ∨ pair.left.normalized x ^ period = 1)) := by
  refine ⟨pair.right.exists_normalizedRoots_atLeg ?_, pair.left.exists_normalizedRoots_atLeg ?_⟩
  · rw [pair.right.unaryCurrent_eq_neg_grade, right_grade]; exact finiteRight
  · rw [pair.left.unaryCurrent_eq_neg_grade, left_grade, neg_neg]; exact finiteLeft

end SymPlGH.Evaluation.Odd
