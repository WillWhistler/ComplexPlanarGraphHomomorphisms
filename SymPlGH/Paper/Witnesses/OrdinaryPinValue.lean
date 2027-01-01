module

public import SymPlGH.Paper.Witnesses.OrdinaryPinInput

/-!
# The pinned value of an ordinary sheet from the extended presentation

Pinned one-face evaluation of ordinary sheets with a nonzero odd moment, for the one-face theorem of
Section 48. For a pinned input with consistent
pins, the pinned value read in the field of the extension, times the product of the factors
`κ_v`, is the value of the extended presentation `P♯` on the augmented code `pinCode`
(`pinnedValue_mul_pinFactors`). The factors do not vanish (`pinFactor_ne_zero`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Evaluation.Parity
open SymPlGH.Hardness.Ordinary
open scoped BigOperators

section General

variable {V E Q Q' K K' : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype Q] [Fintype Q']
  [CommRing K]
  [CommRing K']

theorem weightedValue_map (φ : K →+* K') (G : MultiGraph V E) (A : Matrix Q Q K)
    (ω : V → Q → K) :
    φ (weightedValue G A ω) = weightedValue G (A.map φ) (fun v x => φ (ω v x)) := by
  simp [weightedValue, map_sum, map_prod, map_mul]

theorem weightedValue_reindex (e : Q ≃ Q') (G : MultiGraph V E) (A : Matrix Q Q K) :
    weightedValue G (fun i j => A (e.symm i) (e.symm j)) (fun _ _ => 1) =
      weightedValue G A (fun _ _ => 1) := by
  unfold weightedValue
  rw [← (Equiv.arrowCongr (Equiv.refl V) e).sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Equiv.arrowCongr_apply]

end General

variable {q : ℕ} {P : Presentation q}
  {L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)}
  (R : PinField P L) (odd : ∃ a n, Odd n ∧ liftMoment (normalizeLift L) a n ≠ 0)
  (input : PinnedFaceInput q)

/-- The sheet data of the extension. -/
noncomputable abbrev pinS := pinSheet R odd

/-- **The augmented code** of a pinned input. -/
noncomputable def pinCode : GraphCode :=
  pendantCode input.graph (oddAtt input) (pinLoops input (pinS R odd))

theorem pinCode_valid : (pinCode R odd input).Valid :=
  pendantCode_valid _ input.valid _ _

/-- The factors `κ_v` of the input. -/
noncomputable def pinFactors : R.F.K :=
  ∏ v, pinFactor (B := extB L) (pinS R odd).a (oddAtt input) (pinLoops input (pinS R odd))
    (pinS R odd).H (pinS R odd).θ (pinS R odd).μ
    (classMoment (pinS R odd).a (pinS R odd).θ (pinS R odd).a₀ (pinS R odd).r) (pinS R odd).a₀
    (pinS R odd).t input.pinOf input.deg v

theorem pinWeight_map {n : ℕ} (φ : P.field.K →+* R.F.K) (pin : Fin n → Option (Fin q)) (v : Fin n)
    (x : Fin q) : φ (pinWeight pin v x) = pinWeight pin v x := by
  unfold pinWeight
  cases pin v with
  | none => exact map_one φ
  | some y => simp only [Option.elim_some]; split_ifs <;> simp

/-- **The pinned value from the extended presentation** (Section 48). For consistent
pins, the pinned value read in the field of the extension, times the factors `κ_v`, is the
weighted value of the table of `P♯` on the augmented code. -/
theorem pinnedValue_mul_pinFactors (h : input.Consistent) :
    pinFactors R odd input * R.ι (pinnedValue P input) =
      weightedValue ((pinCode R odd input).toGraph (pinCode_valid R odd input))
        (fun i j => twinExtension (pinTable R) (pinPhase R)
          ((extEquiv L).symm i) ((extEquiv L).symm j)) (fun _ _ => 1) := by
  have : NeZero (extB L) := ⟨(pinModulus_pos _ _).ne'⟩
  have : NeZero q := ⟨by
    obtain ⟨x⟩ := pin_nonempty L
    exact Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) x.2)⟩
  set S := pinS R odd
  rw [weightedValue_reindex (extEquiv L)
    ((pinCode R odd input).toGraph (pinCode_valid R odd input))
    (twinExtension (pinTable R) (pinPhase R))]
  rw [pinnedValue_eq_weightedValue P input h]
  have hmap := weightedValue_map R.ι.toRingHom (input.graph.toGraph input.valid)
    (Matrix.of P.interaction.table) (pinWeight input.pinOf)
  have hw : (fun v x => R.ι.toRingHom (pinWeight (K := P.field.K) input.pinOf v x)) =
      pinWeight (K := R.F.K) input.pinOf :=
    funext fun v => funext fun x => pinWeight_map R R.ι.toRingHom input.pinOf v x
  rw [hw] at hmap
  change pinFactors R odd input * R.ι.toRingHom _ = _
  rw [hmap]
  have hid := weightedValue_pendant_twin (B := extB L) (pinTable R) S.a S.ζ input.graph
    input.valid (oddAtt input) (pinLoops input S) S.H S.θ S.μ S.hA S.hH S.hT0 S.hθ S.t S.ht
    (pinPrime S.T) S.hprim (fun c => pinPrime_dvd _ c) input.pinOf S.a₀ S.r
    (fun v y hy => pinLoops_pin input S v y hy) (fun v hy => pinLoops_free input S v hy)
    (fun j => pinLoops_leaf input S j)
  unfold pinFactors
  exact hid.symm

/-- **The factors do not vanish.** -/
theorem pinFactors_ne_zero : pinFactors R odd input ≠ 0 := by
  set S := pinS R odd
  have hB0 : ((extB L : ℕ) : R.F.K) ≠ 0 := fun h => by
    have h' := congrArg R.F.complexEmbedding h
    rw [map_natCast, map_zero] at h'
    exact (Nat.cast_ne_zero.mpr (pinModulus_pos _ _).ne') h'
  have hθ0 : ∀ x, S.θ x ≠ 0 := by
    intro x h0
    have := S.hθ x
    rw [h0, zero_pow S.hT0.ne'] at this
    exact zero_ne_one this
  unfold pinFactors
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  unfold pinFactor
  cases input.pinOf v with
  | none =>
    simp only [Option.elim_none]
    exact mul_ne_zero (pow_ne_zero _ S.hμ) (pow_ne_zero _ hB0)
  | some y =>
    simp only [Option.elim_some]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ S.hμ) ?_)
      (pow_ne_zero _ hB0)) S.ht0) (pow_ne_zero _ (hθ0 y))
    unfold leafFactor
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    split_ifs
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ S.hμ) (pow_ne_zero _ hB0))
        (S.hH0 _ _)) S.hW
    · exact one_ne_zero

end SymPlGH.Paper.Witnesses
