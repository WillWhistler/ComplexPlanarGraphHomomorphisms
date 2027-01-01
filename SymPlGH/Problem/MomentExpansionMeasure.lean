module

public import SymPlGH.Problem.MatrixRelabelMeasure

/-!
# Twin classes of a reduced finite moment expansion

If every fibre is inhabited, every amplitude is nonzero, and the base
interaction has no distinct proportional rows, the expanded colours
have exactly the base twin classes. This identifies the first
coordinate of the GH induction measure for a supplied moment datum.
-/

@[expose] public section

namespace SymPlGH.GHStatement

variable {m : ℕ} {Fibre : Fin m → Type}
variable [∀ c, Fintype (Fibre c)] [∀ c, Nonempty (Fibre c)]

noncomputable def expansionRepresentative
    (c : Fin m) :
    Fin (Fintype.card (MomentExpansionColor Fibre)) :=
  (momentExpansionFinEquiv (Fibre := Fibre)).symm
    ⟨c, Classical.choice (inferInstance : Nonempty (Fibre c))⟩

/-- For nonzero amplitudes over a reduced presentation, two expansion colours are twins exactly
    when they lie over the same colour. -/
theorem momentExpansion_rowProportional_iff
    (P : Presentation m)
    (amplitude : ∀ c, Fibre c → P.field.K)
    (hamp : ∀ c x, amplitude c x ≠ 0)
    (hred : ∀ c d, RowProportional P.interaction c d → c = d)
    (i j : Fin (Fintype.card (MomentExpansionColor Fibre))) :
    RowProportional (momentExpansionPresentation P amplitude).interaction i j ↔
      (momentExpansionFinEquiv (Fibre := Fibre) i).1 =
        (momentExpansionFinEquiv (Fibre := Fibre) j).1 := by
  let e := momentExpansionFinEquiv (Fibre := Fibre)
  let x := e i
  let y := e j
  have hx : amplitude x.1 x.2 ≠ 0 := hamp x.1 x.2
  have hy : amplitude y.1 y.2 ≠ 0 := hamp y.1 y.2
  constructor
  · rintro ⟨scalar, hscalar, hrow⟩
    apply hred
    refine ⟨scalar * amplitude y.1 y.2 /
      amplitude x.1 x.2,
      div_ne_zero (mul_ne_zero hscalar hy) hx, ?_⟩
    intro c
    let z : Fibre c := Classical.choice
      (inferInstance : Nonempty (Fibre c))
    have hz : amplitude c z ≠ 0 := hamp c z
    have h := hrow (e.symm ⟨c, z⟩)
    change momentExpansionInteraction P.interaction amplitude
      (e i) (e (e.symm ⟨c, z⟩)) =
      scalar * momentExpansionInteraction P.interaction amplitude
        (e j) (e (e.symm ⟨c, z⟩)) at h
    rw [e.apply_symm_apply] at h
    have hprod : amplitude x.1 x.2 * amplitude c z *
      P.interaction.table x.1 c =
        scalar * (amplitude y.1 y.2 * amplitude c z *
          P.interaction.table y.1 c) := by
      simpa only [momentExpansionInteraction,
        momentExpansionAmplitude] using h
    have hcancel :
        amplitude x.1 x.2 * P.interaction.table x.1 c =
          scalar * (amplitude y.1 y.2 *
            P.interaction.table y.1 c) := by
      apply (mul_right_cancel₀ hz)
      calc
        (amplitude x.1 x.2 * P.interaction.table x.1 c) *
            amplitude c z =
            amplitude x.1 x.2 * amplitude c z *
              P.interaction.table x.1 c := by ring
        _ = scalar * (amplitude y.1 y.2 * amplitude c z *
              P.interaction.table y.1 c) := hprod
        _ = (scalar * (amplitude y.1 y.2 *
              P.interaction.table y.1 c)) * amplitude c z := by ring
    apply (mul_left_cancel₀ hx)
    calc
      amplitude x.1 x.2 * P.interaction.table x.1 c =
          scalar * (amplitude y.1 y.2 *
            P.interaction.table y.1 c) := hcancel
      _ = amplitude x.1 x.2 *
          ((scalar * amplitude y.1 y.2 /
            amplitude x.1 x.2) *
            P.interaction.table y.1 c) := by
        field_simp [hx]
  · intro hbase
    refine ⟨amplitude x.1 x.2 / amplitude y.1 y.2,
      div_ne_zero hx hy, ?_⟩
    intro k
    change amplitude x.1 x.2 *
      amplitude (e k).1 (e k).2 *
      P.interaction.table x.1 (e k).1 =
        (amplitude x.1 x.2 / amplitude y.1 y.2) *
          (amplitude y.1 y.2 *
            amplitude (e k).1 (e k).2 *
            P.interaction.table y.1 (e k).1)
    have hN : P.interaction.table x.1 (e k).1 =
        P.interaction.table y.1 (e k).1 := by
      exact congrArg (fun c => P.interaction.table c (e k).1) hbase
    rw [hN]
    field_simp [hy]

/-- The twin classes of the reduced moment expansion. -/
noncomputable def momentExpansionTwinClassEquiv
    (P : Presentation m)
    (amplitude : ∀ c, Fibre c → P.field.K)
    (hamp : ∀ c x, amplitude c x ≠ 0)
    (hred : ∀ c d, RowProportional P.interaction c d → c = d) :
    TwinClass (momentExpansionPresentation P amplitude).interaction ≃
      Fin m where
  toFun := fun cls => Quotient.liftOn cls
    (fun i => (momentExpansionFinEquiv (Fibre := Fibre) i).1)
    (fun i j h => by
      change RowProportional
        (momentExpansionPresentation P amplitude).interaction i j at h
      exact (momentExpansion_rowProportional_iff P amplitude hamp hred i j).mp h)
  invFun := fun c => twinClassOf
    (momentExpansionPresentation P amplitude).interaction
      (expansionRepresentative (Fibre := Fibre) c)
  left_inv := by
    intro cls
    induction cls using Quotient.inductionOn with
    | _ i =>
      change twinClassOf
        (momentExpansionPresentation P amplitude).interaction
        (expansionRepresentative (Fibre := Fibre)
          (momentExpansionFinEquiv (Fibre := Fibre) i).1) =
        twinClassOf (momentExpansionPresentation P amplitude).interaction i
      apply Quotient.sound
      exact (momentExpansion_rowProportional_iff P amplitude hamp hred _ _).mpr
        (by simp [expansionRepresentative])
  right_inv := by
    intro c
    change (momentExpansionFinEquiv (Fibre := Fibre)
      (expansionRepresentative (Fibre := Fibre) c)).1 = c
    simp [expansionRepresentative]

/-- For nonzero amplitudes and an interaction without proportional distinct rows, the moment
    expansion has exactly `m` twin classes. -/
theorem momentExpansion_twinClass_card
    (P : Presentation m)
    (amplitude : ∀ c, Fibre c → P.field.K)
    (hamp : ∀ c x, amplitude c x ≠ 0)
    (hred : ∀ c d, RowProportional P.interaction c d → c = d) :
    Fintype.card
      (TwinClass (momentExpansionPresentation P amplitude).interaction) =
        m := by
  simpa using Fintype.card_congr
    (momentExpansionTwinClassEquiv P amplitude hamp hred)

end SymPlGH.GHStatement
