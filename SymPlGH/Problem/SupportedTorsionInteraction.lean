module

public import SymPlGH.Problem.SupportedLaurentAvoidance
public import SymPlGH.Problem.AlgebraicAmplitudeSpecialization
public import SymPlGH.Problem.CaiChen.CaiChenGeneratorDecomposition

/-!
# Exact torsion specialization of a supported interaction

The Laurent substitution is a character of the original generated
entry group. It fixes that group's torsion and leaves the support
unchanged. Choosing the parameters away from the finitely many
nonzero minor equations preserves every cross-minor test.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH SymPlGH.Problem
open PlanarHom.ProductCompatibility

variable {q : ℕ} {J : Type} [Fintype J]

/-- The finite phase and free-exponent coordinates of one source table. -/
abbrev SupportedGeneratorData (P : Presentation q) (J : Type) [Fintype J] :=
  GeneratorDecomposition (J := J)
    (purificationPresentation P) (fun _ : Unit => 1) (binaryFamily P.interaction)

/-- The common number field containing the old coefficients and the
finitely many Laurent parameters. -/
def torsionParameterConstants (z : J → Qbar) : Finset Qbar := by
  classical
  exact Finset.univ.image z

/-- The field extended by the torsion parameter constants `z`. -/
abbrev supportedTorsionField (F : ExactFieldPresentation) (z : J → Qbar) :=
  F.extendFiniteQbarConstants (torsionParameterConstants z)

/-- The inclusion of the field into its torsion extension. -/
abbrev supportedTorsionFieldMap (F : ExactFieldPresentation) (z : J → Qbar) :
    F.K →ₐ[ℚ] (supportedTorsionField F z).K :=
  F.intoExtendedQbarField (torsionParameterConstants z)

def torsionParameter (F : ExactFieldPresentation) (z : J → Qbar)
    (roots : ∀ j, IsOfFinOrder (z j)) (j : J) : (supportedTorsionField F z).Kˣ := by
  classical
  exact SymPlGH.TwoSorted.amplitudeParameterUnit F (torsionParameterConstants z) (z j)
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) (finiteOrder_ne_zero (roots j))

private theorem torsionParameter_finiteOrder (F : ExactFieldPresentation) (z : J → Qbar)
    (roots : ∀ j, IsOfFinOrder (z j)) (j : J) :
    IsOfFinOrder (torsionParameter F z roots j) := by
  obtain ⟨n, positive, pow⟩ := (roots j).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, positive, ?_⟩
  apply Units.val_injective
  apply (supportedTorsionField F z).intoQbar.injective
  simp only [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one]
  exact pow

variable (P : Presentation q) (data : SupportedGeneratorData P J)
variable (z : J → Qbar) (roots : ∀ j, IsOfFinOrder (z j))

/-- The substitution acts on the original entry group and retains
its phase values in the common extension. -/
def supportedTorsionCharacter :
    ghBinaryValueGroup P →* (supportedTorsionField P.field z).Kˣ :=
  phaseExponentReplacementHom
    ((Units.map (supportedTorsionFieldMap P.field z).toMonoidHom).comp data.phase)
    data.exponent (torsionParameter P.field z roots)

/-- Every value of the supported torsion character has finite order. -/
theorem supportedTorsionCharacter_finiteOrder (g : ghBinaryValueGroup P) :
    IsOfFinOrder (supportedTorsionCharacter P data z roots g) := by
  change IsOfFinOrder (Units.map (supportedTorsionFieldMap P.field z).toMonoidHom (data.phase g) *
    ∏ j : J, torsionParameter P.field z roots j ^ (data.exponent g j).toAdd)
  apply IsOfFinOrder.mul
  · exact (Units.map (supportedTorsionFieldMap P.field z).toMonoidHom).isOfFinOrder
      (data.phase_finiteOrder g)
  · classical
    have each (s : Finset J) :
        IsOfFinOrder (∏ j ∈ s, torsionParameter P.field z roots j ^ (data.exponent g j).toAdd) := by
      induction s using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj]
        exact (torsionParameter_finiteOrder P.field z roots j).zpow.mul ih
    exact each Finset.univ

/-- The presentation with its field extended by the torsion constants. -/
abbrev supportedTorsionLift : Presentation q :=
  P.mapField (supportedTorsionField P.field z) (supportedTorsionFieldMap P.field z)

abbrev torsionLiftGroup :
    ghBinaryValueGroup P ≃* ghBinaryValueGroup (supportedTorsionLift P z) :=
  ghBinaryValueGroupFieldEquiv P (supportedTorsionLift P z)
    (supportedTorsionFieldMap P.field z).toRingHom (fun _ _ => rfl)

def liftedCharacter :
    ghBinaryValueGroup (supportedTorsionLift P z) →*
      (supportedTorsionField P.field z).Kˣ :=
  (supportedTorsionCharacter P data z roots).comp (torsionLiftGroup P z).symm.toMonoidHom

/-- The new interaction is represented in the common extension field
and still carries the source zero pattern. -/
def supportedTorsionInteraction :
    SymmetricInteraction (supportedTorsionField P.field z).K q :=
  groupMappedInteraction (supportedTorsionLift P z) (liftedCharacter P data z roots)

private theorem lifted_nonzero (i j : Fin q) (live : P.interaction.table i j ≠ 0) :
    (supportedTorsionLift P z).interaction.table i j ≠ 0 := by
  change supportedTorsionFieldMap P.field z (P.interaction.table i j) ≠ 0
  intro zero
  apply live
  exact (supportedTorsionFieldMap P.field z).injective (zero.trans (map_zero _).symm)

private theorem lift_entry (i j : Fin q) (live : P.interaction.table i j ≠ 0) :
    torsionLiftGroup P z (ghBinaryEntryOrOne P (i, j)) =
      ghBinaryEntryOrOne (supportedTorsionLift P z) (i, j) := by
  apply Subtype.ext
  apply Units.val_injective
  change supportedTorsionFieldMap P.field z (ghBinaryEntryOrOne P (i, j)).val.val =
    (ghBinaryEntryOrOne (supportedTorsionLift P z) (i, j)).val.val
  rw [ghBinaryEntryOrOne_val_of_ne P (i, j) live,
    ghBinaryEntryOrOne_val_of_ne (supportedTorsionLift P z) (i, j) (lifted_nonzero P z i j live)]
  rfl

/-- The supported torsion interaction vanishes exactly where the original interaction vanishes. -/
theorem supportedTorsionInteraction_zero_iff (i j : Fin q) :
    (supportedTorsionInteraction P data z roots).table i j = 0 ↔ P.interaction.table i j = 0 := by
  refine (groupMappedInteraction_zero_iff (supportedTorsionLift P z)
    (liftedCharacter P data z roots) i j).trans ?_
  change supportedTorsionFieldMap P.field z (P.interaction.table i j) = 0 ↔ _
  exact map_eq_zero_iff _ (supportedTorsionFieldMap P.field z).injective

/-- Where the interaction is nonzero, the supported torsion interaction is the torsion character of
    the entry. -/
theorem supportedTorsionInteraction_value_of_ne (i j : Fin q) (live : P.interaction.table i j ≠ 0) :
    (supportedTorsionInteraction P data z roots).table i j =
      (supportedTorsionCharacter P data z roots (ghBinaryEntryOrOne P (i, j))).val := by
  have h := lifted_nonzero P z i j live
  change (groupMappedInteraction (supportedTorsionLift P z) (liftedCharacter P data z roots)).table i j = _
  simp only [groupMappedInteraction, ite_eq_right h]
  rw [← lift_entry P z i j live]
  change (supportedTorsionCharacter P data z roots
    ((torsionLiftGroup P z).symm ((torsionLiftGroup P z) (ghBinaryEntryOrOne P (i, j))))).val = _
  rw [MulEquiv.symm_apply_apply]

/-- The new interaction respects collisions of products in its
embedded source table. -/
theorem supportedTorsionInteraction_hasProductMaps :
    HasProductMaps
      (fun p : Fin q × Fin q => supportedTorsionFieldMap P.field z (P.interaction.table p.1 p.2))
      (fun p : Fin q × Fin q => (supportedTorsionInteraction P data z roots).table p.1 p.2) :=
  groupMappedInteraction_hasProductMaps (supportedTorsionLift P z) (liftedCharacter P data z roots)

/-- The torsion phase is regarded as an algebraic number. Zero
entries stay zero in this Laurent table. -/
def supportedLaurentPhaseQbar (i j : Fin q) : Qbar :=
  P.field.intoQbar (ghSupportedGeneratorPhase P data i j)

/-- Integer coordinates read from the supported original entry. -/
def supportedLaurentExponent (i j : Fin q) (t : J) : ℤ :=
  (data.exponent (ghBinaryEntryOrOne P (i, j)) t).toAdd

/-- The old Laurent parameter tuple, viewed in the algebraic closure. -/
def originalLaurentParameters (t : J) : Qbar :=
  P.field.intoQbar (data.generator t).val

/-- Every original Laurent parameter is nonzero. -/
theorem originalLaurentParameters_ne_zero (t : J) :
    originalLaurentParameters P data t ≠ 0 :=
  (map_ne_zero P.field.intoQbar).mpr (data.generator t).ne_zero

/-- At the original parameter tuple the symbolic Laurent table
recovers even the zero entries of the source table. -/
theorem supportedLaurent_at_original (i j : Fin q) :
    finiteLaurentRowTable (supportedLaurentPhaseQbar P data) (supportedLaurentExponent P data)
      (originalLaurentParameters P data) i j = P.field.intoQbar (P.interaction.table i j) := by
  by_cases zero : P.interaction.table i j = 0
  · simp [finiteLaurentRowTable, supportedLaurentPhaseQbar,
      ghSupportedGeneratorPhase_zero P data i j zero, zero]
  · have factor := congrArg
      (fun g : P.field.Kˣ => P.field.intoQbar g.val)
      (data.factorization (ghBinaryEntryOrOne P (i, j)))
    change P.field.intoQbar (ghBinaryEntryOrOne P (i, j)).val.val =
      P.field.intoQbar (data.phase (ghBinaryEntryOrOne P (i, j)) *
        ∏ t : J, data.generator t ^
          (data.exponent (ghBinaryEntryOrOne P (i, j)) t).toAdd).val at factor
    rw [ghBinaryEntryOrOne_val_of_ne P (i, j) zero] at factor
    simp only [Units.val_mul, Units.coe_prod, Units.val_zpow_eq_zpow_val] at factor
    let c : P.field.K := (data.phase (ghBinaryEntryOrOne P (i, j))).val
    let v (t : J) : P.field.K := (data.generator t).val
    let e (t : J) : ℤ := (data.exponent (ghBinaryEntryOrOne P (i, j)) t).toAdd
    change P.field.intoQbar (P.interaction.table i j) =
      P.field.intoQbar (c * ∏ t : J, v t ^ e t) at factor
    rw [map_mul P.field.intoQbar, map_prod P.field.intoQbar] at factor
    simp only [map_zpow₀] at factor
    rw [finiteLaurentRowTable, supportedLaurentPhaseQbar,
      ghSupportedGeneratorPhase_of_ne P data i j zero]
    exact factor.symm

/-- The fixed-field interaction evaluates at the specified algebraic
parameters and has the same Laurent denotation in the algebraic closure. -/
theorem supportedTorsionInteraction_intoQbar (i j : Fin q) :
    (supportedTorsionField P.field z).intoQbar
      ((supportedTorsionInteraction P data z roots).table i j) =
    finiteLaurentRowTable (supportedLaurentPhaseQbar P data) (supportedLaurentExponent P data) z i j := by
  by_cases zero : P.interaction.table i j = 0
  · rw [(supportedTorsionInteraction_zero_iff P data z roots i j).mpr zero]
    simp [finiteLaurentRowTable, supportedLaurentPhaseQbar,
      ghSupportedGeneratorPhase_zero P data i j zero]
  · rw [supportedTorsionInteraction_value_of_ne P data z roots i j zero]
    let G := supportedTorsionField P.field z
    let φ := supportedTorsionFieldMap P.field z
    let g := ghBinaryEntryOrOne P (i, j)
    have phase : G.intoQbar ((Units.map φ.toMonoidHom (data.phase g)).val) =
        P.field.intoQbar (data.phase g).val := rfl
    have values (t : J) : G.intoQbar (torsionParameter P.field z roots t).val = z t := rfl
    change G.intoQbar ((phaseExponentReplacementHom ((Units.map φ.toMonoidHom).comp data.phase)
      data.exponent (torsionParameter P.field z roots) g).val) = _
    rw [phaseExponentReplacementHom_val, map_mul, map_prod]
    change G.intoQbar ((Units.map φ.toMonoidHom (data.phase g)).val) * _ = _
    rw [phase]
    simp only [map_zpow₀, values, finiteLaurentRowTable,
      supportedLaurentPhaseQbar, ghSupportedGeneratorPhase_of_ne P data i j zero,
      supportedLaurentExponent, g]


end SymPlGH.GHStatement
