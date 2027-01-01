module

public import SymPlGH.Evaluation.Ordinary.Record.PhysRecordTables
public import SymPlGH.Evaluation.Ordinary.Record.RecordCodePrograms
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledParts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledRecordFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledForget
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CapWitnessData
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledCouponParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledParity
public import SymPlGH.Geometry.ContourPrograms

/-!
# The typed parity record evaluation on the physical record tables

See Section 17. On the physical record tables over the code
charge (`PhysRecordTables`), the inputs of the record evaluation from the labelled frames of the slots
(`Ribbon.nonempty_evaluation_framesL`) that concern the tables are supplied: the record field with
its embedding and conjugation, the tables and their roles with the blocks of the probe charge, the
collector of the blocks, the plane tree codes of the contour program, the value identity, the
programs printing the group codes and the scalars, and the bijection of roles and coupons
(`nonempty_evaluation_phys`). The other hypotheses are those of the labelled strand data (the label
action with the permutations of the lines, the frames and the fixed letters at every label), the numerical
family, the data of the cap rule (`CapWitnessData`), the labelled relation (E) of the frames of the atoms,
a family of label blocks of the atoms and the fibre record identity of the compiled expression over it (`hrecF`; for
the fibres of generated maps `hrecF_of_hrec` with `hrec_of_tables` or `hrec_of_charts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.BlockFrame SymPlGH.Geometry
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity LabelProp CodeLegs
open Strand
open SymPlGH.Evaluation.Ordinary.Palette (RoleParity)
open scoped Matrix

/-- The bits of an element of a finite type: the bits of its index. -/
def fintypeBits (G : Type) [Fintype G] : BitEncoding G where
  encode g := (finBitEncoding _).encode (Fintype.equivFin G g)
  decode bits := ((finBitEncoding _).decode bits).map (Fintype.equivFin G).symm
  decode_encode g := by
    show Option.map _ ((finBitEncoding _).decode ((finBitEncoding _).encode _)) = _
    rw [(finBitEncoding _).decode_encode]
    simp

/-- There is at least one compiled role. -/
theorem compiledRole_card_ne_zero (N : ℕ) (W : Type) [Fintype W] : Fintype.card (CompiledRole N W) ≠ 0 :=
  (Fintype.card_pos_iff.mpr ⟨CompiledRole.root⟩).ne'

/-- `Fintype.card (CompiledRole N W)` is nonzero. -/
instance compiledRole_card_neZero (N : ℕ) (W : Type) [Fintype W] : NeZero (Fintype.card (CompiledRole N W)) :=
  ⟨compiledRole_card_ne_zero N W⟩

namespace Ribbon

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- The collector of the blocks of the probe charge. -/
abbrev physCollect : List (LineLetter Lf.period) → Option (List (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) :=
  collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- The plane tree code of an input, printed by the contour program. -/
abbrev physCode : NonemptyConnectedPublicGraphInput → PlaneTreeCode := recordTreeCode mapContourProgram

/-- The enumeration of the roles. -/
abbrev physRoleCode :
    CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) ≃
      Fin (Fintype.card (CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))) :=
  Fintype.equivFin _

/-- The compiled scalar of an input. -/
abbrev physScalar (G : NonemptyConnectedPublicGraphInput) : R.L.K :=
  compiledScalar Lf.toPeriodicLift.period_pos (physCollect (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
    (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀)) (1 : R.L.K) (physSingleIn T R) (fun _ => 1) (physCode G)

include R in
/-- The blocks collected from a list of line occurrences contain exactly those lines, up to order. -/
theorem physCollect_perm (occ : List (LineLetter Lf.period)) (bs : List (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : physCollect occ = some bs) : (bs.flatMap (physRoles T R).words).Perm occ :=
  collectBlocks_perm _ occ bs h

/-- The value of a nonempty connected public graph is the physical scalar times the value of its
    compiled expression on the physical record tables. -/
theorem phys_value (G : NonemptyConnectedPublicGraphInput) :
    R.ι (value P G.val.val) = physScalar T R G *
      (physTables T R).value (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) :=
  physValueIdentityCode T R physCode (recordTreeCode_correct mapContourProgram) G

/-- The public group program prints the compiled groups of the physical record tables. -/
theorem physGroups_run (G : NonemptyConnectedPublicGraphInput) :
    (publicGroupsProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
        Lf.toPeriodicLift.period_pos physRoleCode).run G =
      (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G)).map
        (encodeGroup physRoleCode) :=
  publicGroupsProgram_run mapContourProgram _ _ _ _ (physRoles T R) rfl G

/-- The public scalar program computes the physical scalar. -/
theorem physScalar_run (G : NonemptyConnectedPublicGraphInput) :
    (publicScalarProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
        Lf.toPeriodicLift.period_pos (1 : R.L.K) (physSingleIn T R) (fun _ => 1)).run G = physScalar T R G :=
  publicScalarProgram_run mapContourProgram _ _ _ _ _ _ G

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
