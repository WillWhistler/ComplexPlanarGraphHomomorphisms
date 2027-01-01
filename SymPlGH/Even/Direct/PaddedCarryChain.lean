module

public import SymPlGH.Even.Direct.Table.TableDualChain
public import SymPlGH.Even.Direct.Table.TableSingleChain
public import SymPlGH.Problem.NativeRight.NativeRightDegreeSplitLabels
public import SymPlGH.Problem.Native.NativeCutVacuumInsert
public import SymPlGH.Problem.NativePacket.NativePacketAdjoint

/-!
# A carry with its two pads as one word packet

Lemma 14.20 (`U_X := N_t[1 → a] ⊗ X ⊗ N_t[b → 1]`,
`E_X(x) := ω ⊗ x ⊗ ω`, with `t := L` on a segment of (e) at a column vertex), Theorem 14.1 (Section 14).
A carry `X` of the right shore with the source path `a → b`, on a segment crossed by the strand `A_R`, is encoded by
the identity currents of `Bank_L` on the paths `1 → a` and `b → 1`, whose vacuum `A_R` crosses transparently: the
three letters are one word packet based at the source one, and the encoding `E_X` is the insertion of the two vacua,
paid from the cut of the carry to the cut of the word. Every carry is padded here, also one already based at the
source one (its pads are then the identity currents on the path `1 → 1`).

The cut of the padded word depends only on the power of the carry: every carry of one power has the cut `C.cut` of
that power, and every pad has the cut of the identity current of `Bank_L`.

* `padKeyL`, `carryKey`, `paddedWord`, `EvenTableLetters.paddedChain`.
* `paddedCut`, `EvenTableLetters.paddedChain_cut`: the common cut of the padded carries of one power.
* `EvenTableLetters.paddedWrite`, `EvenTableLetters.paddedRead`: the encoding and its adjoint, paid.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- The key of the pad of the shore L on the source path `a → b`: the identity current of `Bank_L`. -/
def padKeyL (a b : NativeSourceUnit period phasePeriod) : EntranceTableKey D period phasePeriod DL DR :=
  .inr (.inl (false, a, b))

/-- The key of a carry. -/
def carryKey (tag : RightCarryLabel period phasePeriod) : EntranceTableKey D period phasePeriod DL DR :=
  .inl (.inl tag)

/-- **The padded word of a carry** (Lemma 14.20): `N_L[1 → a] ⊗ X ⊗ N_L[b → 1]` for the carry `X` on the path
`a → b`. -/
def paddedWord (tag : RightCarryLabel period phasePeriod) : Word :=
  [(tableLetterIndex D DL DR (padKeyL D DL DR (nativeSourceOne C.large) tag.start), false),
    (tableLetterIndex D DL DR (carryKey D DL DR tag), false),
    (tableLetterIndex D DL DR (padKeyL D DL DR tag.finish (nativeSourceOne C.large)), false)]

/-- The insertion of the two vacua of the identity current of `Bank_L` beside a carry. -/
abbrev padInsert :=
  checkerboardPacketInsert (Y := FieldReaderClass (rightPowerConjugateRows (P := D.presentation)
    DR.control.conjugate 2)) DL.identityCutVacuum.vacuum DL.identityCutVacuum.vacuum

variable {D DL DR C}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The letters of a padded word are old letters. -/
theorem paddedWord_old (tag : RightCarryLabel period phasePeriod) :
    ∀ a ∈ paddedWord D DL DR C tag, a.1 ∈ E.oldLetters := by
  intro a ha
  simp only [paddedWord, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> exact (E.mem_oldLetters _).mpr ⟨_, rfl⟩

/-- **The padded carry as one word packet** (Lemma 14.20): the pad on `1 → a`, the carry on `a → b`, the pad on
`b → 1`, in succession, based at the source one. -/
def paddedChain (tag : RightCarryLabel period phasePeriod) : E.WordPacket (paddedWord D DL DR C tag) :=
  E.consChain (padKeyL D DL DR (nativeSourceOne C.large) tag.start) false
    (E.consChain (carryKey D DL DR tag) false
      (E.singleChain (tableLetterIndex D DL DR (padKeyL D DL DR tag.finish (nativeSourceOne C.large)), false)
        (orientedSegment D DL DR C (padKeyL D DL DR tag.finish (nativeSourceOne C.large)) false).packet
        (E.orientedCoord (padKeyL D DL DR tag.finish (nativeSourceOne C.large)) false)
        (E.orientedSegment_spec (padKeyL D DL DR tag.finish (nativeSourceOne C.large)) false).1
        (E.orientedSegment_spec (padKeyL D DL DR tag.finish (nativeSourceOne C.large)) false).2.1
        (E.orientedSegment_spec (padKeyL D DL DR tag.finish (nativeSourceOne C.large)) false).2.2.1
        (E.orientedSegment_spec (padKeyL D DL DR tag.finish (nativeSourceOne C.large)) false).2.2.2))

/-- **The encoding of a carry, paid** (Lemma 14.20): `E_X(x) = ω ⊗ x ⊗ ω` from the cut of the carry to the cut of its
padded word. -/
def paddedWrite (tag : RightCarryLabel period phasePeriod) :
    (C.packetAt DL.control tag).val.cut.PaidMap (E.paddedChain tag).packet.cut (padInsert D DL DR) :=
  DL.identityCutVacuum.encloseStatePay (C.packetAt DL.control tag).val.cut DL.identityCutVacuum

/-- The squared gauge ratio of the encoding: the square of the size of the root atom of `Bank_L`. -/
theorem paddedWrite_gauge (tag : RightCarryLabel period phasePeriod) :
    D.presentation.field.complexEmbedding ((DL.atomSizeUnit ^ 2 : D.presentation.field.Kˣ) : D.presentation.field.K) =
      star ((((E.paddedChain tag).packet.cut.gauge / (C.packetAt DL.control tag).val.cut.gauge : ℂˣ) : ℂ)) *
        (((E.paddedChain tag).packet.cut.gauge / (C.packetAt DL.control tag).val.cut.gauge : ℂˣ) : ℂ) := by
  have ratio : (((E.paddedChain tag).packet.cut.gauge / (C.packetAt DL.control tag).val.cut.gauge : ℂˣ) : ℂ) =
      (DL.labelGauge : ℂ) * (DL.labelGauge : ℂ) := by
    change (((DL.labelGauge * ((C.packetAt DL.control tag).val.cut.gauge * DL.labelGauge)) /
      (C.packetAt DL.control tag).val.cut.gauge : ℂˣ) : ℂ) = _
    rw [show DL.labelGauge * ((C.packetAt DL.control tag).val.cut.gauge * DL.labelGauge) =
      (DL.labelGauge * DL.labelGauge) * (C.packetAt DL.control tag).val.cut.gauge by ac_rfl, mul_div_cancel_right]
    rfl
  have real : star ((DL.labelGauge : ℂ)) = (DL.labelGauge : ℂ) := Complex.conj_ofReal _
  rw [ratio, star_mul, real, DL.labelGauge_sq, Units.val_pow_eq_pow_val, map_pow, sq]

/-- **The adjoint of the encoding, paid** (Lemma 14.20): the two vacua removed. -/
def paddedRead (tag : RightCarryLabel period phasePeriod) :
    (E.paddedChain tag).packet.cut.PaidMap (C.packetAt DL.control tag).val.cut (padInsert D DL DR)ᴴ :=
  (E.paddedWrite tag).adjointOfGauge DL.control.mirror DL.control.conjugate DL.control.compatible
    DL.control.edge DL.control.left DL.control.right (DL.atomSizeUnit ^ 2) (E.paddedWrite_gauge tag)

end EvenTableLetters

end SymPlGH.Record.Direct
