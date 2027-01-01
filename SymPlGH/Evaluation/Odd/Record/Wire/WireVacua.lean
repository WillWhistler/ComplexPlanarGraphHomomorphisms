module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacuaSplit
public import SymPlGH.Evaluation.Odd.Record.Instances.TrivialVacua
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftTrace
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTransport

/-!
# The realized host of the cell as record vacua at the positions of its slot pair

At the support pair the host is its own host: the host passages restrict to the base
lift by the naturality of the vacuum alone, and the whole transported lift is used (Lemmas 15.16 and 15.17).

The uncut host of the cell, read at the whole reference, is a vacuum at each position of the orbit of its slot pair
(`WireCell`): one host word for every position, and at each position its projection, its product, its unit, its
passages through every letter, its block cuts on the whole host and the supports of its blocks; its incidences, its
block dimension with the square root in the field, and the slot data for a group of slot permutations, which move the
positions. The block labels are global across the components of the host (Lemma 15.17): the block cut of a label is the
sum over the components of the block with that label, and the passages through the letters carry each block cut to
itself. It is a family of realized vacua at the whole reference (`WireCell.vacua`). When each vacuum is a vacuum at the
whole reference with the supports of its blocks, the crossings of the vacua and their passages satisfy their laws
(`WireCell.Laws`), its record laws hold (`WireCell.record_laws`), its whole lifts satisfy their laws
(`WireCell.lifts_laws`), their ambient words are nonempty (`WireCell.lifts_word_ne_nil`) and the trace of a whole lift
cut below its incidence is the square of the block dimension times the trace of the cut
(`WireCell.trace_ocut_proj_of_le`).

At a reading, the types of the pieces are determined at the root: each piece reads one pair of blocks at one vacuum and
one incidence, the incidence of the type above the root, and the slot moves fixing the root move the types as the whole
lifts do (`RecordVacua.PiecePairs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ### The host of the cell at the positions of its slot pair -/

variable (laws : R.Laws) in
/-- **The realized host of the cell at the positions of its slot pair** (Lemmas 15.16 and 15.17): one host word for
every position; at each position the projection, product and unit of the host,
its passages through every letter, its block cuts on the whole host and the supports of its blocks (central
self-adjoint idempotents acting equally on both sides of every letter, each block cut lying on its support); the
incidences (central self-adjoint idempotents acting equally on both sides of every letter), the block dimension with
its square root in the field, and the slot moves of the positions, the blocks and the incidences for a group of slot
permutations, under which the block cuts, the supports and the incidences are covariant. -/
structure WireCell where
  /-- The positions: the orbit of the slot pair of the cell. -/
  V : Type
  /-- The host word, the same at every position. -/
  host : List (Fin R.letters)
  /-- The projection of the host at a position. -/
  e : V → R.OMap host host
  /-- The product of the host at a position. -/
  mul : V → R.OMap (host ++ host) host
  /-- The unit of the host at a position. -/
  unit : V → R.OMap [] host
  /-- The passages of the host through the letters at a position. -/
  pass : V → ∀ c : Fin R.letters, R.OMap (host ++ [c]) ([c] ++ host)
  /-- The blocks, with the same labels at every position. -/
  ι : Type
  /-- The block cuts on the whole host, with global labels: the sum over the components of the block of each label. -/
  Q : V → ι → R.OMap host host
  /-- The support of a block at a position. -/
  s : V → ι → R.Reg → L.K
  /-- The incidences. -/
  Inc : Type
  /-- The central projection of an incidence. -/
  z : Inc → R.Reg → L.K
  /-- The block dimension. -/
  dB : ℕ
  /-- The square root of the block dimension in the field. -/
  root : L.K
  /-- The slot move of a position. -/
  slotV : R.Perms → V → V
  /-- The slot move of a block. -/
  slotι : R.Perms → ι → ι
  /-- The slot move of an incidence. -/
  slotInc : R.Perms → Inc → Inc
  /-- The group of the slot permutations for which the blocks, the supports and the incidences are covariant. -/
  slotGroup : Subgroup R.Perms
  obimod_e : ∀ v, R.OBimod laws (e v)
  obimod_mul : ∀ v, R.OBimod laws (mul v)
  obimod_unit : ∀ v, R.OBimod laws (unit v)
  obimod_pass : ∀ v c, R.OBimod laws (pass v c)
  obimod_Q : ∀ v i, R.OBimod laws (Q v i)
  z_central : ∀ d, R.IsCentral (z d)
  z_star : ∀ d, R.star (z d) = z d
  z_idem : ∀ d, R.prod (z d) (z d) = z d
  z_letter : ∀ d c, ocut R (z d) (oid laws [c]) = rcut laws (z d) (oid laws [c])
  s_central : ∀ v i, R.IsCentral (s v i)
  s_star : ∀ v i, R.star (s v i) = s v i
  s_idem : ∀ v i, R.prod (s v i) (s v i) = s v i
  s_letter : ∀ v i c, ocut R (s v i) (oid laws [c]) = rcut laws (s v i) (oid laws [c])
  Q_s : ∀ v i, ocut R (s v i) (Q v i) = Q v i
  root_spec : L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ)
  slot_Q : ∀ g ∈ slotGroup, ∀ v i, otwist laws g (Q v i) = Q (slotV g v) (slotι g i)
  slot_s : ∀ g ∈ slotGroup, ∀ v i, R.slotAction g *ᵥ s v i = s (slotV g v) (slotι g i)
  slot_z : ∀ g ∈ slotGroup, ∀ d, R.slotAction g *ᵥ z d = z (slotInc g d)
  slot_surj : ∀ g ∈ slotGroup, ∀ (v' : V) (i' j' : ι) (d' : Inc),
    ∃ (v : V) (i j : ι) (d : Inc), slotV g v = v' ∧ slotι g i = i' ∧ slotι g j = j' ∧ slotInc g d = d'

variable {laws : R.Laws}

/-- **The whole reference acts as the identity of the empty word.** -/
theorem unitComponent_oW : (unitComponent laws).oW = 𝟙 (𝟙_ (WordCat laws)) := by
  have h : R.refCentral laws R.unit = 1 := Subtype.ext (leftMulC_unit laws)
  show (R.openedUnitIso laws).inv ≫ Chains.BimCat.centralUnit (R.refCentral laws R.unit)
    (refCentral_comm (R.isCentral_unit laws)) ≫ (R.openedUnitIso laws).hom = 𝟙 _
  simp only [h, Chains.BimCat.centralUnit_one]
  erw [Category.id_comp, Iso.inv_hom_id]

/-- **The cut by the whole reference is the identity**: every map of an opened word absorbs it. -/
theorem lact_unitComponent {H : WordCat laws} (f : H ⟶ H) :
    SymPlGH.Decision.Spaces.Pair.lact (unitComponent laws).oW H ≫ f = f := by
  rw [unitComponent_oW]
  simp [SymPlGH.Decision.Spaces.Pair.lact]

namespace WireCell

variable (C : WireCell laws)

/-- **The host of the cell as a family of realized vacua at the whole reference**, one at each position. -/
def vacua : RecordVacua laws where
  toWordComponent := unitComponent laws
  V := C.V
  host _ := C.host
  e := C.e
  mul := C.mul
  unit := C.unit
  pass := C.pass
  ι _ := C.ι
  Q := C.Q
  s := C.s
  Inc _ := C.Inc
  z _ := C.z
  b _ := C.dB
  sqrtb _ := C.root
  slotV := C.slotV
  slotι g _ := C.slotι g
  slotInc g _ := C.slotInc g
  slotGroup := C.slotGroup
  obimod_e := C.obimod_e
  obimod_mul := C.obimod_mul
  obimod_unit := C.obimod_unit
  obimod_pass := C.obimod_pass
  obimod_Q := C.obimod_Q
  cut_e _ := ocut_unit laws _
  cut_mul _ := ocut_unit laws _
  cut_unit _ := ocut_unit laws _
  cut_pass _ _ := ocut_unit laws _
  cut_Q _ _ := ocut_unit laws _
  z_central _ := C.z_central
  z_star _ := C.z_star
  z_idem _ := C.z_idem
  z_letter _ := C.z_letter
  z_le _ d := R.prod_unit_left' laws (C.z d)
  s_central := C.s_central
  s_star := C.s_star
  s_idem := C.s_idem
  s_letter := C.s_letter
  s_le v i := R.prod_unit_left' laws (C.s v i)
  Q_s := C.Q_s
  sqrtb_spec _ := C.root_spec
  slot_host _ _ := rfl
  slot_Q g hg v i := C.slot_Q g hg v i
  slot_s g hg v i := C.slot_s g hg v i
  slot_z g hg _ d := C.slot_z g hg d
  slot_surj g hg v' i' j' d' := by
    obtain ⟨v, i, j, d, rfl, rfl, rfl, rfl⟩ := C.slot_surj g hg v' i' j' d'
    exact ⟨v, i, j, d, rfl⟩

/-- **The laws of the host of the cell** (Lemmas 15.16 and 15.17): a nonempty host word; at each
position a vacuum at the whole reference with its centre column, its block cuts and the supports of its blocks; the
crossings of the vacua and their passages through the letters satisfying their laws; cup and cap squares; the right
closure of each block cut the block dimension times the support of the block. -/
structure Laws : Prop where
  host_ne : C.host ≠ []
  vac : ∀ v, SuppVacLaws (wordDagger laws) (C.vacua.rH v) C.vacua.oW (C.vacua.rE v) (C.vacua.rM v)
    (C.vacua.rU v) (C.vacua.rX v v) (C.vacua.rQ v) C.dB (C.vacua.sW v)
  cross : C.vacua.CrossLaws
  letter : C.vacua.LetterLaws
  cupCap : C.vacua.CupCap
  trD : ∀ v i, bendTrace laws C.host (C.Q v i) = (C.dB : L.K) • ocut R (C.s v i) (oid laws [])

variable {C}

/-- **The record laws of the host of the cell.** -/
theorem record_laws (hC : C.Laws) : C.vacua.RecordLaws :=
  C.vacua.recordLaws_of hC.vac hC.cross hC.letter

variable (C) in
/-- **The whole lifts of the host of the cell.** -/
abbrev lifts : R.WholeLifts laws := C.vacua.wholeLifts

/-- **The laws of the whole lifts of the host of the cell.** -/
theorem lifts_laws (hC : C.Laws) : (lifts C).Laws :=
  C.vacua.wholeLifts_laws_of (record_laws hC) hC.cupCap

/-- **The ambient word of every whole type is nonempty**: it is the host word written twice. -/
theorem lifts_word_ne_nil (hC : C.Laws) (t : C.vacua.WT) : (lifts C).word t ≠ [] := fun h =>
  hC.host_ne (List.append_eq_nil_iff.1 h).1

/-- **The trace of a whole lift cut below its incidence** (Lemma 15.16): the square of the block dimension times the
trace of the cut. -/
theorem trace_ocut_proj_of_le (hC : C.Laws) (hs : R.Snake) (hb : R.StandardBends) (t : C.vacua.WT)
    {p : R.Reg → L.K} (hp : R.IsCentral p) (hle : R.prod p ((lifts C).inc t) = p) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R p ((lifts C).proj t))) =
      ((lifts C).dim t : L.K) ^ 2 * Matrix.trace (R.leftMul p) :=
  C.vacua.trace_ocut_proj_of_le hs hb hC.trD t hp hle

end WireCell

/-! ### The types of the pieces at the root -/

namespace RecordVacua

variable (V : VerificationData R laws) (X : RecordVacua laws) (c₀ : R.Reg → L.K)

/-- **The types of the pieces determined at the root** (Section 15): one vacuum, and for each
piece a pair of its blocks and an incidence, the incidence of the type above the root; the slot moves of the group
fixing the root move the types of the pieces as the whole lifts move them. -/
structure PiecePairs where
  /-- The vacuum of the reading. -/
  Z : X.V
  /-- The pair of blocks read by a piece. -/
  pairOf : Fin V.pieces → X.ι Z × X.ι Z
  /-- The incidence of a piece. -/
  inc : Fin V.pieces → X.Inc Z
  below : ∀ a, R.prod c₀ (X.wholeLifts.inc ⟨Z, (pairOf a).1, (pairOf a).2, inc a⟩) = c₀
  ty_slot : ∀ g ∈ X.slotGroup, ∀ a, R.slotAction g *ᵥ c₀ = c₀ →
    (⟨Z, (pairOf (V.pieceTw g a)).1, (pairOf (V.pieceTw g a)).2, inc (V.pieceTw g a)⟩ : X.WT) =
      X.wholeLifts.slot g ⟨Z, (pairOf a).1, (pairOf a).2, inc a⟩

variable {V X c₀}

/-- **The whole type of a piece.** -/
def PiecePairs.ty (P : X.PiecePairs V c₀) (a : Fin V.pieces) : X.WT :=
  ⟨P.Z, (P.pairOf a).1, (P.pairOf a).2, P.inc a⟩

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
