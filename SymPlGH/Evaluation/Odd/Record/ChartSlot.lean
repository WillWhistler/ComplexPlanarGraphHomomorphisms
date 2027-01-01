module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLifts
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotReadings
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportLaws
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCorners
public import SymPlGH.Evaluation.Odd.Record.LetterCorner
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSlotCovariance
public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Evaluation.Odd.Record.VerificationPieces
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.PassageRange
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeNeutral
public import SymPlGH.Evaluation.Odd.Record.DatumExpect

@[expose] public section

attribute [local simp] Function.swap

/-!
# The local charts moved by a slot move

Lemma 15.23 (under a slot move transport the reading by precomposition with the inverse
automorphism), Section 15 (the slot twist of an actual map), Lemma 15.17 (the charts of the
pieces, the supports of the readers).

A slot move `g` of whole lifts covariant under `g`, with the passages of the types through the letters moved by the
slot twist, moves local charts: the charts of readers `Θ_a`, at the types `t_a`, give charts of the twisted readers
`α_g Θ_a` at the moved types `g t_a`, the twists of the charts (`LocalCharts.twist`). Their laws are the twisted laws
(`LocalCharts.Laws.twist`): the slot twist is multiplicative on left-linear maps, commutes with tensor products,
adjoints and casts, fixes the identities, cups and caps, and moves a central cut by the slot action; the Gram value of
a twisted state from the empty word is the moved Gram value (`gramValue_otwist`), so the supports of the twisted
readers are the moved supports (`LocalCharts.leftSupp_twist`, `LocalCharts.rightSupp_twist`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}

/-! ### Casts and twists of the structure maps of the pieces -/

/-- Twisting a cap by a slot permutation keeps it. -/
theorem otwist_ocap (g : R.Perms) (b : Fin R.letters) : otwist laws g (ocap laws b) = ocap laws b :=
  otwist_ocomplete laws g _

variable (laws) in
/-- The readers twisted by a slot move. -/
def twistReaders (g : R.Perms) (rd : R.PieceReaders base) : R.PieceReaders base :=
  fun a => otwist laws g (rd a)

/-- **The unit of the letter algebra of a twisted reader is the twisted unit.** -/
theorem otwist_pieceCup (g : R.Perms) (rd : R.PieceReaders base) (a : Fin p) :
    otwist laws g (pieceCup laws rd a) = pieceCup laws (twistReaders laws g rd) a := by
  unfold pieceCup
  rw [otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor, otwist_oid, otwist_ocup]
  rfl

/-- **The left bend of a twisted reader is the twisted bend.** -/
theorem otwist_pieceCap (g : R.Perms) (rd : R.PieceReaders base) (a : Fin p) :
    otwist laws g (pieceCap laws rd a) = pieceCap laws (twistReaders laws g rd) a := by
  unfold pieceCap
  rw [otwist_ocomp laws g (obimod_ocap laws _).1, otwist_otensor, otwist_oid, otwist_ocap]
  rfl

/-- **The neutral projection of a twisted reader is the twisted projection.** -/
theorem otwist_pieceCorner (g : R.Perms) (rd : R.PieceReaders base) (a : Fin p) :
    otwist laws g (pieceCorner laws rd a) = pieceCorner laws (twistReaders laws g rd) a := by
  unfold pieceCorner
  rw [otwist_letterCorner, otwist_pieceCup]

/-- The product of the letter algebra of a letter is fixed by the slot twists. -/
theorem otwist_pieceMul (g : R.Perms) (b : Fin R.letters) : otwist laws g (pieceMul laws b) = pieceMul laws b := by
  unfold pieceMul
  rw [otwist_ocast, otwist_otensor, otwist_otensor, otwist_oid, otwist_oid, otwist_ocap]

/-- **The Gram value of a twisted bimodule state is the moved Gram value** (Section 15). -/
theorem gramValue_otwist (g : R.Perms) {w : List (Fin R.letters)} {f : R.OMap [] w} (hf : R.OBimod laws f) :
    R.gramValue (atUnit (R.regAlgebra laws) (otwist laws g f)) =
      R.slotAction g *ᵥ R.gramValue (atUnit (R.regAlgebra laws) f) := by
  obtain ⟨hc, h⟩ := oadj_ocomp_eq_ocut_gramValue hf
  obtain ⟨-, h'⟩ := oadj_ocomp_eq_ocut_gramValue (obimod_otwist laws g hf)
  apply ocut_oid_nil_injective (laws := laws)
  rw [← h', ← otwist_oadj, ← otwist_ocomp laws g (leftLinear_oadj laws f), h, otwist_ocut laws g hc, otwist_oid]

namespace WholeLifts

variable {W : R.WholeLifts laws} {G : Subgroup R.Perms} {rd : R.PieceReaders base}

/-- **The passage of a moved type through a physical word is the twisted passage**, when the passages through the
letters are. -/
theorem heq_passPhys_slot (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G)
    (hP : ∀ t c, HEq (W.pass (W.slot g t) c) (otwist laws g (W.pass t c))) (t : W.T) :
    ∀ w : List (Fin R.letters), HEq (W.passPhys (W.slot g t) w) (otwist laws g (W.passPhys t w))
  | [] => by
    show HEq (ocast R _ _ (W.proj (W.slot g t))) (otwist laws g (ocast R _ _ (W.proj t)))
    rw [otwist_ocast]
    exact (heq_ocast _ _ _).trans ((heq_proj_slot hS hg t).trans (heq_ocast _ _ _).symm)
  | c :: w => by
    have hw := hS.word_slot g hg t
    show HEq (ocast R _ _ (ocomp laws (otensor laws (oid laws [c]) (W.passPhys (W.slot g t) w))
        (ocast R (u' := (W.word (W.slot g t) ++ [c]) ++ w) (v' := [c] ++ (W.word (W.slot g t) ++ w)) _ _
          (otensor laws (W.pass (W.slot g t) c) (oid laws w)))))
      (otwist laws g (ocast R _ _ (ocomp laws (otensor laws (oid laws [c]) (W.passPhys t w))
        (ocast R (u' := (W.word t ++ [c]) ++ w) (v' := [c] ++ (W.word t ++ w)) _ _
          (otensor laws (W.pass t c) (oid laws w))))))
    rw [otwist_ocast, otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor, otwist_oid, otwist_ocast,
      otwist_otensor, otwist_oid]
    refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
    refine heq_ocomp (by rw [hw]) (by rw [hw]) (by rw [hw]) ?_ ?_
    · exact heq_otensor rfl rfl (by rw [hw]) (by rw [hw]) HEq.rfl (heq_passPhys_slot hS hg hP t w)
    · refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      exact heq_otensor (by rw [hw]) (by rw [hw]) rfl rfl (hP t c) HEq.rfl

namespace LocalCharts

variable (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G) (Ch : W.LocalCharts rd)

/-- **The local charts moved by a slot move**: the charts of the twisted readers at the moved types, the twists of the
charts. -/
def twist : W.LocalCharts (twistReaders laws g rd) where
  ty a := W.slot g (Ch.ty a)
  chart a := ocast R (hS.word_slot g hg (Ch.ty a)).symm rfl (otwist laws g (Ch.chart a))

/-- The type of the twisted chart is the slot move of the type. -/
theorem twist_ty (a : Fin p) : (Ch.twist hS hg).ty a = W.slot g (Ch.ty a) :=
  rfl

/-- The twisted chart is the twist of the chart. -/
theorem heq_twist_chart (a : Fin p) : HEq ((Ch.twist hS hg).chart a) (otwist laws g (Ch.chart a)) :=
  show HEq (ocast R (hS.word_slot g hg (Ch.ty a)).symm rfl (otwist laws g (Ch.chart a))) _ from heq_ocast _ _ _

/-- **The left supports of the twisted readers are the moved supports**, when the slot move keeps the dimensions. -/
theorem leftSupp_twist (hdim : ∀ t, W.dim (W.slot g t) = W.dim t) (hrb : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    (Ch.twist hS hg).leftSupp a = R.slotAction g *ᵥ Ch.leftSupp a := by
  unfold leftSupp
  rw [twist_ty, hdim, ← otwist_pieceCup,
    gramValue_otwist g (show R.OBimod laws (pieceCup laws rd a) from
      obimod_ocomp (obimod_otensor (hrb a) (obimod_oid laws _)) (obimod_ocup laws _)),
    Matrix.mulVec_smul]

/-- **The right supports of the twisted readers are the moved supports.** -/
theorem rightSupp_twist (hdim : ∀ t, W.dim (W.slot g t) = W.dim t) (hrb : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    (Ch.twist hS hg).rightSupp a = R.slotAction g *ᵥ Ch.rightSupp a := by
  unfold rightSupp
  rw [twist_ty, hdim, ← otwist_pieceCap, ← otwist_oadj,
    gramValue_otwist g (show R.OBimod laws (oadj laws (pieceCap laws rd a)) from
      obimod_oadj laws (obimod_ocomp (obimod_ocap laws _) (obimod_otensor (obimod_oid laws _) (hrb a)))),
    Matrix.mulVec_smul]

/-- **The left supports of the readers are central.** -/
theorem isCentral_leftSupp (hrb : ∀ a, R.OBimod laws (rd a)) (a : Fin p) : R.IsCentral (Ch.leftSupp a) :=
  R.isCentral_smul _ (oadj_ocomp_eq_ocut_gramValue (show R.OBimod laws (pieceCup laws rd a) from
    obimod_ocomp (obimod_otensor (hrb a) (obimod_oid laws _)) (obimod_ocup laws _))).1

/-- **The laws of the twisted charts** (Section 15): lawful charts of bimodule readers, moved by a slot
move of the covariance group that keeps the dimensions, moves the passages of the types through the letters by the
slot twist and reaches every type, are lawful charts of the twisted readers. -/
theorem Laws.twist (hW : W.Laws) (hl : Ch.Laws) (hdim : ∀ t, W.dim (W.slot g t) = W.dim t)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hP : ∀ t c, HEq (W.pass (W.slot g t) c) (otwist laws g (W.pass t c)))
    (hsurj : ∀ t, ∃ t₀, W.slot g t₀ = t) : (Ch.twist hS hg).Laws where
  obimod_chart a := obimod_ocast _ rfl (obimod_otwist laws g (hl.obimod_chart a))
  chart_proj a := by
    have hw := hS.word_slot g hg (Ch.ty a)
    apply eq_of_heq
    refine (heq_ocomp hw hw rfl (heq_twist_chart hS hg Ch a) (heq_proj_slot hS hg (Ch.ty a))).trans ?_
    rw [← otwist_ocomp laws g (hl.obimod_chart a).1, hl.chart_proj a]
    exact (heq_twist_chart hS hg Ch a).symm
  corner_chart a := by
    have hw := hS.word_slot g hg (Ch.ty a)
    apply eq_of_heq
    refine (heq_ocomp hw rfl rfl HEq.rfl (heq_twist_chart hS hg Ch a)).trans ?_
    rw [← otwist_pieceCorner, ← otwist_ocomp laws g (pieceCorner_bimod hrb a).1, hl.corner_chart a]
    exact (heq_twist_chart hS hg Ch a).symm
  chart_mul a := by
    have hw := hS.word_slot g hg (Ch.ty a)
    have hww : W.word (W.slot g (Ch.ty a)) ++ W.word (W.slot g (Ch.ty a)) = W.word (Ch.ty a) ++ W.word (Ch.ty a) := by
      rw [hw]
    apply eq_of_heq
    refine (heq_ocomp hww hw rfl (heq_twist_chart hS hg Ch a) (heq_mul_slot hS hg (Ch.ty a))).trans ?_
    rw [← otwist_ocomp laws g (hl.obimod_chart a).1, hl.chart_mul a,
      otwist_ocomp laws g (show R.LeftLinear (pieceMul laws (base a)) from
        leftLinear_ocast _ _ (leftLinear_otensor laws _ _)), otwist_pieceMul, otwist_otensor]
    exact heq_ocomp hww.symm rfl rfl HEq.rfl
      (heq_otensor hw.symm rfl hw.symm rfl (heq_twist_chart hS hg Ch a).symm (heq_twist_chart hS hg Ch a).symm)
  chart_unit a := by
    have hw := hS.word_slot g hg (Ch.ty a)
    apply eq_of_heq
    refine (heq_ocomp rfl hw rfl (heq_twist_chart hS hg Ch a) (heq_unit_slot hS hg (Ch.ty a))).trans ?_
    rw [← otwist_ocomp laws g (hl.obimod_chart a).1, hl.chart_unit a, otwist_pieceCup]
  chart_pass a t := by
    obtain ⟨t₀, rfl⟩ := hsurj t
    have hw := hS.word_slot g hg (Ch.ty a)
    have hw0 := hS.word_slot g hg t₀
    have hid : HEq (oid laws (W.word (W.slot g t₀))) (oid laws (W.word t₀)) := by rw [hw0]
    apply eq_of_heq
    refine HEq.trans (b := otwist laws g (ocomp laws (W.passPhys t₀ [base a, R.dual (base a)])
      (otensor laws (oid laws (W.word t₀)) (Ch.chart a)))) ?_
      (HEq.trans (b := otwist laws g (ocomp laws (otensor laws (Ch.chart a) (oid laws (W.word t₀)))
        (W.cross t₀ (Ch.ty a)))) (heq_of_eq (congrArg _ (hl.chart_pass a t₀))) ?_)
    · rw [otwist_ocomp laws g (obimod_passPhys hW t₀ _).1, otwist_otensor, otwist_oid]
      exact heq_ocomp (by simp only [twist_ty, hw0, hw]) (by simp only [hw0]) (by simp only [hw0])
        (heq_passPhys_slot hS hg hP t₀ _)
        (heq_otensor hw0 hw0 hw rfl hid (heq_twist_chart hS hg Ch a))
    · rw [otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor, otwist_oid]
      exact heq_ocomp (by simp only [twist_ty, hw0, hw]) (by simp only [twist_ty, hw0, hw]) (by simp only [hw0])
        (heq_otensor hw.symm rfl hw0.symm hw0.symm (heq_twist_chart hS hg Ch a).symm hid.symm)
        (heq_cross_slot hS hg t₀ (Ch.ty a)).symm
  chart_adj_chart a := by
    have hw := hS.word_slot g hg (Ch.ty a)
    rw [leftSupp_twist hS hg Ch hdim hrb a]
    apply eq_of_heq
    refine (heq_ocomp hw rfl hw (heq_oadj hw rfl (heq_twist_chart hS hg Ch a)) (heq_twist_chart hS hg Ch a)).trans ?_
    rw [← otwist_oadj, ← otwist_ocomp laws g (leftLinear_oadj laws _), hl.chart_adj_chart a,
      otwist_ocut laws g (isCentral_leftSupp Ch hrb a)]
    exact heq_ocut_of hw.symm hw.symm (heq_proj_slot hS hg (Ch.ty a)).symm _
  chart_chart_adj a := by
    have hw := hS.word_slot g hg (Ch.ty a)
    apply eq_of_heq
    refine (heq_ocomp rfl hw rfl (heq_twist_chart hS hg Ch a) (heq_oadj hw rfl (heq_twist_chart hS hg Ch a))).trans ?_
    rw [← otwist_oadj, ← otwist_ocomp laws g (hl.obimod_chart a).1, hl.chart_chart_adj a, otwist_pieceCorner]
  leftSupp_idem a := by
    rw [leftSupp_twist hS hg Ch hdim hrb a, ← R.slotAction_prod laws, hl.leftSupp_idem a]
  rightSupp_idem a := by
    rw [rightSupp_twist hS hg Ch hdim hrb a, ← R.slotAction_prod laws, hl.rightSupp_idem a]

end LocalCharts

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
