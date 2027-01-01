module

public import SymPlGH.Evaluation.Odd.Record.NestCorner
public import SymPlGH.Evaluation.Odd.Record.PassageCap
public import SymPlGH.Evaluation.Odd.Record.LetterCorner
public import SymPlGH.Evaluation.Odd.Record.ComponentTransport
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn
public import SymPlGH.Evaluation.Odd.Record.ProjCorners
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.InputReaders

@[expose] public section

attribute [local simp] Function.swap

/-!
# The neutral range of the nested word on the corners of the pieces

See Section 15.

When the neutral projection of the letter algebra of every piece is its corner, `Q_a = C_a` (the projections of the
pieces fix their corners), the neutral range of the nested word is its corner: `nest_U ⊗C_U nest_U^* = Rd_U ⊗ Rd_U^∨`
(`nest_projWord_oadj_eq`), by induction on the word, the crossing of `a U` being the dual letter of `a` brought past
the letter algebras of `U` by a passage isometric on their corners (`nest_oadj_nest_cons`). So every bimodule
endomorphism of the physical word with the readers on both sides is neutral (`bentNeutral_of_corner`), and the neutral
algebras act onto these endomorphisms (`endNeutral_of_corner`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {p : ℕ} {base : Fin p → Fin R.letters}

/-- **A map on a dual letter is recovered from its tensor with the letter**, by the snake:
`(cap ⊗ 1)(1 ⊗ (1 ⊗ Y) cup) = Y`. -/
theorem cap_oid_otensor_cup (snake : R.Snake) {b : Fin R.letters} {Y : R.OMap [R.dual b] [R.dual b]}
    (hY : R.OBimod laws Y) :
    HEq (ocomp laws (otensor laws (ocap laws b) (oid laws [R.dual b]))
        (otensor laws (oid laws [R.dual b]) (ocomp laws (otensor laws (oid laws [b]) Y) (ocup laws b)) :
          R.OMap ([R.dual b] ++ []) ([R.dual b] ++ [b, R.dual b]))) Y := by
  have h1Y : R.OBimod laws (otensor laws (oid laws [b]) Y) := obimod_otensor (obimod_oid laws _) hY
  have e1 : (otensor laws (oid laws [R.dual b]) (ocomp laws (otensor laws (oid laws [b]) Y) (ocup laws b)) :
        R.OMap ([R.dual b] ++ []) ([R.dual b] ++ [b, R.dual b])) =
      ocomp laws (otensor laws (oid laws [R.dual b]) (otensor laws (oid laws [b]) Y))
        (otensor laws (oid laws [R.dual b]) (ocup laws b)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) h1Y, ocomp_oid_right]
  have e2 : HEq (otensor laws (oid laws [R.dual b]) (otensor laws (oid laws [b]) Y))
      (otensor laws (oid laws [R.dual b, b]) Y) := by
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    rw [otensor_oid_oid]
    rfl
  have e3 : ocomp laws (otensor laws (ocap laws b) (oid laws [R.dual b])) (otensor laws (oid laws [R.dual b, b]) Y) =
      ocomp laws (otensor laws (oid laws []) Y) (otensor laws (ocap laws b) (oid laws [R.dual b])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hY.1, otensor_ocomp_obimod laws _ _ _ _ (obimod_ocap laws b) hY,
      ocomp_oid_left laws _ (obimod_ocap laws b).1, ocomp_oid_right]
  rw [e1]
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  refine (heq_ocomp rfl (by simp) (by simp) (heq_ocomp (by simp) (by simp) rfl HEq.rfl e2) HEq.rfl).trans ?_
  rw [e3, oid_nil_otensor laws _ hY.1, ← ocomp_assoc, snake_opened_right laws snake b]
  exact heq_of_eq (ocomp_oid_right laws Y)

/-- **The mate of an idempotent reader is idempotent**: right multiplication by the bend of `Θ` is `1 ⊗ Θ^∨`, and it is
idempotent with the bend. -/
theorem mateLetter_idem (snake : R.Snake) {b : Fin R.letters} {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ)
    (hidem : ocomp laws Θ Θ = Θ) :
    ocomp laws (mateLetter laws b Θ) (mateLetter laws b Θ) = mateLetter laws b Θ := by
  have hm := obimod_mateLetter (laws := laws) hΘ
  have hθ : R.OBimod laws (letterBend laws b Θ) := obimod_bent hΘ
  have hR : ocomp laws (otensor laws (oid laws [b]) (mateLetter laws b Θ))
      (otensor laws (oid laws [b]) (mateLetter laws b Θ)) = otensor laws (oid laws [b]) (mateLetter laws b Θ) := by
    rw [← physRMul_bent hΘ, physRMul_comp hθ hθ]
    unfold letterBend
    rw [stateMul_bent_self snake hΘ hidem]
  have hR' : otensor laws (oid laws [b]) (ocomp laws (mateLetter laws b Θ) (mateLetter laws b Θ)) =
      otensor laws (oid laws [b]) (mateLetter laws b Θ) := by
    rw [← hR, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hm, ocomp_oid_right]
  have hmm := obimod_ocomp hm hm
  have k1 := cap_oid_otensor_cup laws snake hmm
  have k2 := cap_oid_otensor_cup laws snake hm
  rw [hR'] at k1
  exact eq_of_heq (k1.symm.trans k2)

variable {rd : R.PieceReaders base} (hrb : ∀ a, R.OBimod laws (rd a))
  (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)

section Passages

variable {pass : R.Passages base} {Q : R.LetterProjections base}
  (hp : ∀ a b, R.OBimod laws (pass a b)) (hQ : ∀ a, R.OBimod laws (Q a))
  (hQi : ∀ a, ocomp laws (Q a) (Q a) = Q a)
  (hproj : ∀ a b, pass a b = ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b])))
  (hul : ∀ a b, ocomp laws (oadj laws (pass a b)) (pass a b) = otensor laws (Q a) (oid laws [b]))
  (hur : ∀ a b, ocomp laws (pass a b) (oadj laws (pass a b)) = otensor laws (oid laws [b]) (Q a))

end Passages

section Corner

variable {pass : R.Passages base} (hp : ∀ a b, R.OBimod laws (pass a b))
  (hproj : ∀ a b, pass a b = ocomp laws (pass a b) (otensor laws (pieceCorner laws rd a) (oid laws [b])))
  (hul : ∀ a b, ocomp laws (oadj laws (pass a b)) (pass a b) = otensor laws (pieceCorner laws rd a) (oid laws [b]))
  (hur : ∀ a b, ocomp laws (pass a b) (oadj laws (pass a b)) = otensor laws (oid laws [b]) (pieceCorner laws rd a))
  (hmr : ∀ a c, ocomp laws (otensor laws (mateLetter laws (base a) (rd a)) (oid laws [base c, R.dual (base c)]))
      (pass c (R.dual (base a))) =
    ocomp laws (pass c (R.dual (base a))) (otensor laws (oid laws [base c, R.dual (base c)])
      (mateLetter laws (base a) (rd a))))

end Corner

section Grade

end Grade

end RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
