module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentNeutralAct
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCornerMate
public import SymPlGH.Evaluation.Odd.Record.MiddleCut
public import SymPlGH.Evaluation.Odd.Record.WeightFaithful

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corners of the pieces through the crossing

Lemma 15.24 (the crossing of the juxtaposed word of letter algebras with the nested
word `T T^v`; the passages pass the projections), Lemma 15.17 (the projection rule), Theorem 15.20 (the readers on
both sides of a density; the genuine dual readers on the duals).

On the nested word `T T^v` of a word of pieces the readers act on `T` and their mates, in reverse order, on `T^v`
(`nestCorner`). The adjoint crossing carries this corner to the corners of the letter algebras of the pieces,
`⊗C_U nest_U^* = nest_U^* (Rd_U ⊗ Rd_U^∨)` (`projWord_oadj_nest`): the dual letter of a piece passes the later letter
algebras, and the passages are natural for the corners of the pieces and, on the physical side, for the mate of the
reader carried along (the projection rule).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The mates of the readers of a word**, on the reversed dual word: the mate of the last reader first. -/
def mateWord (rd : R.PieceReaders base) : ∀ U : List (Fin p),
    R.OMap (R.revDual (U.map base)) (R.revDual (U.map base))
  | [] => oid laws []
  | a :: U => ocast R (revDual_cons (base a) (U.map base)).symm (revDual_cons (base a) (U.map base)).symm
      (otensor laws (mateWord rd U) (mateLetter laws (base a) (rd a)))

/-- **The corner of the nested word**: the readers on `T`, their mates on `T^v`. -/
def nestCorner (rd : R.PieceReaders base) (U : List (Fin p)) : R.OMap (R.nflat base U) (R.nflat base U) :=
  otensor laws (readerWord laws rd U) (mateWord laws rd U)

variable {rd : R.PieceReaders base} (hrb : ∀ a, R.OBimod laws (rd a))

include hrb in
/-- The mate word of every word of pieces is a bimodule map. -/
theorem obimod_mateWord : ∀ U : List (Fin p), R.OBimod laws (mateWord laws rd U)
  | [] => obimod_oid laws []
  | a :: U => obimod_ocast _ _ (obimod_otensor (obimod_mateWord U) (obimod_mateLetter (hrb a)))

/-- The mate word of `a :: U` is the tensor product of the mate word of `U` with the mate letter of
`a`. -/
theorem heq_mateWord_cons (a : Fin p) (U : List (Fin p)) :
    HEq (mateWord laws rd (a :: U)) (otensor laws (mateWord laws rd U) (mateLetter laws (base a) (rd a))) :=
  heq_ocast _ _ _

/-- The nested corner of `a :: U` is the reader of `a`, then the nested corner of `U`, then the mate
letter of `a`, as a tensor product. -/
theorem heq_nestCorner_cons (a : Fin p) (U : List (Fin p)) :
    HEq (nestCorner laws rd (a :: U))
      (otensor laws (rd a) (otensor laws (nestCorner laws rd U) (mateLetter laws (base a) (rd a)))) := by
  have h1 : HEq (nestCorner laws rd (a :: U))
      (otensor laws (otensor laws (rd a) (readerWord laws rd U))
        (otensor laws (mateWord laws rd U) (mateLetter laws (base a) (rd a)))) :=
    heq_otensor rfl rfl (revDual_cons (base a) (U.map base)) (revDual_cons (base a) (U.map base)) HEq.rfl
      (heq_mateWord_cons laws a U)
  refine h1.trans ((heq_otensor_assoc _ _ _).trans ?_)
  exact heq_otensor rfl rfl (List.append_assoc (U.map base) (R.revDual (U.map base)) [R.dual (base a)]).symm
    (List.append_assoc (U.map base) (R.revDual (U.map base)) [R.dual (base a)]).symm HEq.rfl
    (heq_otensor_assoc _ _ _).symm

variable {pass : R.Passages base} (hp : ∀ a b, R.OBimod laws (pass a b))
  (hnatC : ∀ a b, ocomp laws (pass a b) (otensor laws (pieceCorner laws rd a) (oid laws [b])) =
    ocomp laws (otensor laws (oid laws [b]) (pieceCorner laws rd a)) (pass a b))
  (hmr : ∀ a c, ocomp laws (otensor laws (mateLetter laws (base a) (rd a)) (oid laws [base c, R.dual (base c)]))
      (pass c (R.dual (base a))) =
    ocomp laws (pass c (R.dual (base a))) (otensor laws (oid laws [base c, R.dual (base c)])
      (mateLetter laws (base a) (rd a))))

include hrb in
/-- **The mates of the readers slide along the nested cup to the readers**: `(1_T ⊗ Rd^∨) cup_T = (Rd ⊗ 1) cup_T`. -/
theorem mateWord_slide (snake : R.Snake) : ∀ U : List (Fin p),
    ocomp laws (otensor laws (oid laws (U.map base)) (mateWord laws rd U)) (cupWord laws (U.map base)) =
      ocomp laws (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base))))
        (cupWord laws (U.map base))
  | [] => rfl
  | a :: U => by
    have hm := obimod_mateLetter (laws := laws) (hrb a)
    have hD := obimod_cupWord laws (U.map base)
    have hRd := obimod_readerWord_of laws hrb U
    have hmW := obimod_mateWord laws hrb U
    have ih := mateWord_slide snake U
    -- the common value `(rd ⊗ ((Rd ⊗ 1) cup_w ⊗ 1)) cup`
    have hZ : R.OBimod laws (ocomp laws (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base))))
        (cupWord laws (U.map base))) := obimod_ocomp (obimod_otensor hRd (obimod_oid laws _)) hD
    -- the left side
    have hL1 : HEq (otensor laws (oid laws ((a :: U).map base)) (mateWord laws rd (a :: U)))
        (otensor laws (oid laws [base a]) (otensor laws (otensor laws (oid laws (U.map base)) (mateWord laws rd U))
          (mateLetter laws (base a) (rd a)))) := by
      have e : HEq (oid laws ((a :: U).map base)) (otensor laws (oid laws [base a]) (oid laws (U.map base))) := by
        rw [otensor_oid_oid]
        rfl
      refine (heq_otensor (by simp) (by simp) (revDual_cons (base a) (U.map base))
        (revDual_cons (base a) (U.map base)) e (heq_mateWord_cons laws a U)).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      exact heq_otensor rfl rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm HEq.rfl
        (heq_otensor_assoc _ _ _).symm
    have hcup : HEq (cupWord laws ((a :: U).map base))
        (ocomp laws (otensor laws (oid laws [base a]) (otensor laws (cupWord laws (U.map base))
          (oid laws [R.dual (base a)]))) (ocup laws (base a))) := heq_ocast _ _ _
    have eL : ocomp laws (otensor laws (oid laws [base a]) (otensor laws (otensor laws (oid laws (U.map base))
          (mateWord laws rd U)) (mateLetter laws (base a) (rd a))))
        (ocomp laws (otensor laws (oid laws [base a]) (otensor laws (cupWord laws (U.map base))
          (oid laws [R.dual (base a)]))) (ocup laws (base a))) =
        ocomp laws (otensor laws (rd a) (otensor laws (ocomp laws (otensor laws (readerWord laws rd U)
          (oid laws (R.revDual (U.map base)))) (cupWord laws (U.map base))) (oid laws [R.dual (base a)])))
          (ocup laws (base a)) := by
      rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
          (obimod_otensor (obimod_otensor (obimod_oid laws _) hmW) hm), ocomp_oid_right,
        otensor_ocomp_obimod laws _ _ _ _ hD hm, ocomp_oid_right, ih]
      -- `Z ⊗ mate = (Z ⊗ 1)(1_[] ⊗ mate)` and the mate slides to the reader along the cup of the letter
      have e1 : otensor laws (ocomp laws (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base))))
            (cupWord laws (U.map base))) (mateLetter laws (base a) (rd a)) =
          ocomp laws (otensor laws (ocomp laws (otensor laws (readerWord laws rd U)
            (oid laws (R.revDual (U.map base)))) (cupWord laws (U.map base))) (oid laws [R.dual (base a)]))
            (otensor laws (oid laws []) (mateLetter laws (base a) (rd a))) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
          ocomp_oid_left laws _ hm.1]
      have e2 : otensor laws (oid laws []) (mateLetter laws (base a) (rd a)) = mateLetter laws (base a) (rd a) :=
        oid_nil_otensor laws _ hm.1
      rw [e1, e2]
      have e3 : otensor laws (oid laws [base a]) (ocomp laws (otensor laws (ocomp laws (otensor laws
            (readerWord laws rd U) (oid laws (R.revDual (U.map base)))) (cupWord laws (U.map base)))
            (oid laws [R.dual (base a)])) (mateLetter laws (base a) (rd a))) =
          ocomp laws (otensor laws (oid laws [base a]) (otensor laws (ocomp laws (otensor laws
            (readerWord laws rd U) (oid laws (R.revDual (U.map base)))) (cupWord laws (U.map base)))
            (oid laws [R.dual (base a)]))) (otensor laws (oid laws [base a]) (mateLetter laws (base a) (rd a))) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor hZ (obimod_oid laws _)),
          ocomp_oid_right]
      rw [e3, ← ocomp_assoc, otensor_oid_mateLetter_ocup snake (hrb a)]
      unfold letterBend
      rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (hrb a) (obimod_otensor hZ (obimod_oid laws _)),
        ocomp_oid_left laws _ (hrb a).1, ocomp_oid_right]
    -- the right side
    have hR1 : HEq (otensor laws (readerWord laws rd (a :: U)) (oid laws (R.revDual ((a :: U).map base))))
        (otensor laws (rd a) (otensor laws (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base))))
          (oid laws [R.dual (base a)]))) := by
      have e : HEq (oid laws (R.revDual ((a :: U).map base)))
          (otensor laws (oid laws (R.revDual (U.map base))) (oid laws [R.dual (base a)])) := by
        rw [otensor_oid_oid]
        have key : ∀ {w w' : List (Fin R.letters)}, w = w' → HEq (oid laws w) (oid laws w') := by
          intro w w' h
          subst h
          rfl
        exact key (revDual_cons (base a) (U.map base))
      refine (heq_otensor rfl rfl (revDual_cons (base a) (U.map base)) (revDual_cons (base a) (U.map base))
        HEq.rfl e).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      exact heq_otensor rfl rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm HEq.rfl
        (heq_otensor_assoc _ _ _).symm
    have eR : ocomp laws (otensor laws (rd a) (otensor laws (otensor laws (readerWord laws rd U)
          (oid laws (R.revDual (U.map base)))) (oid laws [R.dual (base a)])))
        (ocomp laws (otensor laws (oid laws [base a]) (otensor laws (cupWord laws (U.map base))
          (oid laws [R.dual (base a)]))) (ocup laws (base a))) =
        ocomp laws (otensor laws (rd a) (otensor laws (ocomp laws (otensor laws (readerWord laws rd U)
          (oid laws (R.revDual (U.map base)))) (cupWord laws (U.map base))) (oid laws [R.dual (base a)])))
          (ocup laws (base a)) := by
      rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
          (obimod_otensor (obimod_otensor hRd (obimod_oid laws _)) (obimod_oid laws _)), ocomp_oid_right,
        otensor_ocomp_obimod laws _ _ _ _ hD (obimod_oid laws _), ocomp_oid_right]
    apply eq_of_heq
    refine (heq_ocomp rfl (by simp [revDual_cons]) (by simp [revDual_cons]) hL1 hcup).trans ?_
    refine (heq_of_eq (eL.trans eR.symm)).trans ?_
    exact (heq_ocomp rfl (by simp [revDual_cons]) (by simp [revDual_cons]) hR1 hcup).symm

include hrb in
/-- **The corner of the nested word on a bend** is the bend with the readers on both sides:
`(Rd ⊗ Rd^∨)(X ⊗ 1) cup_T = (Rd X Rd ⊗ 1) cup_T`. -/
theorem nestCorner_unbendMap (snake : R.Snake) (U : List (Fin p)) {X : R.OMap (U.map base) (U.map base)}
    (hX : R.OBimod laws X) :
    ocomp laws (nestCorner laws rd U) (ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) X)) =
      ocast R rfl (nflat_map base U) (unbendMap laws (U.map base)
        (ocomp laws (readerWord laws rd U) (ocomp laws X (readerWord laws rd U)))) := by
  have hRd := obimod_readerWord_of laws hrb U
  have hmW := obimod_mateWord laws hrb U
  have hD := obimod_cupWord laws (U.map base)
  show ocomp laws (otensor laws (readerWord laws rd U) (mateWord laws rd U))
      (ocomp laws (otensor laws X (oid laws (R.revDual (U.map base)))) (cupWord laws (U.map base))) =
    ocomp laws (otensor laws (ocomp laws (readerWord laws rd U) (ocomp laws X (readerWord laws rd U)))
      (oid laws (R.revDual (U.map base)))) (cupWord laws (U.map base))
  have e1 : otensor laws (ocomp laws (readerWord laws rd U) X) (mateWord laws rd U) =
      ocomp laws (otensor laws (ocomp laws (readerWord laws rd U) X) (oid laws (R.revDual (U.map base))))
        (otensor laws (oid laws (U.map base)) (mateWord laws rd U)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hmW.1]
  rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hX hmW, ocomp_oid_right, e1, ← ocomp_assoc,
    mateWord_slide laws hrb snake U, ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ hRd (obimod_oid laws _), ocomp_oid_right, ← ocomp_assoc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
