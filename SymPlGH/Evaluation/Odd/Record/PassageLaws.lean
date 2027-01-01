module

public import SymPlGH.Evaluation.Odd.Record.PassCompress

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of the supplied passages, compressed to the pieces

Section 15 (the half-passages of the bundles: unitary, natural for the structural arrows, their
products and units), Lemma 15.17 (the projection rule), Lemmas 15.17 and 15.24.

`PassageLaws laws π Q` collects the laws of the supplied passages of `VerificationInput` for passages `π` of the letter
algebras on the ranges of projections `Q`: bimodule maps, unitary from the range of `Q_a ⊗ 1` onto the range of
`1 ⊗ Q_a`, carrying the cups of the letters past the ranges, and passing the compressed products, units and cabled
symmetries.

`PassageLaws.restrict`: let `π` satisfy the laws on the ranges of self-adjoint bimodule projections `P`, and let
`Q_a ≤ P_a` be self-adjoint idempotent bimodule maps whose ranges `π` passes, `π a b (Q_a ⊗ 1) = (1 ⊗ Q_a) π a b`. Then
the compressed passages `π_Q a b = π a b (Q_a ⊗ 1)` satisfy the laws on the ranges of `Q`: the unitarity from
`Q P Q = Q`, the cups from `Q_a ⊗ cup = (P_a ⊗ cup) Q_a`, the naturality from `Q f Q = Q (P f P) Q` and the
naturality of `⊗Q` (`passNatural_projWord_of`), carried to the compressed passages by
`passNatural_compressPass`. `PassageLaws.restrict_projSlot`: the projection rule for `Q_c` on the word `[c, c^v]`,
`passLetter π c [a] (P_a ⊗ Q_c) = (Q_c ⊗ P_a) passLetter π c [a]`, gives the field `pass_projSlot` of the compressed
passages.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}

variable (laws) in
/-- **The laws of the supplied passages of the letter algebras on the ranges of `Q`** (Section 15):
the passage fields of `VerificationInput` other than the projection rule. -/
structure PassageLaws (pass : R.Passages base) (Q : R.LetterProjections base) : Prop where
  bimod : ∀ a b, R.OBimod laws (pass a b)
  proj : ∀ a b, pass a b = ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b]))
  unitary_left : ∀ a b, ocomp laws (oadj laws (pass a b)) (pass a b) = otensor laws (Q a) (oid laws [b])
  unitary_right : ∀ a b, ocomp laws (pass a b) (oadj laws (pass a b)) = otensor laws (oid laws [b]) (Q a)
  cup : ∀ a c, ocomp laws (passLetter laws pass c [a]) (otensor laws (Q a) (ocup laws (base c))) =
    otensor laws (ocup laws (base c)) (Q a)
  natural_mul : ∀ a, R.PassNatural laws pass (compress laws Q (letterMul laws a))
  natural_unit : ∀ a, R.PassNatural laws pass (compress laws Q (U := []) (V := [a]) (letterUnit laws a))
  natural_symm : ∀ a c, R.PassNatural laws pass (compress laws Q (RecordDatum.symm laws pass a c))

variable (laws) in
/-- **The supplied passages of the neutral letter algebras, with the projections of the pieces**
(Lemmas 15.16, 15.17 and 15.24): passages `ρ` of the letter algebras satisfying the passage laws on
the ranges of self-adjoint bimodule
projections `P` (the neutral ranges), and projections `Q` of the pieces below
`P` whose ranges `ρ` passes, with the projection rule for `Q_c` on the physical word `[c, c^v]`. -/
structure LetterPassageInput (Q : R.LetterProjections base) where
  /-- The passages of the letter algebras past the letters. -/
  ρ : R.Passages base
  /-- The neutral projections of the letter algebras. -/
  P : R.LetterProjections base
  passage : PassageLaws laws ρ P
  P_bimod : ∀ a, R.OBimod laws (P a)
  P_adj : ∀ a, oadj laws (P a) = P a
  /-- The projections of the pieces lie below the neutral projections. -/
  le : ∀ a, ocomp laws (P a) (Q a) = Q a
  /-- The passages pass the ranges of the projections of the pieces. -/
  natural_piece : ∀ a b, ocomp laws (ρ a b) (otensor laws (Q a) (oid laws [b])) =
    ocomp laws (otensor laws (oid laws [b]) (Q a)) (ρ a b)
  /-- The projection rule for the projection of a piece on the physical word `[c, c^v]`. -/
  projSlot : ∀ a c, ocomp laws (passLetter laws ρ c [a]) (otensor laws (P a) (Q c)) =
    ocomp laws (otensor laws (Q c) (P a)) (passLetter laws ρ c [a])

/-- `(Q_a ⊗ 1) ⊗Q_{[a, c]} = ⊗Q_{[a, c]}`. -/
theorem otensor_oid_projWord_absorb (Q : R.LetterProjections base) (hQb : ∀ a, R.OBimod laws (Q a))
    (hQi : ∀ a, ocomp laws (Q a) (Q a) = Q a) (a c : Fin p) :
    ocomp laws (otensor laws (Q a) (oid laws [base c, R.dual (base c)])) (projWord laws Q [a, c]) =
      projWord laws Q [a, c] := by
  apply eq_of_heq
  have hT : HEq (projWord laws Q [a, c]) (otensor laws (Q a) (projWord laws Q [c])) := heq_ocast _ _ _
  refine (heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat])
    (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl (heq_oid (by simp [jflat]))) hT).trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ (hQb a) (obimod_oid laws _), hQi,
    ocomp_oid_left laws _ (leftLinear_projWord laws Q hQb [c])]
  exact hT.symm

variable {π : R.Passages base} {P Q : R.LetterProjections base}

/-- **The passage laws pass to the ranges of smaller projections passed by the passages** (Section 15). -/
theorem PassageLaws.restrict (h : PassageLaws laws π P) (hPb : ∀ a, R.OBimod laws (P a))
    (hPa : ∀ a, oadj laws (P a) = P a) (hQb : ∀ a, R.OBimod laws (Q a))
    (hQi : ∀ a, ocomp laws (Q a) (Q a) = Q a) (hQa : ∀ a, oadj laws (Q a) = Q a)
    (hQP : ∀ a, ocomp laws (P a) (Q a) = Q a)
    (hnat : ∀ a b, ocomp laws (π a b) (otensor laws (Q a) (oid laws [b])) =
      ocomp laws (otensor laws (oid laws [b]) (Q a)) (π a b)) :
    PassageLaws laws (compressPass laws π Q) Q := by
  have hQP' : ∀ a, ocomp laws (Q a) (P a) = Q a := by
    intro a
    have e := congrArg (oadj laws) (hQP a)
    rwa [oadj_ocomp, hPa, hQa] at e
  refine ⟨obimod_compressPass h.bimod hQb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the passages are compressed on the input
    intro a b
    show ocomp laws (π a b) (otensor laws (Q a) (oid laws [b])) =
      ocomp laws (ocomp laws (π a b) (otensor laws (Q a) (oid laws [b]))) (otensor laws (Q a) (oid laws [b]))
    rw [← ocomp_assoc, ← otensor_ocomp_oid _ _ (hQb a), hQi]
  · -- `π_Q^* π_Q = (Q ⊗ 1)(P ⊗ 1)(Q ⊗ 1) = Q ⊗ 1`
    intro a b
    show ocomp laws (oadj laws (ocomp laws (π a b) (otensor laws (Q a) (oid laws [b]))))
      (ocomp laws (π a b) (otensor laws (Q a) (oid laws [b]))) = otensor laws (Q a) (oid laws [b])
    rw [oadj_ocomp, oadj_otensor laws _ _ (hQb a).2.2 (leftComm_oid laws _), hQa, oadj_oid, ← ocomp_assoc,
      ocomp_assoc laws (oadj laws (π a b)), h.unitary_left a b, ← otensor_ocomp_oid _ _ (hQb a), hQP,
      ← otensor_ocomp_oid _ _ (hQb a), hQi]
  · -- `π_Q π_Q^* = π (Q ⊗ 1) π^* = (1 ⊗ Q) π π^* = (1 ⊗ Q)(1 ⊗ P) = 1 ⊗ Q`
    intro a b
    show ocomp laws (ocomp laws (π a b) (otensor laws (Q a) (oid laws [b])))
      (oadj laws (ocomp laws (π a b) (otensor laws (Q a) (oid laws [b])))) = otensor laws (oid laws [b]) (Q a)
    rw [oadj_ocomp, oadj_otensor laws _ _ (hQb a).2.2 (leftComm_oid laws _), hQa, oadj_oid, ← ocomp_assoc,
      ocomp_assoc laws (otensor laws (Q a) (oid laws [b])), ← otensor_ocomp_oid _ _ (hQb a), hQi,
      ocomp_assoc laws (π a b), hnat a b, ← ocomp_assoc, h.unitary_right a b,
      ← oid_otensor_ocomp _ _ (hQb a), hQP']
  · -- the cups pass: `Q_a ⊗ cup = (P_a ⊗ cup) Q_a`
    intro a c
    have hcup := obimod_ocup laws (base c)
    have eA : ocomp laws (otensor laws (Q a) (oid laws [base c, R.dual (base c)]))
        (otensor laws (Q a) (ocup laws (base c))) = otensor laws (Q a) (ocup laws (base c)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (hQb a) (obimod_oid laws _), hQi, ocomp_oid_left laws _ hcup.1]
    have e1 : otensor laws (Q a) (ocup laws (base c)) =
        ocomp laws (v := [base a, R.dual (base a)] ++ []) (otensor laws (P a) (ocup laws (base c)))
          (otensor laws (Q a) (oid laws [])) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (hQb a) hcup, hQP, ocomp_oid_right]
    have e2 : ocomp laws (otensor laws (ocup laws (base c)) (P a) :
          R.OMap ([] ++ [base a, R.dual (base a)]) ([base c, R.dual (base c)] ++ [base a, R.dual (base a)]))
        (otensor laws (Q a) (oid laws []) :
          R.OMap ([base a, R.dual (base a)] ++ []) ([base a, R.dual (base a)] ++ [])) =
        otensor laws (ocup laws (base c)) (Q a) := by
      apply eq_of_heq
      have e3 : HEq (otensor laws (Q a) (oid laws [])) (otensor laws (oid laws []) (Q a)) :=
        ((heq_of_eq (otensor_oid_nil laws _ (hQb a).1)).trans (heq_ocast _ _ _)).trans
          (heq_of_eq (oid_nil_otensor laws _ (hQb a).1)).symm
      refine (heq_ocomp (by simp) (by simp) rfl HEq.rfl e3).trans ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws []) (hPb a), ocomp_oid_right, hQP]
    exact (congrArg (fun g => ocomp laws g (otensor laws (Q a) (ocup laws (base c))))
        (passLetter_compressPass π Q h.bimod hQb hnat hQi a c)).trans
      ((ocomp_assoc laws _ _ _).symm.trans
      ((congrArg (ocomp laws (passLetter laws π c [a])) (eA.trans e1)).trans
      ((ocomp_assoc laws _ _ _).trans
      ((congrArg (fun g => ocomp laws g (otensor laws (Q a) (oid laws []))) (h.cup a c)).trans e2))))
  · -- the compressed product: `Q μ Q = Q (P μ P) Q`
    intro a
    have hμ : R.OBimod laws (letterMul laws (base := base) a) :=
      obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_otensor (obimod_ocap laws _) (obimod_oid laws _)))
    have hcP : R.OBimod laws (compress laws P (letterMul laws (base := base) a)) :=
      obimod_ocomp (obimod_projWord laws P hPb _) (obimod_ocomp hμ (obimod_projWord laws P hPb _))
    have hcQ : R.OBimod laws (compress laws Q (letterMul laws (base := base) a)) :=
      obimod_ocomp (obimod_projWord laws Q hQb _) (obimod_ocomp hμ (obimod_projWord laws Q hQb _))
    refine passNatural_compressPass π Q h.bimod hQb hnat hcQ (compress_projWord_right Q hQb hQi _)
      (compress_projWord_left Q hQb hQi _) ?_
    rw [compress_sub P Q hPb hQb hQP hQP' (letterMul laws a)]
    exact passNatural_ocomp laws π (obimod_projWord laws Q hQb _)
      (obimod_ocomp hcP (obimod_projWord laws Q hQb _)) (passNatural_projWord_of π Q h.bimod hQb hnat _)
      (passNatural_ocomp laws π hcP (obimod_projWord laws Q hQb _) (h.natural_mul a)
        (passNatural_projWord_of π Q h.bimod hQb hnat _))
  · -- the compressed unit
    intro a
    have hη : R.OBimod laws (letterUnit laws (base := base) a) := obimod_ocast _ _ (obimod_ocup laws _)
    have hcP : R.OBimod laws (compress laws P (U := []) (V := [a]) (letterUnit laws a)) :=
      obimod_ocomp (obimod_projWord laws P hPb _) (obimod_ocomp hη (obimod_projWord laws P hPb _))
    have hcQ : R.OBimod laws (compress laws Q (U := []) (V := [a]) (letterUnit laws a)) :=
      obimod_ocomp (obimod_projWord laws Q hQb _) (obimod_ocomp hη (obimod_projWord laws Q hQb _))
    refine passNatural_compressPass π Q h.bimod hQb hnat hcQ (compress_projWord_right Q hQb hQi _)
      (compress_projWord_left Q hQb hQi _) ?_
    rw [compress_sub P Q hPb hQb hQP hQP' (U := []) (V := [a]) (letterUnit laws a)]
    exact passNatural_ocomp laws π (obimod_projWord laws Q hQb _)
      (obimod_ocomp hcP (obimod_projWord laws Q hQb _)) (passNatural_projWord_of π Q h.bimod hQb hnat _)
      (passNatural_ocomp laws π hcP (obimod_projWord laws Q hQb _) (h.natural_unit a)
        (passNatural_projWord_of π Q h.bimod hQb hnat _))
  · -- the compressed symmetry: `Q (symm π_Q) Q = Q (symm π) Q = Q (P (symm π) P) Q`
    intro a c
    have hS : R.OBimod laws (RecordDatum.symm laws π a c) :=
      obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (h.bimod a _))
        (obimod_ocast _ _ (obimod_otensor (h.bimod a _) (obimod_oid laws _))))
    have hS' : R.OBimod laws (RecordDatum.symm laws (compressPass laws π Q) a c) :=
      obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_compressPass h.bimod hQb a _))
        (obimod_ocast _ _ (obimod_otensor (obimod_compressPass h.bimod hQb a _) (obimod_oid laws _))))
    have hcP : R.OBimod laws (compress laws P (RecordDatum.symm laws π a c)) :=
      obimod_ocomp (obimod_projWord laws P hPb _) (obimod_ocomp hS (obimod_projWord laws P hPb _))
    have hcQ : R.OBimod laws (compress laws Q (RecordDatum.symm laws (compressPass laws π Q) a c)) :=
      obimod_ocomp (obimod_projWord laws Q hQb _) (obimod_ocomp hS' (obimod_projWord laws Q hQb _))
    have eS : compress laws Q (RecordDatum.symm laws (compressPass laws π Q) a c) =
        compress laws Q (RecordDatum.symm laws π a c) :=
      calc compress laws Q (RecordDatum.symm laws (compressPass laws π Q) a c)
          = ocomp laws (projWord laws Q [c, a]) (ocomp laws (ocomp laws (RecordDatum.symm laws π a c)
              (otensor laws (Q a) (oid laws [base c, R.dual (base c)]))) (projWord laws Q [a, c])) := by
            unfold compress
            exact congrArg (fun t => ocomp laws (projWord laws Q [c, a]) (ocomp laws t (projWord laws Q [a, c])))
              (symm_compressPass π Q h.bimod hQb hnat hQi a c)
        _ = ocomp laws (projWord laws Q [c, a]) (ocomp laws (RecordDatum.symm laws π a c)
              (ocomp laws (otensor laws (Q a) (oid laws [base c, R.dual (base c)])) (projWord laws Q [a, c]))) :=
            congrArg (ocomp laws (projWord laws Q [c, a])) (ocomp_assoc laws _ _ _).symm
        _ = ocomp laws (projWord laws Q [c, a]) (ocomp laws (RecordDatum.symm laws π a c) (projWord laws Q [a, c])) :=
            congrArg (fun t => ocomp laws (projWord laws Q [c, a]) (ocomp laws (RecordDatum.symm laws π a c) t))
              (otensor_oid_projWord_absorb Q hQb hQi a c)
        _ = compress laws Q (RecordDatum.symm laws π a c) := rfl
    refine passNatural_compressPass π Q h.bimod hQb hnat hcQ (compress_projWord_right Q hQb hQi _)
      (compress_projWord_left Q hQb hQi _) ?_
    rw [eS, compress_sub P Q hPb hQb hQP hQP' (RecordDatum.symm laws π a c)]
    exact passNatural_ocomp laws π (obimod_projWord laws Q hQb _)
      (obimod_ocomp hcP (obimod_projWord laws Q hQb _)) (passNatural_projWord_of π Q h.bimod hQb hnat _)
      (passNatural_ocomp laws π hcP (obimod_projWord laws Q hQb _) (h.natural_symm a c)
        (passNatural_projWord_of π Q h.bimod hQb hnat _))

/-- **The projection rule for the projections of the pieces passes to the compressed passages** (Lemma 15.17 for
`J = Q_c` on the word `[c, c^v]`): the field `pass_projSlot`. -/
theorem PassageLaws.restrict_projSlot (h : PassageLaws laws π P) (hPb : ∀ a, R.OBimod laws (P a))
    (hQb : ∀ a, R.OBimod laws (Q a))
    (hQi : ∀ a, ocomp laws (Q a) (Q a) = Q a) (hQP : ∀ a, ocomp laws (P a) (Q a) = Q a)
    (hnat : ∀ a b, ocomp laws (π a b) (otensor laws (Q a) (oid laws [b])) =
      ocomp laws (otensor laws (oid laws [b]) (Q a)) (π a b))
    (hslot : ∀ a c, ocomp laws (passLetter laws π c [a]) (otensor laws (P a) (Q c)) =
      ocomp laws (otensor laws (Q c) (P a)) (passLetter laws π c [a])) (a c : Fin p) :
    ocomp laws (passLetter laws (compressPass laws π Q) c [a]) (otensor laws (Q a) (Q c)) =
      ocomp laws (otensor laws (Q c) (Q a)) (passLetter laws (compressPass laws π Q) c [a]) := by
  have hPLn := passLetter_projWord_natural π Q h.bimod hQb hnat a c
  have hPLc := passLetter_compressPass π Q h.bimod hQb hnat hQi a c
  have eB : ocomp laws (otensor laws (Q a) (oid laws [base c, R.dual (base c)])) (otensor laws (Q a) (Q c)) =
      otensor laws (Q a) (Q c) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (hQb a) (obimod_oid laws _), hQi, ocomp_oid_left laws _ (hQb c).1]
  have eC : otensor laws (Q a) (Q c) =
      ocomp laws (otensor laws (P a) (Q c)) (otensor laws (Q a) (oid laws [base c, R.dual (base c)])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (hQb a) (hQb c), hQP, ocomp_oid_right]
  have eD : ocomp laws (otensor laws (Q c) (P a)) (otensor laws (oid laws [base c, R.dual (base c)]) (Q a)) =
      otensor laws (Q c) (Q a) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (hPb a), ocomp_oid_right, hQP]
  have eE : ocomp laws (otensor laws (Q c) (Q a)) (otensor laws (oid laws [base c, R.dual (base c)]) (Q a)) =
      otensor laws (Q c) (Q a) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (hQb a), ocomp_oid_right, hQi]
  exact (congrArg (fun g => ocomp laws g (otensor laws (Q a) (Q c))) hPLc).trans
    ((ocomp_assoc laws _ _ _).symm.trans
    ((congrArg (ocomp laws (passLetter laws π c [a])) (eB.trans eC)).trans
    ((ocomp_assoc laws _ _ _).trans
    ((congrArg (fun g => ocomp laws g (otensor laws (Q a) (oid laws [base c, R.dual (base c)]))) (hslot a c)).trans
    ((ocomp_assoc laws _ _ _).symm.trans
    ((congrArg (ocomp laws (otensor laws (Q c) (P a))) hPLn).trans
    ((ocomp_assoc laws _ _ _).trans
    ((congrArg (fun g => ocomp laws g (passLetter laws π c [a])) (eD.trans eE.symm)).trans
    ((ocomp_assoc laws _ _ _).symm.trans
    ((congrArg (ocomp laws (otensor laws (Q c) (Q a))) hPLn.symm).trans
    (congrArg (ocomp laws (otensor laws (Q c) (Q a))) hPLc.symm)))))))))))

/-- **The passage laws of the pieces from a letter passage input** (Lemma 15.17): the compressed passages
`ρ (Q_a ⊗ 1)` satisfy the passage laws on the ranges of the projections of the pieces. -/
theorem LetterPassageInput.passageLaws (I : LetterPassageInput laws Q) (hQb : ∀ a, R.OBimod laws (Q a))
    (hQi : ∀ a, ocomp laws (Q a) (Q a) = Q a) (hQa : ∀ a, oadj laws (Q a) = Q a) :
    PassageLaws laws (compressPass laws I.ρ Q) Q :=
  I.passage.restrict I.P_bimod I.P_adj hQb hQi hQa I.le I.natural_piece

/-- **The projection rule of the pieces from a letter passage input**: the field `pass_projSlot` of the compressed
passages. -/
theorem LetterPassageInput.passProjSlot (I : LetterPassageInput laws Q) (hQb : ∀ a, R.OBimod laws (Q a))
    (hQi : ∀ a, ocomp laws (Q a) (Q a) = Q a) (a c : Fin p) :
    ocomp laws (passLetter laws (compressPass laws I.ρ Q) c [a]) (otensor laws (Q a) (Q c)) =
      ocomp laws (otensor laws (Q c) (Q a)) (passLetter laws (compressPass laws I.ρ Q) c [a]) :=
  I.passage.restrict_projSlot I.P_bimod hQb hQi I.le I.natural_piece I.projSlot a c

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
