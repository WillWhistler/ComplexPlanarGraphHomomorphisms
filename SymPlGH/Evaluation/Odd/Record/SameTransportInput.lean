module

public import SymPlGH.Evaluation.Odd.Record.SameTransportPiece
public import SymPlGH.Evaluation.Odd.Record.PassNaturalProj
public import SymPlGH.Evaluation.Odd.Record.RecordFamily
public import SymPlGH.Evaluation.Odd.Record.FibreWval

@[expose] public section

attribute [local simp] Function.swap

/-!
# The same relations transported through a piece at the verification input

Lemma 15.17 (the projection rule: every actual projection `J` on a physical word passes the
passages, `r_T (1 ⊗ J) = (J ⊗ 1) r_T`; the passages are unitary on the neutral ranges), Lemma 15.17 (transport through
a piece, `h Y = Y k`; the dual gives the inverse), Lemma 15.24, Lemma 15.16.

At the verification input the hypotheses of `otensor_phys_carry` reduce to the transport law `e r_q = r_q e'` of the
piece (Lemma 15.17), the projection rule of Lemma 15.17 for its reader on each supplied passage, and the states
passing the physical letters:

* the cabled passage of a word is a coisometry onto the neutral range, `pass_U pass_U^* (1_b ⊗ ⊗Q_U) = 1_b ⊗ ⊗Q_U`
  (`RecordDatum.passWord_coisom_of`), by induction on the word from the unitarity of the passages of the letters;
* the reader `r` of a piece over `c` passes the cabled passages, `(r ⊗ 1) pass_V = pass_V (1 ⊗ r)`
  (`RecordDatum.passWord_phys`), from the projection rule `pass (Q ⊗ r) = (r ⊗ Q) pass` of each letter algebra with
  `pass = pass (Q ⊗ 1)` and `(1 ⊗ Q) pass = pass` (`RecordDatum.pass_phys_one`), the cabling step keeping it
  (`RecordDatum.passStep_phys`);
* the readers are bimodule maps (`VerificationInput.obimod_reader`);
* the uncut diagrams pass the physical letters when the states do (`VerificationInput.phys_passNatural`).

So `r_q ⊗ d(e') = pass_V (d(e) ⊗ r_q) pass_U^*` for every diagram at supports `e`, `e'` with `e r_q = r_q e'`
(`VerificationInput.otensor_phys_transport`), and the relations at `e'` are those at `e` when a piece `q'` carries
`e'` back to `e` and tensoring with the two readers on the left is faithful on the actual maps (Lemma 15.16)
(`VerificationInput.sameRelations_transport`). The fibre values of the generators enter only the relations, so the
transport holds for the generators with any fibre values (`VGens.withWval`): the physical readings and their spans do
not see the fibre values (`genSpan_withWval`), nor do the laws of the generators (`VGens.Laws.withWval`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The cabling step passes a map of the passed letter**: if `(r ⊗ 1_H) p = p (1_H ⊗ r)` and
`(r ⊗ 1_J) q = q (1_J ⊗ r)`, the cabling `(p ⊗ 1_J)(1_H ⊗ q)` satisfies the same with `H J`. -/
theorem passStep_phys {H J : List (Fin R.letters)} {b : Fin R.letters} (p : R.OMap (H ++ [b]) ([b] ++ H))
    (q : R.OMap (J ++ [b]) ([b] ++ J)) (r : R.OMap [b] [b]) (hp : R.OBimod laws p) (hq : R.OBimod laws q)
    (hr : R.OBimod laws r)
    (hpr : ocomp laws (otensor laws r (oid laws H)) p = ocomp laws p (otensor laws (oid laws H) r))
    (hqr : ocomp laws (otensor laws r (oid laws J)) q = ocomp laws q (otensor laws (oid laws J) r)) :
    ocomp laws (otensor laws (otensor laws r (oid laws H)) (oid laws J)) (passStep laws p q) =
      ocomp laws (passStep laws p q) (otensor laws (oid laws H) (otensor laws (oid laws J) r)) := by
  have h1r : R.OBimod laws (otensor laws (oid laws H) r) := obimod_otensor (obimod_oid laws H) hr
  have eA : ocomp laws (otensor laws (otensor laws r (oid laws H)) (oid laws J)) (otensor laws p (oid laws J)) =
      ocomp laws (otensor laws p (oid laws J)) (otensor laws (otensor laws (oid laws H) r) (oid laws J)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hp (obimod_oid laws J), hpr,
      otensor_ocomp_obimod laws _ _ _ _ h1r (obimod_oid laws J)]
  have eX : ocomp laws (otensor laws (otensor laws (oid laws H) r) (oid laws J))
      (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q)) =
      ocomp laws (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q))
        (otensor laws (oid laws H) (otensor laws (oid laws J) r)) := by
    rw [otensor_assoc, ← ocast_ocomp laws rfl _ _,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws H) (obimod_otensor hr (obimod_oid laws J)), hqr,
      ← otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws H) hq, ocast_ocomp laws rfl rfl _, ocast_rfl]
  unfold passStep
  rw [ocomp_assoc, eA, ← ocomp_assoc, eX, ocomp_assoc]

/-- **A map of a physical letter passing the passages of the letter algebras passes the passages of the words**
(Lemma 15.17, the projection rule cabled along the word). -/
theorem passWord_phys (pass : R.Passages base) (hp : ∀ a b, R.OBimod laws (pass a b)) {c : Fin R.letters}
    (r : R.OMap [c] [c]) (hr : R.OBimod laws r)
    (h1 : ∀ a, ocomp laws (otensor laws r (oid laws [base a, R.dual (base a)])) (pass a c) =
      ocomp laws (pass a c) (otensor laws (oid laws [base a, R.dual (base a)]) r)) :
    ∀ V : List (Fin p), ocomp laws (otensor laws r (oid laws (R.jflat base V))) (passWord laws pass c V) =
      ocomp laws (passWord laws pass c V) (otensor laws (oid laws (R.jflat base V)) r)
  | [] => by
    have e1 : otensor laws r (oid laws []) = r := (otensor_oid_nil laws r hr.1).trans rfl
    have e2 : otensor laws (oid laws []) r = r := oid_nil_otensor laws r hr.1
    exact ((ocomp_oid_right laws (otensor laws r (oid laws []))).trans e1).trans
      ((ocomp_oid_left laws r hr.1).symm.trans (congrArg (ocomp laws (oid laws [c])) e2.symm))
  | a :: U => by
    have key := passStep_phys (pass a c) (passWord laws pass c U) r (hp a c) (obimod_passWord laws pass hp c U) hr
      (h1 a) (passWord_phys pass hp r hr h1 U)
    have hS : HEq (passWord laws pass c (a :: U)) (passStep laws (pass a c) (passWord laws pass c U)) :=
      heq_passWord_cons pass c a U
    have hL : HEq (otensor laws r (oid laws (R.jflat base (a :: U))))
        (otensor laws (otensor laws r (oid laws [base a, R.dual (base a)])) (oid laws (R.jflat base U))) := by
      rw [otensor_assoc, otensor_oid_oid]
      exact (heq_otensor rfl rfl (jflat_cons base a U) (jflat_cons base a U) HEq.rfl
        (heq_oid (jflat_cons base a U))).trans (heq_ocast _ _ _).symm
    have hR : HEq (otensor laws (oid laws (R.jflat base (a :: U))) r)
        (otensor laws (oid laws [base a, R.dual (base a)]) (otensor laws (oid laws (R.jflat base U)) r)) := by
      have e := otensor_assoc laws (oid laws [base a, R.dual (base a)]) (oid laws (R.jflat base U)) r
      rw [otensor_oid_oid] at e
      exact (heq_otensor (jflat_cons base a U) (jflat_cons base a U) rfl rfl (heq_oid (jflat_cons base a U))
        HEq.rfl).trans ((heq_of_eq e).trans (heq_ocast _ _ _))
    apply eq_of_heq
    exact (heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons]) hL hS).trans
      ((heq_of_eq key).trans
        (heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons]) hS hR).symm)

end RecordDatum

section Wval

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {G : VGens R}
  {w : ∀ k, SiteMatrix ℂ (pieceSites G.spin G.parity) (G.src k) (G.tgt k)}

/-- **The laws of the generators do not see the fibre values.** -/
theorem VGens.Laws.withWval (hG : G.Laws laws) : (G.withWval w).Laws laws :=
  ⟨hG.proj_bimod, hG.proj_idem, hG.proj_adj, hG.proj_mul, hG.proj_copair, hG.pass_bimod, hG.val_bimod,
    hG.val_compressed, hG.scale_ne, hG.scale_conj⟩

end Wval

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

/-- **The reader of a piece is a bimodule map** (Lemma 15.17): the reader of its letter at its slot, or the identity
of a letter without readers. -/
theorem obimod_reader (q : Fin I.pieces) : R.OBimod laws (I.reader q) := by
  by_cases hpos : 0 < R.readerCount (I.base q)
  · obtain ⟨i, hi⟩ := (I.pieceAt_bijective (I.base q) hpos).2 ⟨q, rfl⟩
    have key : ∀ (a : Fin R.letters) (q' : Fin I.pieces) (j : Fin (R.readerCount a)),
        I.pieceAt a (some j) = q' → R.OBimod laws (I.reader q') := by
      intro a q' j h
      subst h
      rw [I.reader_pieceAt a j]
      exact obimod_ocast _ _ (obimod_oreader laws a j)
    exact key (I.base q) q i (congrArg Subtype.val hi)
  · have := isEmpty_of_readerCount laws (I.base q) (Nat.eq_zero_of_not_pos hpos)
    have e : I.reader q = oid laws [I.base q] := by
      ext x
      exact (IsEmpty.false ((x.1, (x.2.1, ())) : R.Reg × WordIdx R.letterDim [I.base q])).elim
    rw [e]
    exact obimod_oid laws _

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
