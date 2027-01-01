module

public import SymPlGH.Evaluation.Odd.Record.ReaderGramTraces
public import SymPlGH.Evaluation.Odd.Record.MateGrams
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMatePieces
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent Grams of the slot pieces and the genuine dual pieces from the dimension counts of the readers

Lemma 15.17 and Section 15; notes:
the reader Grams `N_Y d = b p d`, `N_Yᵗ d = b q d`, interchanged for the genuine mate.

* The right Gram of a self-adjoint idempotent bimodule map `Θ` on a letter is `β Q` for a central `Q` as soon as the
  right cuts satisfy `tr (Θ z) = β tr (L_Q L_z)` for every central `z` (`gramValue_oadj_pieceCap_eq_of_rtraces`): the
  trace of a right cut is the trace of the passed partial trace against `L_z`, the left multiplication by the right
  Gram.
* With the snake identities, standard and pivotal bends and readers on every letter: if every reader of a slot has
  left and right cut traces `β tr (L_P L_z)` and `β tr (L_Q L_z)` with central idempotents `P`, `Q`, then every slot
  piece and every genuine dual piece has bent Grams `β P'` and `β Q'` with central idempotents
  (`smReaderGrams_of_counts`): the genuine dual piece of a slot has the Grams of the slot interchanged
  (`gramValue_oadj_pieceCap_eq_mate`). The right cut traces of a reader are the left cut traces of its mate
  (`trace_rcut_eq_trace_ocut_mate`), so either may be counted.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The right Gram of a reader from the traces of its right cuts** (Section 15). -/
theorem gramValue_oadj_pieceCap_eq_of_rtraces (hs : R.Snake) (hb : R.StandardBends) {b : Fin R.letters}
    {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) (hΘΘ : ocomp laws Θ Θ = Θ) (hΘs : oadj laws Θ = Θ)
    {Q : R.Reg → L.K} (hQ : R.IsCentral Q) (β : L.K)
    (htr : ∀ z, R.IsCentral z →
      Matrix.trace (atUnit (R.regAlgebra laws) (rcut laws z Θ)) = β * Matrix.trace (R.leftMul Q * R.leftMul z)) :
    R.gramValue (atUnit (R.regAlgebra laws)
      (oadj laws (ocomp laws (ocap laws b) (otensor laws (oid laws [R.dual b]) Θ)))) = β • Q := by
  have hκ : R.OBimod laws (oadj laws (ocomp laws (ocap laws b) (otensor laws (oid laws [R.dual b]) Θ))) :=
    obimod_oadj laws (obimod_ocomp (obimod_ocap laws b) (obimod_otensor (obimod_oid laws _) hΘ))
  obtain ⟨hGc, -⟩ := oadj_ocomp_eq_ocut_gramValue hκ
  refine eq_of_trace_leftMul_central laws hGc (R.isCentral_smul β hQ) fun z hz => ?_
  have h1 : Matrix.trace (atUnit (R.regAlgebra laws) (rcut laws z Θ)) =
      Matrix.trace (R.passedTrace laws Θ * R.leftMul z) := by
    rw [← wordTrace_ocut_oid_nil laws z, ← trace_atUnit_otensor laws]
    rfl
  rw [← passedTrace_eq_leftMul_gram laws hs hb hΘ hΘΘ hΘs, ← h1, htr z hz, R.leftMul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

/-- The bend of a map on a letter, transported along an equality of letters. -/
theorem heq_letterBend {b b' : Fin R.letters} (h : b = b') {Θ : R.OMap [b] [b]} {Θ' : R.OMap [b'] [b']}
    (hΘ : HEq Θ Θ') : HEq (letterBend laws b Θ) (letterBend laws b' Θ') := by
  subst h
  cases eq_of_heq hΘ
  rfl

/-- The adjoint of the left bend of a map on a letter, transported along an equality of letters. -/
theorem heq_oadj_capBend {b b' : Fin R.letters} (h : b = b') {Θ : R.OMap [b] [b]} {Θ' : R.OMap [b'] [b']}
    (hΘ : HEq Θ Θ') :
    HEq (oadj laws (ocomp laws (ocap laws b) (otensor laws (oid laws [R.dual b]) Θ)))
      (oadj laws (ocomp laws (ocap laws b') (otensor laws (oid laws [R.dual b']) Θ'))) := by
  subst h
  cases eq_of_heq hΘ
  rfl

/-- **The bent Grams of the slot pieces and the genuine dual pieces from the counts of the readers of the slots**
(Section 15): with the snake identities, standard and pivotal bends and readers on
every letter, if the reader of every slot has left cut traces `β tr (L_P L_z)` and right cut traces
`β tr (L_Q L_z)` for central idempotents `P`, `Q` and every central `z`, then every piece has bent Grams `β P'`,
`β Q'` for central idempotents `P'`, `Q'`; those of a genuine dual piece are the Grams of its slot interchanged. -/
theorem smReaderGrams_of_counts (hs : R.Snake) (hsb : R.StandardBends) (hp : R.PivotalBends')
    (hpos : ∀ a, 0 < R.readerCount a) (β : L.K)
    (hL : ∀ (a : Fin R.letters) (i : Fin (R.readerCount a)), ∃ P : R.Reg → L.K, R.IsCentralIdem P ∧
      ∀ z, R.IsCentral z → Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (oreader laws a i))) =
        β * Matrix.trace (R.leftMul P * R.leftMul z))
    (hR : ∀ (a : Fin R.letters) (i : Fin (R.readerCount a)), ∃ Q : R.Reg → L.K, R.IsCentralIdem Q ∧
      ∀ z, R.IsCentral z → Matrix.trace (atUnit (R.regAlgebra laws) (rcut laws z (oreader laws a i))) =
        β * Matrix.trace (R.leftMul Q * R.leftMul z))
    (p : Fin R.slotMatePieces) :
    ∃ P Q : R.Reg → L.K, R.IsCentralIdem P ∧ R.IsCentralIdem Q ∧
      R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws (R.smReader laws) p)) = β • P ∧
      R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws (R.smReader laws) p))) = β • Q := by
  have hΘ : ∀ a i, R.OBimod laws (oreader laws a i) := fun a i => obimod_oreader laws a i
  have hΘi : ∀ a (i : Fin (R.readerCount a)), ocomp laws (oreader laws a i) (oreader laws a i) = oreader laws a i :=
    fun a i => by rw [oreader_mul laws, ite_eq_left rfl]
  have hΘs : ∀ a (i : Fin (R.readerCount a)), oadj laws (oreader laws a i) = oreader laws a i :=
    fun a i => oadj_oreader laws a i
  have hGL : ∀ a i, ∃ P : R.Reg → L.K, R.IsCentralIdem P ∧
      R.gramValue (atUnit (R.regAlgebra laws) (letterBend laws a (oreader laws a i))) = β • P := fun a i => by
    obtain ⟨P, hP, htr⟩ := hL a i
    exact ⟨P, hP, gramValue_letterBend_eq_of_traces laws hs hsb (hΘ a i) (hΘi a i) (hΘs a i) hP.1 β htr⟩
  have hGR : ∀ a i, ∃ Q : R.Reg → L.K, R.IsCentralIdem Q ∧
      R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (ocomp laws (ocap laws a)
        (otensor laws (oid laws [R.dual a]) (oreader laws a i))))) = β • Q := fun a i => by
    obtain ⟨Q, hQ, htr⟩ := hR a i
    exact ⟨Q, hQ, gramValue_oadj_pieceCap_eq_of_rtraces laws hs hsb (hΘ a i) (hΘi a i) (hΘs a i) hQ.1 β htr⟩
  rcases R.smPiece_cover p (hpos _) with ⟨i, hi⟩ | ⟨a, j, hj⟩
  · -- a slot piece
    have key : ∀ q, R.smPieceAt (R.smBase p) (some i) = q →
        HEq (R.smReader laws q) (oreader laws (R.smBase p) i) := by
      intro q hq
      subst hq
      rw [R.smReader_pieceAt laws]
      exact heq_ocast _ _ _
    have hr := eq_of_heq (key p hi)
    obtain ⟨P, hP, hGp⟩ := hGL (R.smBase p) i
    obtain ⟨Q, hQ, hGq⟩ := hGR (R.smBase p) i
    refine ⟨P, Q, hP, hQ, ?_, ?_⟩
    · show R.gramValue (atUnit (R.regAlgebra laws) (letterBend laws (R.smBase p) (R.smReader laws p))) = _
      rw [hr, hGp]
    · show R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (ocomp laws (ocap laws (R.smBase p))
        (otensor laws (oid laws [R.dual (R.smBase p)]) (R.smReader laws p))))) = _
      rw [hr, hGq]
  · -- a genuine dual piece: the Grams of its slot interchanged
    have hb : R.smBase p = R.dual a := hj ▸ R.smBase_mateAt a j
    have key : ∀ q, R.smMateAt a j = q → HEq (R.smReader laws q) (mateLetter laws a (oreader laws a j)) := by
      intro q hq
      subst hq
      rw [R.smReader_mateAt laws]
      exact heq_ocast _ _ _
    have hr := key p hj
    obtain ⟨P, hP, hGp⟩ := hGL a j
    obtain ⟨Q, hQ, hGq⟩ := hGR a j
    have hM := obimod_mateLetter (laws := laws) (hΘ a j)
    have hMs : oadj laws (mateLetter laws a (oreader laws a j)) = mateLetter laws a (oreader laws a j) :=
      oadj_mateLetter_self laws hs hsb (hΘ a j) (hΘs a j)
    refine ⟨Q, P, hQ, hP, ?_, ?_⟩
    · calc R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws (R.smReader laws) p))
          = R.gramValue (atUnit (R.regAlgebra laws)
              (letterBend laws (R.dual a) (mateLetter laws a (oreader laws a j)))) :=
            gramValue_heq laws (by rw [hb]) (heq_letterBend laws hb hr)
        _ = β • Q := by rw [← gramValue_oadj_pieceCap_eq_mate laws hs hsb hp (hΘ a j) (hΘs a j), hGq]
    · calc R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws (R.smReader laws) p)))
          = R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (ocomp laws (ocap laws (R.dual a))
              (otensor laws (oid laws [R.dual (R.dual a)]) (mateLetter laws a (oreader laws a j)))))) :=
            gramValue_heq laws (by rw [hb]; rfl) (heq_oadj_capBend laws hb hr)
        _ = R.gramValue (atUnit (R.regAlgebra laws)
              (letterBend laws (R.dual (R.dual a))
                (mateLetter laws (R.dual a) (mateLetter laws a (oreader laws a j))))) :=
            gramValue_oadj_pieceCap_eq_mate laws hs hsb hp hM hMs
        _ = R.gramValue (atUnit (R.regAlgebra laws) (letterBend laws a (oreader laws a j))) :=
            gramValue_heq laws (by rw [hp.1 a])
              (heq_letterBend laws (hp.1 a) (heq_mateLetter_mateLetter_of_adj laws hs hsb hp (hΘ a j) (hΘs a j)))
        _ = β • P := hGp

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
