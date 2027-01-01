module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportInverse
public import SymPlGH.Evaluation.Odd.Record.PhaseActionAtoms
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Encoding.FinListUniformSize

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readers of a word are live at an atom from which the word succeeds

Lemma 15.17 (the members reached along a word: `e Y_U = Y_U k`; a word fails at the first dead
reader).

At an atom `e` from which every reader of a word of pieces reaches an atom (`W.trm rd e U = some k`), the readers of the
word cut by `e` are nonzero (`WholeLifts.ocut_readerWord_ne_zero_of_trm`): the readers are read one by one, each passes
the atom to the reached one (`e Θ_a = Θ_a k₀`), and closing the first reader on the left by its partial trace
multiplies the rest, cut by the reached atom, by the block dimension `b_a`, which is nonzero. With the readers of a
word that fails cut to zero (`WholeLifts.ocut_readerWord_of_trm_none`), the readers of a word are live at an atom
exactly when the word succeeds from it (`WholeLifts.ocut_readerWord_eq_zero_iff`).

So the readers are tested by a finite automaton on the word of pieces: its state is the atom reached so far or the
failure (`WholeLifts.trmCode`), one step reads one piece (`WholeLifts.trmStep`), and the fold over the word is a
program (`WholeLifts.exists_trmProgram`) that is `false` exactly when the readers of the word are cut to zero
(`WholeLifts.exists_readerProgram`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- The left partial trace over a reader of the zero map is zero. -/
theorem pieceTrL_zero (a : Fin p) {X X' : List (Fin R.letters)} :
    pieceTrL laws rd a (0 : R.OMap ([base a] ++ X) ([base a] ++ X')) = 0 := by
  unfold pieceTrL
  rw [otensor_zero_right, ocomp_zero_left, ocast_zero, ocomp_zero_right, ocast_zero]

/-- **The readers of a word are live at an atom from which the word succeeds** (Lemma 15.17: on success the dimensions
multiply): after the first reader passes the atom `e` to the reached atom `k₀`, closing that reader on the left gives
`b_a` times the readers of the rest cut by `k₀`, nonzero by induction. -/
theorem ocut_readerWord_ne_zero_of_trm {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake)
    (hR : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) :
    ∀ (e : W.Atom) (U : List (Fin p)) (k : W.Atom), W.trm rd e U = some k →
      ocut R e.1 (readerWord laws rd U) ≠ 0
  | e, [], _, _ => by
    show ocut R e.1 (oid laws []) ≠ 0
    intro h
    apply e.2.2.2.2.1
    have h0 : ocut R (0 : R.Reg → L.K) (oid laws []) = 0 := by
      simpa using ocut_smul_left (0 : L.K) e.1 (oid laws [])
    exact ocut_oid_nil_injective (h.trans h0.symm)
  | e, a :: U, k, he => by
    rw [trm_cons, Option.bind_eq_some_iff] at he
    obtain ⟨k₀, hr, hk⟩ := he
    have ih := ocut_readerWord_ne_zero_of_trm hCh hW snake hR hrb hri hra k₀ U k hk
    show ocut R e.1 (otensor laws (rd a) (readerWord laws rd U)) ≠ 0
    rw [← otensor_ocut_left laws e.2.1.1, (W.reach_some hr).2,
      otensor_rcut_left laws k₀.2.1.1 _ _ (obimod_readerWord_of laws hrb U).1]
    intro h0
    apply ih
    have hf : R.OBimod laws (ocut R k₀.1 (readerWord laws rd U)) :=
      obimod_ocut k₀.2.1.1 (obimod_readerWord_of laws hrb U)
    have hfk : ocut R k₀.1 (ocut R k₀.1 (readerWord laws rd U)) = ocut R k₀.1 (readerWord laws rd U) := by
      rw [ocut_ocut laws, k₀.2.2.2.1]
    have htr := LocalCharts.pieceTrL_otensor_reader_atom hCh hW snake hR hrb hri hra hr hf hfk
    rw [h0, pieceTrL_zero] at htr
    exact (smul_eq_zero.1 htr.symm).resolve_left (LocalCharts.dim_ne_zero hW (Ch.ty a))

/-- **The readers of a word are live at an atom exactly when the word succeeds from it** (Lemma 15.17): a failed word
has its readers cut to zero, and a successful one nonzero. -/
theorem ocut_readerWord_eq_zero_iff {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake)
    (hR : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a)
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    (e : W.Atom) (U : List (Fin p)) :
    ocut R e.1 (readerWord laws rd U) = 0 ↔ W.trm rd e U = none := by
  constructor
  · intro h0
    cases ht : W.trm rd e U with
    | none => rfl
    | some k => exact absurd h0 (ocut_readerWord_ne_zero_of_trm hCh hW snake hR hrb hri hra e U k ht)
  · exact ocut_readerWord_of_trm_none hrb hreach e U

/-! ## The reader automaton -/

section Automaton

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

variable (W) in
/-- **The states of the reader automaton**: the atom reached so far, or the failure, numbered. -/
noncomputable def trmCode [Fintype W.Atom] : Option W.Atom ≃ Fin (Fintype.card W.Atom + 1) :=
  (Equiv.optionCongr (Fintype.equivFin W.Atom)).trans (finSuccEquiv _).symm

variable (rd) in
/-- **One step of the reader automaton**: the atom reached through the next piece, or the failure. -/
noncomputable def trmStep [Fintype W.Atom] (s : Fin (Fintype.card W.Atom + 1) × Fin p) :
    Fin (Fintype.card W.Atom + 1) :=
  trmCode W (((trmCode W).symm s.1).bind (W.reach rd s.2))

/-- The automaton run on a word from a state is the word read from that state. -/
theorem trmCode_foldl [Fintype W.Atom] : ∀ (U : List (Fin p)) (o : Option W.Atom),
    (trmCode W).symm (U.foldl (fun s a => trmStep rd (s, a)) (trmCode W o)) = o.bind fun e => W.trm rd e U
  | [], o => by
    rw [List.foldl_nil, Equiv.symm_apply_apply]
    cases o <;> rfl
  | a :: U, o => by
    rw [List.foldl_cons]
    have hs : trmStep rd (trmCode W o, a) = trmCode W (o.bind (W.reach rd a)) := by
      unfold trmStep
      rw [Equiv.symm_apply_apply]
    rw [hs, trmCode_foldl U]
    cases o with
    | none => rfl
    | some e => exact (W.trm_cons rd e a U).symm

/-- **The reader test as a program** (Lemma 15.17): a finite automaton reading the word of pieces from the atom `e`, its
state the atom reached so far or the failure, answers whether the word succeeds from `e`. -/
theorem exists_trmProgram [Fintype W.Atom] (e : W.Atom) :
    ∃ prog : Program (List (Fin p)) Bool (listBitEncoding (finBitEncoding p)) boolBitEncoding,
      ∀ U, prog.run U = (W.trm rd e U).isSome := by
  let n := Fintype.card W.Atom
  let client : Program (Fin (n + 1) × Fin p) (Fin (n + 1))
      (stepInputEncoding (finBitEncoding (n + 1)) (finBitEncoding p)) (finBitEncoding (n + 1)) :=
    ofFiniteDomain _ _ (trmStep rd)
  have hstate : IntermediateStateSizeBound (finBitEncoding (n + 1)) (finBitEncoding p) client.run
      (monomialMajorant (finBitEncodingUniformBound (n + 1)) 0) := by
    intro _ _ _ _ _
    rw [monomialMajorant_eval, pow_zero, mul_one]
    exact finBitEncoding_size_le_uniformBound _ _
  let fold := threadedListFold (finBitEncoding (n + 1)) (finBitEncoding p) client
    (finBitEncodingUniformBound (n + 1)) 0 hstate
  let start := (constant (listBitEncoding (finBitEncoding p)) (finBitEncoding (n + 1)) (trmCode W (some e))).fanout
    (Program.identity (listBitEncoding (finBitEncoding p)))
  let final : Program (Fin (n + 1)) Bool (finBitEncoding (n + 1)) boolBitEncoding :=
    ofFiniteDomain _ _ fun s => ((trmCode W).symm s).isSome
  refine ⟨final.comp (fold.comp start), fun U => ?_⟩
  change ((trmCode W).symm (U.foldl (fun s a => trmStep rd (s, a)) (trmCode W (some e)))).isSome = _
  rw [trmCode_foldl U (some e)]
  rfl

/-- **The reader test of a word at an atom as a program** (Lemma 15.17): the program is `false` exactly when the
readers of the word are cut to zero by the atom. -/
theorem exists_readerProgram [Fintype W.Atom] {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws)
    (snake : R.Snake) (hR : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a)
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none) (e : W.Atom) :
    ∃ prog : Program (List (Fin p)) Bool (listBitEncoding (finBitEncoding p)) boolBitEncoding,
      ∀ U, prog.run U = false ↔ ocut R e.1 (readerWord laws rd U) = 0 := by
  obtain ⟨prog, hprog⟩ := exists_trmProgram (rd := rd) e
  refine ⟨prog, fun U => ?_⟩
  rw [hprog, ocut_readerWord_eq_zero_iff hCh hW snake hR hrb hri hra hreach, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none]

end Automaton

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
