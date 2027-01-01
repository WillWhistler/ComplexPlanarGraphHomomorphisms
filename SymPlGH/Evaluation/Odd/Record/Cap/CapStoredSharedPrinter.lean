module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapStoredShared
public import SymPlGH.Evaluation.Odd.Record.MarginalRows
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Encoding.FinListUniformSize

/-!
# The blocks of the caps at an atom as a program on the shared data

Theorem 15.20 (its coordinates are computed in polynomial time), Lemma 15.23, Lemma 15.17 (the atoms reached along
a word), Lemma 15.24 (the transport lookups; the block indices are printed).

The block of a cap at an atom `e` with two positions (`StoredTable.capBlockOf`) is computed by a finite automaton
reading the word of pieces before the cap: its state is the atom reached so far, or the failure, with the composite of
the lookups so far (`StoredTable.capBlockStep`, `StoredTable.foldl_capBlockStep`), and a finite table on the final
state and the two pieces of the cap gives the block (`StoredTable.capBlockOut`,
`StoredTable.capBlockOf_eq_capBlockOut`). A second automaton reads the pieces at the positions of the cap: their number
up to three and their word while it is within the bound (`StoredTable.capWordStep`, `StoredTable.foldl_capWordStep`),
for the fitted block of a cap with another number of positions. So the block of a cap at its positions in a word is a
program (`StoredTable.exists_capBlockProgram`). The word of pieces and the positions of the caps of a shaped input are
printed with constant blocks, so the block indices of its caps at `e` are printed on every domain
(`StoredTable.capIdxPrintedOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerShared R laws)
  (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces)

/-- **The block indices of the caps are printed on a domain** (Lemma 15.24): for every coding of the labels,
one program reads, from the token word and the codes of the labels of every shaped input of `D`, the block indices of
its caps, read on the word of pieces of the table, in their order. -/
def CapIdxPrintedOn (D : ShapedInput R → Prop) (Jc : S.CapIndexFn) : Prop :=
  ∀ {d : ℕ} (code : R.Perms ↪ Fin d),
    ∃ program : Program (List ExprToken × List (Fin d)) (List ℕ)
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (listBitEncoding natBitEncoding),
      (∀ a, R.readerCount a ≤ d) → ∀ (x : ShapedInput R) (z : Fin (Expr.arity x.expr) → Fin d), D x →
        Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
          program.run (x.expr.tokens, List.ofFn z) =
            (List.range (capVerticesTw x.caps x.capLabels (List.range x.word.length)
              (List.replicate x.word.length 1)).length).map fun k => (Jc (S.pieceWordAt pa x) x.caps x.capLabels k).val

end VerShared

/-- The positions of the caps with constant blocks are the positions of the caps. -/
theorem capBlockListTw_const_positions {L : ExactFieldPresentation} {R : RecordDatum L} {m : ℕ} (b₀ : Fin m)
    {w : List (Fin R.letters)} (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount c) :
    (capBlockListTw (fun _ => b₀) c ℓ).map Prod.snd =
      (List.range (capVerticesTw c ℓ (List.range w.length) (List.replicate w.length 1)).length).map
        (VerificationData.capPositions c ℓ) := by
  refine List.ext_getElem (by simp [capBlockListTw]) fun n h1 h2 => ?_
  have hn : n < (capVerticesTw c ℓ (List.range w.length) (List.replicate w.length 1)).length := by simpa using h2
  simp [capBlockListTw, VerificationData.capPositions, List.getElem?_eq_getElem hn]

/-- **A finite automaton over a printed list, as a program**: its states numbered, the fold of the step from the
initial state over the printed list. -/
theorem exists_foldProgram {In σ E : Type} [Fintype σ] [Fintype E] {inBits : BitEncoding In} (EB : BitEncoding E)
    (step : σ → E → σ) (s₀ : σ) (entries : Program In (List E) inBits (listBitEncoding EB)) :
    ∃ (n : ℕ) (code : σ ≃ Fin n) (prog : Program In (Fin n) inBits (finBitEncoding n)),
      ∀ x, prog.run x = code ((entries.run x).foldl step s₀) := by
  classical
  let n := Fintype.card σ
  let code : σ ≃ Fin n := Fintype.equivFin σ
  let client : Program (Fin n × E) (Fin n) (stepInputEncoding (finBitEncoding n) EB) (finBitEncoding n) :=
    ofFiniteDomain _ _ fun s => code (step (code.symm s.1) s.2)
  have hstate : IntermediateStateSizeBound (finBitEncoding n) EB client.run
      (monomialMajorant (finBitEncodingUniformBound n) 0) := by
    intro _ _ _ _ _
    rw [monomialMajorant_eval, pow_zero, mul_one]
    exact finBitEncoding_size_le_uniformBound _ _
  let fold := threadedListFold (finBitEncoding n) EB client (finBitEncodingUniformBound n) 0 hstate
  refine ⟨n, code, fold.comp ((constant inBits (finBitEncoding n) (code s₀)).fanout entries), fun x => ?_⟩
  have hfold : ∀ (U : List E) (s : σ),
      U.foldl (fun c u => client.run (c, u)) (code s) = code (U.foldl step s) := by
    intro U
    induction U with
    | nil => intro s; rfl
    | cons u U ih =>
      intro s
      have hc : client.run (code s, u) = code (step s u) := by
        show code (step (code.symm (code s)) u) = _
        rw [code.symm_apply_apply]
      rw [List.foldl_cons, List.foldl_cons, hc, ih]
  exact hfold (entries.run x) s₀

/-- **One step of the automaton of the number of positions of a cap**, counted up to three. -/
def capCountStep {p : ℕ} (c : Fin 4) (_ : Option (Fin p)) : Fin 4 := ⟨min (c.val + 1) 3, by omega⟩

/-- The cap count fold computes the number of caps, capped at `3`. -/
theorem foldl_capCountStep {p : ℕ} : ∀ (l : List (Option (Fin p))) (c : Fin 4),
    (l.foldl capCountStep c).val = min (c.val + l.length) 3
  | [], c => by have := c.isLt; simp; omega
  | _ :: l, c => by
    rw [List.foldl_cons, foldl_capCountStep l]
    simp only [capCountStep, List.length_cons]
    omega

/-- **One step of the automaton of the word of the pieces at the positions of a cap**: the word of the pieces read so
far while it is within the bound; a missing piece is skipped. -/
def capWordStep {p : ℕ} (bound : ℕ) :
    Option {M : List (Fin p) // M.length ≤ bound} → Option (Fin p) → Option {M : List (Fin p) // M.length ≤ bound}
  | some M, some u => if h : M.1.length + 1 ≤ bound then some ⟨M.1 ++ [u], by simpa using h⟩ else none
  | some M, none => some M
  | none, _ => none

/-- The cap word fold started at `none` stays `none`. -/
theorem foldl_capWordStep_none {p : ℕ} (bound : ℕ) :
    ∀ l : List (Option (Fin p)), l.foldl (capWordStep bound) none = none
  | [] => rfl
  | _ :: l => foldl_capWordStep_none bound l

/-- **The automaton of the words reads the word of the pieces while it is within the bound.** -/
theorem foldl_capWordStep {p : ℕ} (bound : ℕ) : ∀ (l : List (Option (Fin p)))
    (M : {M : List (Fin p) // M.length ≤ bound}),
    l.foldl (capWordStep bound) (some M) =
      if h : (M.1 ++ l.filterMap id).length ≤ bound then some ⟨M.1 ++ l.filterMap id, h⟩ else none
  | [], M => by simp [M.2]
  | none :: l, M => by
    rw [List.foldl_cons, show capWordStep bound (some M) none = some M from rfl, foldl_capWordStep bound l M]
    simp
  | some u :: l, M => by
    rw [List.foldl_cons]
    by_cases h : M.1.length + 1 ≤ bound
    · rw [show capWordStep bound (some M) (some u) = some ⟨M.1 ++ [u], by simpa using h⟩ by
        simp [capWordStep, h], foldl_capWordStep bound l]
      simp
    · rw [show capWordStep bound (some M) (some u) = none by simp [capWordStep, h], foldl_capWordStep_none]
      rw [dite_eq_right]
      simp only [List.filterMap_cons, id, List.length_append, List.length_cons] at h ⊢
      omega

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {S : VerShared R laws} {rd : R.PieceReaders S.base} {Ch : W.LocalCharts rd}
variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {par : W.Atom → Fin S.pieces → ℕ → ZMod 2}
  {ρT : ∀ e : W.Atom, W.AtomReading Ch.ty S.spin (par e) e} {bound : ℕ} {F : W.Atom → Prop}

namespace StoredTable

variable (T : W.StoredTable CL X Ch S.spin par ρT bound F)

/-! ### The automaton of the cap blocks -/

/-- **One step of the automaton of the cap blocks** (Section 15): from the atom reached so far and the
composite of the lookups so far, through the next piece, the atom it reaches and the composite with its lookup; the
failure stays. -/
def capBlockStep : Option W.Atom × (Fin T.count → Fin T.count) → Fin S.pieces →
    Option W.Atom × (Fin T.count → Fin T.count)
  | (some e, F), u =>
    match W.reach rd u e with
    | some e' => (some e', F ∘ T.lookup u e)
    | none => (none, F)
  | (none, F), _ => (none, F)

/-- The failure of the automaton stays. -/
theorem foldl_capBlockStep_none (F : Fin T.count → Fin T.count) :
    ∀ U : List (Fin S.pieces), U.foldl T.capBlockStep (none, F) = (none, F)
  | [] => rfl
  | _ :: U => foldl_capBlockStep_none F U

/-- **The automaton reads the atom reached along the word and the lookups back along it.** -/
theorem foldl_capBlockStep : ∀ (U : List (Fin S.pieces)) (e : W.Atom) (F : Fin T.count → Fin T.count),
    U.foldl T.capBlockStep (some e, F) = (W.trm rd e U, F ∘ T.backLookup e U)
  | [], _, _ => rfl
  | u :: U, e, F => by
    cases hr : W.reach rd u e with
    | none =>
      have h1 : (u :: U).foldl T.capBlockStep (some e, F) = (none, F) := by
        rw [List.foldl_cons, show T.capBlockStep (some e, F) u = (none, F) by simp only [capBlockStep, hr]]
        exact T.foldl_capBlockStep_none F U
      have h2 : W.trm rd e (u :: U) = none := by
        rw [trm_cons, hr]
        rfl
      have h3 : T.backLookup e (u :: U) = id := by simp only [backLookup, hr]
      rw [h1, h2, h3, Function.comp_id]
    | some e' =>
      have h1 : (u :: U).foldl T.capBlockStep (some e, F) = U.foldl T.capBlockStep (some e', F ∘ T.lookup u e) := by
        rw [List.foldl_cons,
          show T.capBlockStep (some e, F) u = (some e', F ∘ T.lookup u e) by simp only [capBlockStep, hr]]
      have h2 : W.trm rd e (u :: U) = W.trm rd e' U := by
        rw [trm_cons, hr]
        rfl
      have h3 : T.backLookup e (u :: U) = T.lookup u e ∘ T.backLookup e' U := by simp only [backLookup, hr]
      rw [h1, foldl_capBlockStep U e' (F ∘ T.lookup u e), h2, h3, Function.comp_assoc]

open Classical in
/-- **The output of the automaton of the cap blocks** (Section 15): at the atom `k` reached with the composite `F`
of the lookups, and the two pieces of the cap, the image under `F` of the stored block at `k` of the normalized density
of the cap, through `ι`; the fitted block on the two pieces otherwise; `b₀` when a piece is missing. -/
def capBlockOut (ι : Fin T.fitCount ≃ Fin S.blockCount) (b₀ : Fin S.blockCount) :
    Option W.Atom × (Fin T.count → Fin T.count) → Option (Fin S.pieces) → Option (Fin S.pieces) → Fin S.blockCount
  | (some k, F), some b, some a =>
    if h : ∃ b', T.CapTableAt k b a b' then ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) (F h.choose))
    else T.fitBlockOn ι b₀ b a
  | (none, _), some b, some a => T.fitBlockOn ι b₀ b a
  | _, _, _ => b₀

/-- **The block of a cap is the output of the automaton** run from `e` on the word before the cap. -/
theorem capBlockOf_eq_capBlockOut (ι : Fin T.fitCount ≃ Fin S.blockCount) (b₀ : Fin S.blockCount) (e : W.Atom)
    (pre : List (Fin S.pieces)) (ob oa : Option (Fin S.pieces)) :
    T.capBlockOf ι b₀ e pre ob oa = T.capBlockOut ι b₀ (pre.foldl T.capBlockStep (some e, id)) ob oa := by
  rw [T.foldl_capBlockStep pre e id]
  unfold capBlockOf
  cases W.trm rd e pre <;> cases ob <;> cases oa <;> rfl

/-! ### The programs -/

/-- **The block of a cap at its positions, as a program** (Lemma 15.17 and Theorem 15.20): from the
positions of a cap and
a word of pieces, the block of the cap at the atom `e`: the automaton of the cap blocks on the word before the first
position, its states numbered, the automata of the number of positions and of the word of the pieces there, then a
finite table on their final states and the pieces at the first two positions. -/
theorem exists_capBlockProgram (ι : Fin T.fitCount ≃ Fin S.blockCount) (b₀ : Fin S.blockCount) (e : W.Atom) :
    ∃ prog : Program (List ℕ × List (Fin S.pieces)) (Fin S.blockCount)
        (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding (finBitEncoding S.pieces)))
        (finBitEncoding S.blockCount),
      ∀ (P : List ℕ) (U₀ : List (Fin S.pieces)), prog.run (P, U₀) = T.capBlockAt ι b₀ e U₀ P := by
  classical
  have : Finite W.Atom := W.finite_atom
  have : Fintype W.Atom := Fintype.ofFinite W.Atom
  have : Finite {M : List (Fin S.pieces) // M.length ≤ bound} :=
    (List.finite_length_le (Fin S.pieces) bound).to_subtype
  have : Fintype {M : List (Fin S.pieces) // M.length ≤ bound} := Fintype.ofFinite _
  let FP := finBitEncoding S.pieces
  let LP := listBitEncoding FP
  let NL := listBitEncoding natBitEncoding
  let OP := optionBitEncoding FP
  let I2 := prodBitEncoding NL LP
  let i0 : Program (List ℕ × List (Fin S.pieces)) ℕ I2 natBitEncoding :=
    (selectFramedListGetD natBitEncoding 0).comp ((constant I2 natBitEncoding 0).fanout (projectFirst NL LP))
  let i1 : Program (List ℕ × List (Fin S.pieces)) ℕ I2 natBitEncoding :=
    (selectFramedListGetD natBitEncoding 0).comp ((constant I2 natBitEncoding 1).fanout (projectFirst NL LP))
  let preProgram := (takeFramedList FP).comp (i0.fanout (projectSecond NL LP))
  let entProgram : Program (List ℕ × List (Fin S.pieces)) (List (Option (Fin S.pieces))) I2 (listBitEncoding OP) :=
    (mapFramedList (selectOptionalFramedList FP)).comp (attachRetainedToFramedList natBitEncoding LP)
  obtain ⟨n, code, stP, hstP⟩ := exists_foldProgram FP T.capBlockStep (some e, id) preProgram
  obtain ⟨n₂, code₂, cntProgram, hcntP⟩ := exists_foldProgram OP (capCountStep (p := S.pieces)) 0 entProgram
  obtain ⟨n₃, code₃, wrdP, hwrdP⟩ := exists_foldProgram OP (capWordStep (p := S.pieces) bound)
    (some ⟨[], Nat.zero_le _⟩) entProgram
  let obP := (selectOptionalFramedList FP).comp (i0.fanout (projectSecond NL LP))
  let oaP := (selectOptionalFramedList FP).comp (i1.fanout (projectSecond NL LP))
  let outP := ofFiniteDomain (prodBitEncoding (prodBitEncoding (finBitEncoding n) (prodBitEncoding OP OP))
      (prodBitEncoding (finBitEncoding n₂) (finBitEncoding n₃))) (finBitEncoding S.blockCount)
    fun z : (Fin n × (Option (Fin S.pieces) × Option (Fin S.pieces))) × (Fin n₂ × Fin n₃) =>
      if (code₂.symm z.2.1).val = 2 then T.capBlockOut ι b₀ (code.symm z.1.1) z.1.2.1 z.1.2.2
      else match code₃.symm z.2.2 with
        | some M => T.fitBlockOnWord ι b₀ M.1
        | none => b₀
  refine ⟨outP.comp ((stP.fanout (obP.fanout oaP)).fanout (cntProgram.fanout wrdP)), fun P U₀ => ?_⟩
  have hent : entProgram.run (P, U₀) = P.map fun q => U₀[q]? := by
    simp only [entProgram, Program.comp_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
    rfl
  have hcnt : (code₂.symm (cntProgram.run (P, U₀))).val = min P.length 3 := by
    rw [hcntP, hent, Equiv.symm_apply_apply, foldl_capCountStep]
    simp
  have hwrd : code₃.symm (wrdP.run (P, U₀)) =
      if h : (P.filterMap fun q => U₀[q]?).length ≤ bound then some ⟨P.filterMap fun q => U₀[q]?, h⟩ else none := by
    rw [hwrdP, hent, Equiv.symm_apply_apply, foldl_capWordStep, List.filterMap_map]
    simp
  change (if (code₂.symm (cntProgram.run (P, U₀))).val = 2 then
      T.capBlockOut ι b₀ (code.symm (stP.run (P, U₀))) (obP.run (P, U₀)) (oaP.run (P, U₀))
    else match code₃.symm (wrdP.run (P, U₀)) with
      | some M => T.fitBlockOnWord ι b₀ M.1
      | none => b₀) = _
  rw [hcnt, hwrd, hstP, Equiv.symm_apply_apply]
  unfold capBlockAt
  by_cases h2 : P.length = 2
  · rw [ite_eq_left (by omega), ite_eq_left h2, T.capBlockOf_eq_capBlockOut]
    rfl
  · rw [ite_eq_right (by omega), ite_eq_right h2]
    split_ifs with hb
    · rfl
    · unfold fitBlockOnWord
      rw [dite_eq_right hb]

/-- **The block indices of the caps at an atom are printed on every domain** (Theorem 15.20 and Lemmas 15.23 and 15.24):
the word of pieces read by the table and the positions of the caps are printed with constant blocks
(`VerShared.exists_pairProgramConstAt`), and the program of the block of a cap runs at each. -/
theorem capIdxPrintedOn (ι : Fin T.fitCount ≃ Fin S.blockCount) (b₀ : Fin S.blockCount) (e : W.Atom)
    (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces) (D : ShapedInput R → Prop) :
    S.CapIdxPrintedOn pa D (T.capStoredIdx ι b₀ e) := by
  intro d code
  obtain ⟨cp, hcp⟩ := T.exists_capBlockProgram ι b₀ e
  obtain ⟨pp, hpp⟩ := S.exists_pairProgramConstAt pa code b₀
  let NL := listBitEncoding natBitEncoding
  let LP := listBitEncoding (finBitEncoding S.pieces)
  let valP : Program (Fin S.blockCount) ℕ (finBitEncoding S.blockCount) natBitEncoding :=
    ofFiniteDomain (finBitEncoding S.blockCount) natBitEncoding Fin.val
  refine ⟨(mapFramedList (valP.comp cp)).comp ((attachRetainedToFramedList NL LP).comp
    ((S.pairCapPosProgram pp).fanout (S.pairWordProgram pp))), fun hr x z _ hdec => ?_⟩
  rw [Program.comp_run, Program.comp_run, Program.fanout_run, S.pairCapPosProgram_run, S.pairWordProgram_run,
    hpp hr x z hdec]
  dsimp only
  rw [capBlockListTw_const_positions, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, Program.comp_run, hcp]
  rfl

end StoredTable

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
