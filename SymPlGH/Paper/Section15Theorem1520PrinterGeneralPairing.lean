module

public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralParse
public import SymPlGH.Evaluation.Odd.Record.TracePrint

/-!
# The traces of a printed tree are pairings of its physical tree

See Section 15 (Theorem 15.20, Step 7).

The physical tree of a map represented by a distributed tree with dictionary nodes is well typed, has its letters in
front and has one leaf more than the word (`xphysTreeOf_facts`). For a printed tree at its labels, with a correct
encoder of its nodes, the trace of the query state of a stored block against the cut density of its term on a word of
pieces is `conj(P) P` times the pairing program of the contour trees of its physical tree, `P` the scalar of the
tree, when the tree has a distributed tree (`xplacedTrace_printed_some`), and `0` otherwise
(`xplacedTrace_printed_none`); the same holds for the gated trace (`xgatedTrace_printed_some`,
`xgatedTrace_printed_none`) and for the trace of the cut density (`xdensTrace_printed_some`,
`xdensTrace_printed_none`). Each statement holds as well when the encoder is correct only at the nodes of the tree
(`NodesOK`, the `_of_nodesOK` forms).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open HullProduct
open SymPlGH.Evaluation.Odd.Phase (PWT ContourData pairValue)
open SymPlGH.Paper.EntryForm

namespace RecordDatum

/-- **The facts of the physical tree of a map represented with dictionary nodes**: it is well typed, its letters are
in front, and its leaves are the line of `R` and the letters of the word. -/
theorem xphysTreeOf_facts {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) (D : R.NodeDict)
    (hr : 0 < R.rdim) (C : R.XPhysCodes D) {w : List (Fin R.letters)}
    (F : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (T₀ : DTree (XNode R D))
    (ts : List (Option (Fin R.letters))) (hF : R.XTreeRep laws D F (some (T₀, ts))) :
    PWT (R.xphysAlphabetId laws D C) (R.xphysTreeOf laws D C T₀ ts) ∧
      ContourData.AllFront (R.xphysAlphabetId laws D C) (R.xphysTreeOf laws D C T₀ ts) ∧
      ContourData.leafCount (R.xphysAlphabetId laws D C) (R.xphysTreeOf laws D C T₀ ts) = w.length + 1 := by
  obtain ⟨s, hts, hT, _, _, hty, htys, _⟩ := id hF
  obtain ⟨pu, -, hword, -⟩ := R.xphysRootOf_spec laws D C L (fun _ => RingHom.id L.K) hr false T₀ ts hT hty htys
  refine ⟨pu, allFront_of (R.xfrontLetter_physAlphabet laws D C L (fun _ => RingHom.id L.K)) _, ?_⟩
  unfold ContourData.leafCount
  rw [hword, hts, R.filterMap_slotTypes]
  simp

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd} {D : R.NodeDict}
  {enc : NodeEnc R D} {N : ℕ}

/-- **The trace of the query state of a stored block against a printed tree without distributed tree vanishes**
(Section 15): rule 1 makes its term vanish. The encoder is correct at the nodes of the tree. -/
theorem xplacedTrace_printed_none_of_nodesOK (e : W.Atom) (U : List (Fin V.pieces))
    {w : List (Fin R.letters)} (hw : U.map V.base = w) (p : PrintedTree R.signature N w)
    (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr)
    (hn : NodesOK laws enc p ℓ) (hA : xtreeOf laws enc p ℓ = none)
    (Q : R.OMap [] (W.wword (U.map Ch.ty))) :
    W.placedTrace Ch e U (termOn laws U hw p.toExpr ℓ) Q = 0 := by
  obtain ⟨M, hX, hrep⟩ := xtreeOf_rep_of_nodesOK laws enc p ℓ hn
  rw [hA, xflatRep_none] at hrep
  refine placedTrace_eq_zero e U _ Q (atUnit_termOn_eq_zero U hw _ ℓ ?_)
  rw [hX, hrep, smul_zero]

/-- **The trace of the query state of a stored block against a printed tree without distributed tree vanishes**
(Section 15): rule 1 makes its term vanish. -/
theorem xplacedTrace_printed_none (henc : enc.Correct laws) (e : W.Atom) (U : List (Fin V.pieces))
    {w : List (Fin R.letters)} (hw : U.map V.base = w) (p : PrintedTree R.signature N w)
    (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr) (hA : xtreeOf laws enc p ℓ = none)
    (Q : R.OMap [] (W.wword (U.map Ch.ty))) :
    W.placedTrace Ch e U (termOn laws U hw p.toExpr ℓ) Q = 0 := by
  obtain ⟨M, hX, hrep⟩ := xtreeOf_rep laws enc henc p ℓ
  rw [hA, xflatRep_none] at hrep
  refine placedTrace_eq_zero e U _ Q (atUnit_termOn_eq_zero U hw _ ℓ ?_)
  rw [hX, hrep, smul_zero]

/-- **The trace of the cut density of a printed tree without distributed tree vanishes** (Section 15).
The encoder is correct at the nodes of the tree. -/
theorem xdensTrace_printed_none_of_nodesOK (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (e : W.Atom)
    (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (hw : U.map V.base = w) (p : PrintedTree R.signature N w)
    (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr)
    (hn : NodesOK laws enc p ℓ) (hA : xtreeOf laws enc p ℓ = none) :
    densTrace laws rd e U (termOn laws U hw p.toExpr ℓ) = 0 := by
  obtain ⟨M, hX, hrep⟩ := xtreeOf_rep_of_nodesOK laws enc p ℓ hn
  rw [hA, xflatRep_none] at hrep
  refine densTrace_eq_zero hrb hri hra e U _ (atUnit_termOn_eq_zero U hw _ ℓ ?_)
  rw [hX, hrep, smul_zero]

/-- **The trace of the cut density of a printed tree without distributed tree vanishes** (Section 15). -/
theorem xdensTrace_printed_none (henc : enc.Correct laws) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (e : W.Atom)
    (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (hw : U.map V.base = w) (p : PrintedTree R.signature N w)
    (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr) (hA : xtreeOf laws enc p ℓ = none) :
    densTrace laws rd e U (termOn laws U hw p.toExpr ℓ) = 0 := by
  obtain ⟨M, hX, hrep⟩ := xtreeOf_rep laws enc henc p ℓ
  rw [hA, xflatRep_none] at hrep
  refine densTrace_eq_zero hrb hri hra e U _ (atUnit_termOn_eq_zero U hw _ ℓ ?_)
  rw [hX, hrep, smul_zero]

/-- **The trace of the query state of a stored block against a printed tree is a printed pairing** (Section 15):
for a block fitting the pieces at increasing positions of the word, when the printed tree has the distributed tree
`A` at its labels, the trace of the query state against the cut density of its term is `conj(P) P`, `P` the scalar of
the tree, times the pairing program of the contour trees of the physical tree of `A` in preorder, at the codes of the
contour types along the word for the block at the positions. The encoder is correct at the nodes of the tree. -/
theorem xplacedTrace_printed_some_of_nodesOK (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.XPhysCodes D) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) (p : PrintedTree R.signature N w) (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr)
    (hn : NodesOK laws enc p ℓ)
    (A : DTree (XNode R D) × List (Option (Fin R.letters))) (hA : xtreeOf laws enc p ℓ = some A)
    (pos : List ℕ) (b : Fin V.blockCount) (hpos : pos.Pairwise (· < ·)) (hlt : ∀ q ∈ pos, q < U.length)
    (hfit : pos.map (fun q => U[q]?) = (V.blockSites b).map some) :
    W.placedTrace Ch e U (termOn laws U hw p.toExpr ℓ) (W.queryState proj pass Ch ρ U pos b) =
      R.conj (xscalar enc p ℓ) * xscalar enc p ℓ *
        (R.contourPairProgram (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).run
          ((R.xphysTreeOf laws D C A.1 A.2).preorder, typeCodes V (some b) pos U) := by
  obtain ⟨M, hX, hrep⟩ := xtreeOf_rep_of_nodesOK laws enc p ℓ hn
  rw [hA] at hrep
  subst hw
  obtain ⟨hpwt, haf, hlc⟩ := R.xphysTreeOf_facts laws D hr C M A.1 A.2 hrep.1
  have hts : ContourData.leafCount (R.xphysAlphabetId laws D C) (R.xphysTreeOf laws D C A.1 A.2) + 1 =
      (typeCodes V (some b) pos U).length := by
    rw [hlc, length_typeCodes, List.length_map]
  have hlen : pos.length ≤ sitesMax (qSites V) := by
    have h1 := congrArg List.length hfit
    simp only [List.length_map] at h1
    rw [h1]
    exact length_le_sitesMax (qSites V) (some b)
  rw [R.contourPairProgram_run (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
    _ hpwt haf _ hts]
  exact xplacedTrace_eq_coefficient hr hW hC hR hrb hri hra snake ρ C U pos b hpos hlt hfit
    (fun q => (typeCodes V (some b) pos U).getD q (Fintype.equivFin _ none)) rfl
    (chainTypes_typeCodes (some b) pos U (hpos.imp Nat.ne_of_lt) hlen) _ M (xscalar enc p ℓ) hX A.1 A.2 hrep.1

/-- **The trace of the query state of a stored block against a printed tree is a printed pairing** (Section 15):
for a block fitting the pieces at increasing positions of the word, when the printed tree has the distributed tree
`A` at its labels, the trace of the query state against the cut density of its term is `conj(P) P`, `P` the scalar of
the tree, times the pairing program of the contour trees of the physical tree of `A` in preorder, at the codes of the
contour types along the word for the block at the positions. -/
theorem xplacedTrace_printed_some (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (henc : enc.Correct laws)
    {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.XPhysCodes D) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) (p : PrintedTree R.signature N w) (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr)
    (A : DTree (XNode R D) × List (Option (Fin R.letters))) (hA : xtreeOf laws enc p ℓ = some A)
    (pos : List ℕ) (b : Fin V.blockCount) (hpos : pos.Pairwise (· < ·)) (hlt : ∀ q ∈ pos, q < U.length)
    (hfit : pos.map (fun q => U[q]?) = (V.blockSites b).map some) :
    W.placedTrace Ch e U (termOn laws U hw p.toExpr ℓ) (W.queryState proj pass Ch ρ U pos b) =
      R.conj (xscalar enc p ℓ) * xscalar enc p ℓ *
        (R.contourPairProgram (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).run
          ((R.xphysTreeOf laws D C A.1 A.2).preorder, typeCodes V (some b) pos U) := by
  obtain ⟨M, hX, hrep⟩ := xtreeOf_rep laws enc henc p ℓ
  rw [hA] at hrep
  subst hw
  obtain ⟨hpwt, haf, hlc⟩ := R.xphysTreeOf_facts laws D hr C M A.1 A.2 hrep.1
  have hts : ContourData.leafCount (R.xphysAlphabetId laws D C) (R.xphysTreeOf laws D C A.1 A.2) + 1 =
      (typeCodes V (some b) pos U).length := by
    rw [hlc, length_typeCodes, List.length_map]
  have hlen : pos.length ≤ sitesMax (qSites V) := by
    have h1 := congrArg List.length hfit
    simp only [List.length_map] at h1
    rw [h1]
    exact length_le_sitesMax (qSites V) (some b)
  rw [R.contourPairProgram_run (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
    _ hpwt haf _ hts]
  exact xplacedTrace_eq_coefficient hr hW hC hR hrb hri hra snake ρ C U pos b hpos hlt hfit
    (fun q => (typeCodes V (some b) pos U).getD q (Fintype.equivFin _ none)) rfl
    (chainTypes_typeCodes (some b) pos U (hpos.imp Nat.ne_of_lt) hlen) _ M (xscalar enc p ℓ) hX A.1 A.2 hrep.1

/-- **The trace of the cut density of a printed tree is a printed pairing** (Section 15): when the printed tree has
the distributed tree `A` at its labels, the trace of the cut density of its term is `conj(P) P`, `P` the scalar of the
tree, times the pairing program of the contour trees of the physical tree of `A` in preorder, at the codes of the
contour types along the word for the density. The encoder is correct at the nodes of the tree. -/
theorem xdensTrace_printed_some_of_nodesOK (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.XPhysCodes D) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) (p : PrintedTree R.signature N w) (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr)
    (hn : NodesOK laws enc p ℓ)
    (A : DTree (XNode R D) × List (Option (Fin R.letters))) (hA : xtreeOf laws enc p ℓ = some A) :
    densTrace laws rd e U (termOn laws U hw p.toExpr ℓ) =
      R.conj (xscalar enc p ℓ) * xscalar enc p ℓ *
        (R.contourPairProgram (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).run
          ((R.xphysTreeOf laws D C A.1 A.2).preorder, typeCodes V none [] U) := by
  obtain ⟨M, hX, hrep⟩ := xtreeOf_rep_of_nodesOK laws enc p ℓ hn
  rw [hA] at hrep
  subst hw
  obtain ⟨hpwt, haf, hlc⟩ := R.xphysTreeOf_facts laws D hr C M A.1 A.2 hrep.1
  have hts : ContourData.leafCount (R.xphysAlphabetId laws D C) (R.xphysTreeOf laws D C A.1 A.2) + 1 =
      (typeCodes V none [] U).length := by
    rw [hlc, length_typeCodes, List.length_map]
  rw [R.contourPairProgram_run (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
    _ hpwt haf _ hts]
  exact xdensTrace_eq_coefficient hr hW hC hR hrb hri hra snake ρ C U
    (fun q => (typeCodes V none [] U).getD q (Fintype.equivFin _ none)) rfl
    (chainTypes_typeCodes none [] U List.nodup_nil (Nat.zero_le _)) _ M (xscalar enc p ℓ) hX A.1 A.2 hrep.1

/-- **The trace of the cut density of a printed tree is a printed pairing** (Section 15): when the printed tree has
the distributed tree `A` at its labels, the trace of the cut density of its term is `conj(P) P`, `P` the scalar of the
tree, times the pairing program of the contour trees of the physical tree of `A` in preorder, at the codes of the
contour types along the word for the density. -/
theorem xdensTrace_printed_some (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (henc : enc.Correct laws)
    {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.XPhysCodes D) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) (p : PrintedTree R.signature N w) (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr)
    (A : DTree (XNode R D) × List (Option (Fin R.letters))) (hA : xtreeOf laws enc p ℓ = some A) :
    densTrace laws rd e U (termOn laws U hw p.toExpr ℓ) =
      R.conj (xscalar enc p ℓ) * xscalar enc p ℓ *
        (R.contourPairProgram (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).run
          ((R.xphysTreeOf laws D C A.1 A.2).preorder, typeCodes V none [] U) := by
  obtain ⟨M, hX, hrep⟩ := xtreeOf_rep laws enc henc p ℓ
  rw [hA] at hrep
  subst hw
  obtain ⟨hpwt, haf, hlc⟩ := R.xphysTreeOf_facts laws D hr C M A.1 A.2 hrep.1
  have hts : ContourData.leafCount (R.xphysAlphabetId laws D C) (R.xphysTreeOf laws D C A.1 A.2) + 1 =
      (typeCodes V none [] U).length := by
    rw [hlc, length_typeCodes, List.length_map]
  rw [R.contourPairProgram_run (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
    _ hpwt haf _ hts]
  exact xdensTrace_eq_coefficient hr hW hC hR hrb hri hra snake ρ C U
    (fun q => (typeCodes V none [] U).getD q (Fintype.equivFin _ none)) rfl
    (chainTypes_typeCodes none [] U List.nodup_nil (Nat.zero_le _)) _ M (xscalar enc p ℓ) hX A.1 A.2 hrep.1

open Classical in
/-- **The gated trace of a printed tree** (Section 15): at increasing positions inside the word, the gated trace of
the query state of a stored block against the term of a printed tree with the distributed tree `A` at its labels is
`conj(P) P`, `P` the scalar of the tree, times the pairing program of the contour trees of the physical tree of `A`
when the block fits the pieces at the positions and is a unit vector, and `0` otherwise.
The encoder is correct at the nodes of the tree. -/
theorem xgatedTrace_printed_some_of_nodesOK (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.XPhysCodes D) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) (p : PrintedTree R.signature N w) (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr)
    (hn : NodesOK laws enc p ℓ)
    (A : DTree (XNode R D) × List (Option (Fin R.letters))) (hA : xtreeOf laws enc p ℓ = some A)
    (pos : List ℕ) (hpos : pos.Pairwise (· < ·)) (hlt : ∀ q ∈ pos, q < U.length) (b : Fin V.blockCount) :
    W.gatedTrace proj pass Ch ρ U (termOn laws U hw p.toExpr ℓ) pos b =
      if pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1
      then R.conj (xscalar enc p ℓ) * xscalar enc p ℓ *
        (R.contourPairProgram (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).run
          ((R.xphysTreeOf laws D C A.1 A.2).preorder, typeCodes V (some b) pos U)
      else 0 := by
  unfold gatedTrace
  split_ifs with hg
  · exact xplacedTrace_printed_some_of_nodesOK hr hW hC hR hrb hri hra snake ρ C U hw p ℓ hn A hA pos b hpos hlt hg.1
  · rfl

open Classical in
/-- **The gated trace of a printed tree** (Section 15): at increasing positions inside the word, the gated trace of
the query state of a stored block against the term of a printed tree with the distributed tree `A` at its labels is
`conj(P) P`, `P` the scalar of the tree, times the pairing program of the contour trees of the physical tree of `A`
when the block fits the pieces at the positions and is a unit vector, and `0` otherwise. -/
theorem xgatedTrace_printed_some (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (henc : enc.Correct laws)
    {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.XPhysCodes D) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) (p : PrintedTree R.signature N w) (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr)
    (A : DTree (XNode R D) × List (Option (Fin R.letters))) (hA : xtreeOf laws enc p ℓ = some A)
    (pos : List ℕ) (hpos : pos.Pairwise (· < ·)) (hlt : ∀ q ∈ pos, q < U.length) (b : Fin V.blockCount) :
    W.gatedTrace proj pass Ch ρ U (termOn laws U hw p.toExpr ℓ) pos b =
      if pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1
      then R.conj (xscalar enc p ℓ) * xscalar enc p ℓ *
        (R.contourPairProgram (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).run
          ((R.xphysTreeOf laws D C A.1 A.2).preorder, typeCodes V (some b) pos U)
      else 0 := by
  unfold gatedTrace
  split_ifs with hg
  · exact xplacedTrace_printed_some hr hW hC hR hrb hri hra snake henc ρ C U hw p ℓ A hA pos b hpos hlt hg.1
  · rfl

open Classical in
/-- **The gated trace of a printed tree without distributed tree vanishes** (Section 15).
The encoder is correct at the nodes of the tree. -/
theorem xgatedTrace_printed_none_of_nodesOK {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) (p : PrintedTree R.signature N w) (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr)
    (hn : NodesOK laws enc p ℓ)
    (hA : xtreeOf laws enc p ℓ = none) (pos : List ℕ) (b : Fin V.blockCount) :
    W.gatedTrace proj pass Ch ρ U (termOn laws U hw p.toExpr ℓ) pos b = 0 := by
  unfold gatedTrace
  rw [xplacedTrace_printed_none_of_nodesOK e U hw p ℓ hn hA, ite_self]

open Classical in
/-- **The gated trace of a printed tree without distributed tree vanishes** (Section 15). -/
theorem xgatedTrace_printed_none (henc : enc.Correct laws) {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) (p : PrintedTree R.signature N w) (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr)
    (hA : xtreeOf laws enc p ℓ = none) (pos : List ℕ) (b : Fin V.blockCount) :
    W.gatedTrace proj pass Ch ρ U (termOn laws U hw p.toExpr ℓ) pos b = 0 := by
  unfold gatedTrace
  rw [xplacedTrace_printed_none henc e U hw p ℓ hA, ite_self]

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
