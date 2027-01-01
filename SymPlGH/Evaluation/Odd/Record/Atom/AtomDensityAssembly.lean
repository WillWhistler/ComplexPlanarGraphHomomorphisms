module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomCapDensities
public import SymPlGH.Evaluation.Odd.Record.BlockIndexPrintedOn
public import SymPlGH.Evaluation.Odd.Record.TracePrint
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStoredSharedPrinter
public import SymPlGH.Evaluation.Odd.Record.CarriesActualCut

/-!
# The block densities at the member of an atom, assembled

Lemma 15.23 (the block densities of the tree states and of the cap systems at the member, with
coordinates computed in polynomial time), Lemma 15.24 (the site factorization and the spanning vectors: the
block indices are printed).

The rows of the test codes of the vertices printed on the inputs whose word of pieces lies over their word give, with
the indices of the caps printed there, the block indices printed on such a domain
(`VerShared.idxPrintedOn_of_treeRows`, the caps by `VerShared.CapIdxPrintedOn`). The marginal indices of the vertices
fit the pieces when every group lies within the bound of a fitted table (`StoredTable.treeBlocksFit_marginalIdx`).
With the block densities of the tree states at the member of an atom (`densityAtBlocksAt_tree`), the physical traces
of the tree states being printed (`tracesPrinted_of`) and so the rows (`treeRowsPrinted_of_traces`), these give the
block densities at the member on a domain (`StoredTable.atomDensityDataOf`), the caps by
`densityAtBlocksCapAt_of_stored` from cap indices printed on the domain that are blocks stored at the atom reading the
marginals of the cap systems (for the stored cap indices, `StoredTable.capStoredIdx_isMarginal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum Bend HullProduct

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerShared R laws)
  (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces)

variable {S} {proj : R.LetterProjections S.base} {pass : R.Passages S.base}

/-- **The block indices are printed on a domain from the rows of the vertices** (Lemmas 15.23 and 15.24): on a
domain of inputs whose word of pieces lies over their word, the rows of the test codes of the vertices and the indices
of the caps being printed, the marginal indices of the vertices and then the indices of the caps are printed: the index
is read from each row. -/
theorem idxPrintedOn_of_treeRows (b₀ : Fin S.blockCount) (Fsp : S.TreeSpinorFn)
    (ht : S.TreeRowsPrintedAt proj pass pa Fsp) {D : ShapedInput R → Prop}
    (hD : ∀ x, D x → (S.pieceWordAt pa x).map S.base = x.word) {Jc : S.CapIndexFn} (hc : S.CapIdxPrintedOn pa D Jc) :
    S.IdxPrintedOn D (S.inputIdxAt pa (S.marginalIdx proj pass b₀ Fsp)) (S.inputCapIdxAt pa Jc) := by
  intro d code
  obtain ⟨tp, htp⟩ := ht code
  obtain ⟨cp, hcp⟩ := hc code
  refine ⟨(appendFramedList natBitEncoding).comp (((mapFramedList (rowIdxProgram b₀.val)).comp tp).fanout cp),
    fun hr x z hDx hdec => ?_⟩
  rw [Program.comp_run, Program.fanout_run, Program.comp_run, htp hr x z (hD x hDx) hdec, hcp hr x z hDx hdec,
    appendFramedList_run, mapFramedList_run]
  unfold VerShared.treeRows VerShared.idxNat
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun n _ => ?_
  exact rowIdxProgram_finRange b₀ _

end VerShared

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {S : VerShared R laws}

/-- **The marginal indices of the vertices fit the pieces** (Section 15): through a fitted table whose words
are those of the blocks, when every group of a flat tree state lies within the bound, the block of every vertex of
every shaped input at the marginal index fits the pieces at its positions. -/
theorem StoredTable.treeBlocksFit_marginalIdx {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
    {rd : R.PieceReaders S.base} {Ch : W.LocalCharts rd} {sp : Fin S.pieces → ℕ}
    {par : W.Atom → Fin S.pieces → ℕ → ZMod 2} {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty sp (par e) e} {bound : ℕ}
    {F : W.Atom → Prop} (T : W.StoredTable CL X Ch sp par ρ bound F)
    (ι : Fin T.fitCount ≃ Fin S.blockCount) (hsites : ∀ b, S.blockSites (ι b) = T.fitSites b)
    (hgrp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w), IsFlatTreeState t →
      ∀ ℓ : Expr.Labels R.Perms R.readerCount t, ∀ v ∈ treeVertices R.slotAct t ℓ, v.positions.length ≤ bound)
    (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces) (proj : R.LetterProjections S.base)
    (pass : R.Passages S.base) (b₀ : Fin S.blockCount) (Fsp : S.TreeSpinorFn) (x : ShapedInput R) :
    ∀ kp ∈ treeBlockListP R.slotAct (fun n _ => S.inputIdxAt pa (S.marginalIdx proj pass b₀ Fsp) x n) x.tree
        x.treeLabels, kp.2.map (fun q => (S.pieceWordAt pa x)[q]?) = (S.blockSites kp.1).map some := by
  intro kp hkp
  obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.mp hkp
  have hvp : VerificationData.vertexPositions x.tree x.treeLabels n =
      ((treeVertices R.slotAct x.tree x.treeLabels)[n]).positions := by
    simp [VerificationData.vertexPositions, List.getElem?_eq_getElem hn]
  have hmem := List.getElem_mem hn
  have hlt : ∀ q ∈ ((treeVertices R.slotAct x.tree x.treeLabels)[n]).positions, q < (S.pieceWordAt pa x).length :=
    fun q hq => by
      rw [S.pieceWordAt_length pa x]
      exact positions_lt x.isTree x.treeLabels _ hmem q hq
  have h := S.marginalIdx_fit (proj := proj) (pass := pass) b₀ Fsp (S.pieceWordAt pa x) x.tree x.treeLabels n (by
    obtain ⟨b, hbs⟩ := T.fitSites_of_le
      (((treeVertices R.slotAct x.tree x.treeLabels)[n]).positions.filterMap fun q => (S.pieceWordAt pa x)[q]?)
      ((List.length_filterMap_le _ _).trans (hgrp x.tree x.isTree x.treeLabels _ hmem))
    exact ⟨ι b, by rw [hvp, hsites, hbs]; exact map_getElem?_eq_filterMap _ _ hlt⟩)
  rw [hvp] at h
  exact h

section Assembly

variable {c₀ : R.Reg → L.K} {Ch : W.LocalCharts (cutReaders R c₀ S.reader)} {q : ℕ} {CL : RecordCodeLegs R laws q}
  {X : LegGens R q} {ρ : ∀ k : W.Atom, W.AtomReading Ch.ty S.spin S.parity k} {bound : ℕ} {Fa : W.Atom → Prop}

/-- **The block densities at the member of an atom on a domain** (Lemmas 15.23 and 15.24): at
the charts and readers cut by a central self-adjoint idempotent scalar `c₀` passing the readers from actual ones
(`carriesActual_of_cutPass`, the middle cut fixing the lawful cut charts by `middleCut_chart_of_reader`), a table of
pieces with its slot law whose words lie over the words of the domain, with indices of the caps fitting their pieces,
printed on the domain and with their block densities, and the marginal indices of the unit spinors at `e` for the
vertices: the indices of the vertices fit (`StoredTable.treeBlocksFit_marginalIdx`), the pair at the indices is printed
on the domain (`exists_pairProgramIdxAtOn`, the rows being printed from the printed physical traces), and the block
densities of the tree states are those of `densityAtBlocksAt_tree`, their blocks of nonzero density being stored at
`e`. -/
def StoredTable.atomDensityDataOfPass (proj : R.LetterProjections S.base) (pass : R.Passages S.base)
    (T : W.StoredTable CL X Ch S.spin (fun _ => S.parity) ρ bound Fa) (ι : Fin T.fitCount ≃ Fin S.blockCount)
    (hsites : ∀ b, S.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, S.blockCoeff (ι b) = T.fitCoeff b)
    (hr : 0 < R.rdim) {ChU : W.LocalCharts S.reader} (hA : W.Actual CL X ChU) (hcut : Ch = ChU.cutBy c₀)
    (hc₀ : R.IsCentral c₀)
    (hcR : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a))
    (hcS : W.Scalar c₀) (hch : ∀ a, R.OBimod laws (ChU.chart a)) (hW : W.Laws) (hC : Ch.Laws)
    (hRd : W.ReaderLaws (cutReaders R c₀ S.reader)) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin S.pieces) (e : W.Atom), W.reach (cutReaders R c₀ S.reader) a e ≠ none →
      R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin S.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin S.pieces)) {e k : W.Atom}, W.trm (cutReaders R c₀ S.reader) e L' = some k →
      ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord (cutReaders R c₀ S.reader) L' U')
              (otensor laws (W.transportPath Ch L' f) (readerWord laws (cutReaders R c₀ S.reader) L')) =
            ocomp laws (otensor laws (readerWord laws (cutReaders R c₀ S.reader) L') f)
              (W.rpassWord (cutReaders R c₀ S.reader) L' U))
    (hTS : W.TransportStateLaws Ch) (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin S.pieces)) {k k' : W.Atom}, Fa k → W.trm (cutReaders R c₀ S.reader) k L' = some k' →
      Fa k')
    (hneu : ∀ (M : List (Fin S.pieces)) (t' : Expr R.signature [] (M.map S.base)), IsFlatTreeState t' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (cutReaders R c₀ S.reader a) ≠ 0 →
      W.reach (cutReaders R c₀ S.reader) a e ≠ none)
    (hgrp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w), IsFlatTreeState t →
      ∀ ℓ : Expr.Labels R.Perms R.readerCount t, ∀ v ∈ treeVertices R.slotAct t ℓ, v.positions.length ≤ bound)
    (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1) (hFe : Fa e) (b₀ : Fin S.blockCount)
    (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces)
    (pa_slot : ∀ a ∈ Set.range S.base, ∀ i, (S.slotOf (pa a (some i)) : ℕ) = i.val) {dom : ShapedInput R → Prop}
    (hbase : ∀ x, dom x → (S.pieceWordAt pa x).map S.base = x.word) (Jc : S.CapIndexFn)
    (hcfit : ∀ x, ∀ kp ∈ capBlockListTwP (fun n _ => Jc (S.pieceWordAt pa x) x.caps x.capLabels n) x.caps
      x.capLabels, kp.2.map (fun q => (S.pieceWordAt pa x)[q]?) = (S.blockSites kp.1).map some)
    (hcp : S.CapIdxPrintedOn pa dom Jc)
    (hneuCap : ∀ (M : List (Fin S.pieces)) (cs' : Expr R.signature (M.map S.base) []), IsCapSystem cs' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentCap Ch M cs' ℓ'))
    (hJc : ∀ x (hd : dom x), x.gate → x.IsRead → densTrace laws (cutReaders R c₀ S.reader) e (S.pieceWordAt pa x)
        (cupOn laws (S.pieceWordAt pa x) (hbase x hd) x.caps x.capLabels) ≠ 0 →
      ∀ n (_ : n < (capVerticesTw x.caps x.capLabels (List.range x.word.length)
          (List.replicate x.word.length 1)).length),
        ∃ b₁ : Fin T.count, Jc (S.pieceWordAt pa x) x.caps x.capLabels n =
            ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) b₁) ∧ T.member b₁ = e ∧
          S.IsMarginalBlock proj pass (S.pieceWordAt pa x) (VerificationData.capPositions x.caps x.capLabels n)
            (W.capSpinorAt Ch (ρ e) (S.pieceWordAt pa x) x.caps x.capLabels)
            (Jc (S.pieceWordAt pa x) x.caps x.capLabels n)) :
    AtomDensityData S Ch c₀ hW hsplit e he (ρ e) (hρ e hFe) (T.genDataAt e) dom (T.AtBlock e) :=
  have hpass := hcR
  have hrb := obimod_cutReaders hc₀ S.obimod_reader
  have hri := cutReaders_idem hc₀ hc₀i S.obimod_reader S.reader_idem
  have hM : ∀ a, ocomp laws (middleCut laws (S.base a) c₀) (ocut R c₀ (ChU.chart a)) = ocut R c₀ (ChU.chart a) :=
    fun a => by
      subst hcut
      exact middleCut_chart_of_reader hc₀ hcR hc₀i S.obimod_reader a (reader_chart hC hrb snake hri a)
  have hA := carriesActual_of_cutPass (hc := hc₀) (hcR := hcR) (hcc := hc₀i) (hcs := hc₀s) (hrdb := S.obimod_reader)
    (hrdadj := S.oadj_reader) hcS hA hch hM hcut
  have hra := cutReaders_adj hc₀ S.obimod_reader hc₀s S.oadj_reader
  have hrows : S.TreeRowsPrintedAt proj pass pa (W.treeSpinorAt Ch (ρ e)) :=
    treeRowsPrinted_of_traces hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hTS ρ hρ hFa hneu hreach hFe rfl
      (tracesPrinted_of hr hW hC hRd hrb hri hra snake (ρ e))
  have hip : S.IdxPrintedOn _ _ _ := VerShared.idxPrintedOn_of_treeRows pa b₀ _ hrows hbase hcp
  { pa := pa
    pa_slot := pa_slot
    Jx := S.inputIdxAt pa (S.marginalIdx proj pass b₀ (W.treeSpinorAt Ch (ρ e)))
    Jcx := S.inputCapIdxAt pa Jc
    hfit := fun x => ⟨T.treeBlocksFit_marginalIdx ι hsites hgrp pa proj pass b₀ _ x, hcfit x⟩
    hbase := hbase
    ov := fun code => (S.exists_pairProgramIdxAtOn pa hip code).choose
    hov := fun code hrc x hd _ z hdec => (S.exists_pairProgramIdxAtOn pa hip code).choose_spec hrc x z hd hdec
    Jt := S.marginalIdx proj pass b₀ (W.treeSpinorAt Ch (ρ e))
    Jc := Jc
    hJx := fun _ _ _ _ => rfl
    hJcx := fun _ _ _ _ => rfl
    hT := fun x hd _ _ => (densityAtBlocksAt_tree proj pass T ι hsites hcoeff hA hW hC hRd hc₀ hc₀i hc₀s hpass
      snake hb hlsupp hmul htrp hTS hρ hFa hneu hreach hgrp hsplit e he hFe b₀ (S.pieceWordAt pa x) (hbase x hd)
      x.tree x.isTree x.treeLabels).1
    hC := fun x hd hg hrd => (densityAtBlocksCapAt_of_stored proj pass T ι hsites hcoeff hA hW hC hRd hc₀ hc₀i hc₀s
      hpass snake hb hlsupp hmul htrp hTS hρ hFa hneuCap hreach hsplit e he hFe Jc (S.pieceWordAt pa x) (hbase x hd)
      x.caps x.isCaps x.capLabels (hcfit x) (hJc x hd hg hrd)).1
    hBT := fun x hd _ _ => (densityAtBlocksAt_tree proj pass T ι hsites hcoeff hA hW hC hRd hc₀ hc₀i hc₀s hpass
      snake hb hlsupp hmul htrp hTS hρ hFa hneu hreach hgrp hsplit e he hFe b₀ (S.pieceWordAt pa x) (hbase x hd)
      x.tree x.isTree x.treeLabels).2
    hBC := fun x hd hg hrd => (densityAtBlocksCapAt_of_stored proj pass T ι hsites hcoeff hA hW hC hRd hc₀ hc₀i
      hc₀s hpass snake hb hlsupp hmul htrp hTS hρ hFa hneuCap hreach hsplit e he hFe Jc (S.pieceWordAt pa x)
      (hbase x hd) x.caps x.isCaps x.capLabels (hcfit x) (hJc x hd hg hrd)).2 }

/-- **The block densities at the member of an atom on a domain**, at the charts and readers cut by an atom `c₀` of
the scalars passing the letters of the pieces (`StoredTable.atomDensityDataOfPass`, the atom passing the readers). -/
def StoredTable.atomDensityDataOf (proj : R.LetterProjections S.base) (pass : R.Passages S.base)
    (T : W.StoredTable CL X Ch S.spin (fun _ => S.parity) ρ bound Fa) (ι : Fin T.fitCount ≃ Fin S.blockCount)
    (hsites : ∀ b, S.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, S.blockCoeff (ι b) = T.fitCoeff b)
    (hr : 0 < R.rdim) {ls : Set (Fin R.letters)} {ChU : W.LocalCharts S.reader} (hA : W.Actual CL X ChU)
    (hcut : Ch = ChU.cutBy c₀) (hc_l : R.LetterCentralOn laws ls c₀) (hls : ∀ a, S.base a ∈ ls ∧ R.dual (S.base a) ∈ ls)
    (hcS : W.Scalar c₀) (hch : ∀ a, R.OBimod laws (ChU.chart a)) (hW : W.Laws) (hC : Ch.Laws)
    (hRd : W.ReaderLaws (cutReaders R c₀ S.reader)) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin S.pieces) (e : W.Atom), W.reach (cutReaders R c₀ S.reader) a e ≠ none →
      R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin S.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin S.pieces)) {e k : W.Atom}, W.trm (cutReaders R c₀ S.reader) e L' = some k →
      ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord (cutReaders R c₀ S.reader) L' U')
              (otensor laws (W.transportPath Ch L' f) (readerWord laws (cutReaders R c₀ S.reader) L')) =
            ocomp laws (otensor laws (readerWord laws (cutReaders R c₀ S.reader) L') f)
              (W.rpassWord (cutReaders R c₀ S.reader) L' U))
    (hTS : W.TransportStateLaws Ch) (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin S.pieces)) {k k' : W.Atom}, Fa k → W.trm (cutReaders R c₀ S.reader) k L' = some k' →
      Fa k')
    (hneu : ∀ (M : List (Fin S.pieces)) (t' : Expr R.signature [] (M.map S.base)), IsFlatTreeState t' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (cutReaders R c₀ S.reader a) ≠ 0 →
      W.reach (cutReaders R c₀ S.reader) a e ≠ none)
    (hgrp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w), IsFlatTreeState t →
      ∀ ℓ : Expr.Labels R.Perms R.readerCount t, ∀ v ∈ treeVertices R.slotAct t ℓ, v.positions.length ≤ bound)
    (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1) (hFe : Fa e) (b₀ : Fin S.blockCount)
    (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces)
    (pa_slot : ∀ a ∈ Set.range S.base, ∀ i, (S.slotOf (pa a (some i)) : ℕ) = i.val) {dom : ShapedInput R → Prop}
    (hbase : ∀ x, dom x → (S.pieceWordAt pa x).map S.base = x.word) (Jc : S.CapIndexFn)
    (hcfit : ∀ x, ∀ kp ∈ capBlockListTwP (fun n _ => Jc (S.pieceWordAt pa x) x.caps x.capLabels n) x.caps
      x.capLabels, kp.2.map (fun q => (S.pieceWordAt pa x)[q]?) = (S.blockSites kp.1).map some)
    (hcp : S.CapIdxPrintedOn pa dom Jc)
    (hneuCap : ∀ (M : List (Fin S.pieces)) (cs' : Expr R.signature (M.map S.base) []), IsCapSystem cs' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentCap Ch M cs' ℓ'))
    (hJc : ∀ x (hd : dom x), x.gate → x.IsRead → densTrace laws (cutReaders R c₀ S.reader) e (S.pieceWordAt pa x)
        (cupOn laws (S.pieceWordAt pa x) (hbase x hd) x.caps x.capLabels) ≠ 0 →
      ∀ n (_ : n < (capVerticesTw x.caps x.capLabels (List.range x.word.length)
          (List.replicate x.word.length 1)).length),
        ∃ b₁ : Fin T.count, Jc (S.pieceWordAt pa x) x.caps x.capLabels n =
            ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) b₁) ∧ T.member b₁ = e ∧
          S.IsMarginalBlock proj pass (S.pieceWordAt pa x) (VerificationData.capPositions x.caps x.capLabels n)
            (W.capSpinorAt Ch (ρ e) (S.pieceWordAt pa x) x.caps x.capLabels)
            (Jc (S.pieceWordAt pa x) x.caps x.capLabels n)) :
    AtomDensityData S Ch c₀ hW hsplit e he (ρ e) (hρ e hFe) (T.genDataAt e) dom (T.AtBlock e) :=
  StoredTable.atomDensityDataOfPass proj pass T ι hsites hcoeff hr hA hcut hc_l.1
    (ocut_eq_rcut_readers_of_central hc_l hls S.obimod_reader) hcS hch hW hC hRd hc₀i hc₀s snake hb hlsupp hmul htrp
    hTS hρ hFa hneu hreach hgrp hsplit e he hFe b₀ pa pa_slot hbase Jc hcfit hcp hneuCap hJc

end Assembly

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
