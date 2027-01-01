module

public import SymPlGH.Paper.Section15Theorem1520ClustersAtom
public import SymPlGH.Paper.Section15Theorem1520PrinterPrograms

/-!
# The marginal indices of a tree map are read from two traces (Theorem 15.20, Step 7)

At an atom `e`, for a state of any shape whose term factors through the hull of every nonempty group of a built family,
the test code of a stored block at a group against the unit spinor of the state is the code of its gated trace against
the trace of the cut density (`margCode_eq_xtraceCode`): a stored block reads the marginal exactly when it fits the
pieces, is a unit vector and its placed trace is the trace of the density (`margCode_spinorOf`,
`code_gatedTrace`). So the blocks of the marginal indices are those the printer reads from the traces
(`hullClusterBlocks_eq_xtraceBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend HullProduct

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}

open Classical in
/-- **The test code of a stored block at a group is the code of its gated trace** (Theorem 15.20, Step 7), for a state
of any shape whose term factors through the hull of every nonempty group of a built family. -/
theorem margCode_eq_xtraceCode {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}
    (proj : R.LetterProjections V.base) (pass : R.Passages V.base)
    (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin V.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin V.pieces)) {e k : W.Atom}, W.trm rd e L' = some k → ∀ {U U' : List W.T}
      {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord rd L' U') (otensor laws (W.transportPath Ch L' f) (readerWord laws rd L')) =
            ocomp laws (otensor laws (readerWord laws rd L') f) (W.rpassWord rd L' U))
    (hT : W.TransportStateLaws Ch) {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
    (ρ : ∀ k : W.Atom, W.AtomReading Ch.ty V.spin (par k) k) {Fa : W.Atom → Prop} (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, Fa k → W.trm rd k L' = some k' → Fa k')
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)) ℓ',
      W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    (U : List (Fin V.pieces)) (t : Expr R.signature [] (U.map V.base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) (ps : List (List ℕ)) (hBps : Built U.length ps)
    (hps : ∀ q ∈ ps, q ≠ [] → HullFactAny laws t ℓ (lo q) (len q)) {e : W.Atom} (hFe : Fa e)
    (hpar : par e = V.parity) {pos : List ℕ} (hpos : pos ∈ ps) (b : Fin V.blockCount) :
    V.margCode proj pass U pos (W.spinorOf Ch (ρ e) U (termOf R laws t ℓ) ps) b =
      xtraceCode V U (W.gatedTrace proj pass Ch (ρ e) U (termOf R laws t ℓ))
        (densTrace laws rd e U (termOf R laws t ℓ)) pos b := by
  rw [margCode_spinorOf hA hW hC hRd hrb hri hra snake hb hlsupp hreach (hρ e hFe) hpar U (twisted_termOf t ℓ)
    (olin_termOf laws t ℓ) (hneu U t ℓ) (bentTree_mem_actDiag hA hW hC hrb hra U t ℓ (hneu U t ℓ) e) hBps
    (exists_unitSpinorAt_hulls hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT ρ hρ hFa hneu hreach U t ℓ ps
      hBps hps hFe hpar) hpos b]
  unfold xtraceCode
  exact (code_gatedTrace (ρ e) U _ pos b _).symm

/-- **The blocks of the marginal indices are those read from the traces** (Theorem 15.20, Step 7), for a state of any
shape whose term factors through the hull of every nonempty group of a built family. -/
theorem hullClusterBlocks_eq_xtraceBlocks {S : VerShared R laws} {c : R.Reg → L.K}
    {Ch : W.LocalCharts (cutReaders R c S.reader)} {ρ : ∀ k : W.Atom, W.AtomReading Ch.ty S.spin S.parity k}
    (proj : R.LetterProjections S.base) (pass : R.Passages S.base) (b₀ : Fin S.blockCount)
    (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws (cutReaders R c S.reader))
    (hrb : ∀ a, R.OBimod laws (cutReaders R c S.reader a))
    (hri : ∀ a, ocomp laws (cutReaders R c S.reader a) (cutReaders R c S.reader a) = cutReaders R c S.reader a)
    (hra : ∀ a, oadj laws (cutReaders R c S.reader a) = cutReaders R c S.reader a) (snake : R.Snake)
    (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin S.pieces) (e : W.Atom), W.reach (cutReaders R c S.reader) a e ≠ none →
      R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin S.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin S.pieces)) {e k : W.Atom}, W.trm (cutReaders R c S.reader) e L' = some k →
      ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord (cutReaders R c S.reader) L' U')
              (otensor laws (W.transportPath Ch L' f) (readerWord laws (cutReaders R c S.reader) L')) =
            ocomp laws (otensor laws (readerWord laws (cutReaders R c S.reader) L') f)
              (W.rpassWord (cutReaders R c S.reader) L' U))
    (hT : W.TransportStateLaws Ch) {Fa : W.Atom → Prop} (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin S.pieces)) {k k' : W.Atom}, Fa k → W.trm (cutReaders R c S.reader) k L' = some k' →
      Fa k')
    (hneu : ∀ (M : List (Fin S.pieces)) (t' : Expr R.signature [] (M.map S.base)) ℓ',
      W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (cutReaders R c S.reader a) ≠ 0 →
      W.reach (cutReaders R c S.reader) a e ≠ none)
    (U : List (Fin S.pieces)) (t : Expr R.signature [] (U.map S.base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) (ps : List (List ℕ)) (hBps : Built U.length ps)
    (hps : ∀ q ∈ ps, q ≠ [] → HullFactAny laws t ℓ (lo q) (len q)) {e : W.Atom} (hFe : Fa e) :
    W.hullClusterBlocks Ch ρ proj pass b₀ e U (termOf R laws t ℓ) ps =
      xtraceBlocks S b₀ U (W.gatedTrace proj pass Ch (ρ e) U (termOf R laws t ℓ))
        (densTrace laws (cutReaders R c S.reader) e U (termOf R laws t ℓ)) ps := by
  unfold hullClusterBlocks clusterIdx xtraceBlocks
  refine List.map_congr_left fun pos hpos => ?_
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact margCode_eq_xtraceCode (par := fun _ => S.parity) proj pass hA hW hC hRd hrb hri hra snake hb hlsupp hmul
    htrp hT ρ hρ hFa hneu hreach U t ℓ ps hBps hps hFe rfl hpos b

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
