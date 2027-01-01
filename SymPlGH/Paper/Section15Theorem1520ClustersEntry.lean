module

public import SymPlGH.Paper.Section15Theorem1520ClustersAtom
public import SymPlGH.Paper.Section15Theorem1520ClustersWire
public import SymPlGH.Paper.Section15EntryFormPrinted

/-!
# The form of one entry of a tree map at a cut (Theorem 15.20)

At a cut `e = α_g e'`, `e'` an atom below a corner `c`, the charts those of the readers cut by `c`, a table `T` of
stored blocks with the blocks of the shared data, and a state `t` of any shape on a word of pieces `U` whose term with
the labels moved by `g⁻¹` factors through the hull of every nonempty group of a built family of groups of at most
`bound` positions, and is fixed by the readers of `U`: the readers twisted by `g` fix the term, the density of the
term at `e` in the coordinates carried by `g` has the form of one entry with the blocks of the marginal indices at `e'`
(`formAt_hulls`), and the printed zero test and scalar are those of the trace of the cut density at `e'`
(`printedScalar_hulls`).

* `movedTerm`: the term of a state with its labels moved by `g⁻¹`;
* `cutCornerAt`: the corner passing the readers cut by a central idempotent passing them;
* `hullBlocks`, `hullTrace`: the blocks of the marginal indices at `e'` and the trace of the cut density at `e'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)
open HullProduct

section Hulls

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {S : VerShared R laws} {c : R.Reg → L.K} {Ch : W.LocalCharts (cutReaders R c S.reader)}
  {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
  {ρ : ∀ k : W.Atom, W.AtomReading Ch.ty S.spin S.parity k} {bound : ℕ} {Fa : W.Atom → Prop}

variable (laws) in
/-- **The term of a state with its labels moved by `g⁻¹`.** -/
def movedTerm (g : R.Perms) {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount t) : R.OMap [] w :=
  Record.termOf R laws t (VerificationInput.movedLabels g⁻¹ t ℓ)

variable (W S) in
/-- **The corner passing the readers cut by a central idempotent passing them.** -/
def cutCornerAt (Ch : W.LocalCharts (cutReaders R c S.reader)) (hCh : Ch.Laws)
    (hRd : W.ReaderLaws (cutReaders R c S.reader)) (hc : R.IsCentral c) (hci : R.prod c c = c)
    (hcs : R.star c = c) (hpass : ∀ a, ocut R c (S.reader a) = rcut laws c (S.reader a))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (cutReaders R c S.reader a) ≠ 0 →
      W.reach (cutReaders R c S.reader) a e ≠ none) : W.PassingCorner S :=
  ⟨c, cutReaders R c S.reader, Ch, hCh, fun _ => rfl, hRd, hc, hci, hcs, hpass, hreach⟩

/-- The term of a state is the twist by `g` of its term with the labels moved by `g⁻¹`. -/
theorem termOf_eq_otwist_movedTerm (g : R.Perms) {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount t) :
    Record.termOf R laws t ℓ = otwist laws g (movedTerm laws g t ℓ) :=
  termOf_eq_otwist_movedLabels_inv laws g t ℓ

/-- **The twisted readers fix a state whose moved term the readers fix.** -/
theorem readerWord_slotTwist_of_moved (V : VerShared R laws) (g : R.Perms) (U : List (Fin V.pieces))
    (t : Expr R.signature [] (U.map V.base)) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (hfix : ocomp laws (readerWord laws V.reader U) (movedTerm laws g t ℓ) = movedTerm laws g t ℓ) :
    ocomp laws (readerWord laws (V.slotTwist g).reader U) (Record.termOf R laws t ℓ) = Record.termOf R laws t ℓ := by
  have htt := termOf_eq_otwist_movedTerm (laws := laws) g t ℓ
  have h2 : ocomp laws (readerWord laws (twistReaders laws g V.reader) U) (otwist laws g (movedTerm laws g t ℓ)) =
      otwist laws g (movedTerm laws g t ℓ) := by
    rw [readerWord_twistReaders, ← otwist_ocomp laws g (leftLinear_readerWord V.reader U), hfix]
  refine (congrArg (ocomp laws (readerWord laws (twistReaders laws g V.reader) U)) htt).trans (h2.trans htt.symm)

/-- **The density of a state at `α_g e'` with the twisted readers is the twist of the density of its moved term.** -/
theorem cutStateDensity_movedTerm (V : VerShared R laws) (g : R.Perms) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (U : List (Fin V.pieces)) (t : Expr R.signature [] (U.map V.base)) (ℓ : Expr.Labels R.Perms R.readerCount t) :
    cutStateDensity laws (V.slotTwist g) (R.slotAction g *ᵥ z) U (Record.termOf R laws t ℓ) =
      otwist laws g (cutStateDensity laws V z U (movedTerm laws g t ℓ)) := by
  exact (congrArg (cutStateDensity laws (V.slotTwist g) (R.slotAction g *ᵥ z) U)
    (termOf_eq_otwist_movedTerm (laws := laws) g t ℓ)).trans
    (cutStateDensity_twist V g hz U (leftLinear_termOf' laws _ _))

variable (W Ch ρ) in
/-- **The blocks of the marginal indices at `e'` of the moved term of a state.** -/
def hullBlocks (proj : R.LetterProjections S.base) (pass : R.Passages S.base) (b₀ : Fin S.blockCount)
    (e' : W.Atom) (g : R.Perms) (U : List (Fin S.pieces)) (t : Expr R.signature [] (U.map S.base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) (ps : List (List ℕ)) : List (Fin S.blockCount × List ℕ) :=
  W.hullClusterBlocks Ch ρ proj pass b₀ e' U (movedTerm laws g t ℓ) ps

variable (laws c S) in
/-- **The trace of the cut density at `e'` of the moved term of a state.** -/
def hullTrace (e' : W.Atom) (g : R.Perms) (U : List (Fin S.pieces)) (t : Expr R.signature [] (U.map S.base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) : L.K :=
  densTrace laws (cutReaders R c S.reader) e' U (movedTerm laws g t ℓ)

/-- **The form of one entry of a state at a cut, with the blocks of the marginal indices** (Theorem 15.20): at
`e = α_g e'`, for a state whose moved term factors through the hull of every nonempty group of a built family of
groups of at most `bound` positions and is fixed by the readers of `U`, the density in the coordinates carried by `g`
has the form of one entry with the blocks of the marginal indices at `e'`, every block of zero coefficients or stored at
`e'`, and the printed zero test and scalar of the trace of the cut density at `e'`. -/
theorem formAt_hulls (proj : R.LetterProjections S.base) (pass : R.Passages S.base)
    (T : W.StoredTable CL X Ch S.spin (fun _ => S.parity) ρ bound Fa) (ι : Fin T.fitCount ≃ Fin S.blockCount)
    (hsites : ∀ b, S.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, S.blockCoeff (ι b) = T.fitCoeff b)
    (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws (cutReaders R c S.reader))
    (hc : R.IsCentral c) (hci : R.prod c c = c) (hcs : R.star c = c)
    (hpass : ∀ a, ocut R c (S.reader a) = rcut laws c (S.reader a)) (snake : R.Snake) (hb : R.StandardBends)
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
    (hTS : W.TransportStateLaws Ch) (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin S.pieces)) {k k' : W.Atom}, Fa k → W.trm (cutReaders R c S.reader) k L' = some k' →
      Fa k')
    (hneu : ∀ (M : List (Fin S.pieces)) (t' : Expr R.signature [] (M.map S.base)) ℓ',
      W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (cutReaders R c S.reader a) ≠ 0 →
      W.reach (cutReaders R c S.reader) a e ≠ none)
    (hsplit : W.Split) (e' : W.Atom) (he' : R.prod e'.1 c = e'.1) (hFe : Fa e') (b₀ : Fin S.blockCount)
    (g : R.Perms) (U : List (Fin S.pieces)) (t : Expr R.signature [] (U.map S.base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) (ps : List (List ℕ)) (hBps : Built U.length ps)
    (hps : ∀ q ∈ ps, q ≠ [] → HullFactAny laws t (VerificationInput.movedLabels g⁻¹ t ℓ) (lo q) (len q))
    (hbd : ∀ q ∈ ps, q.length ≤ bound)
    (hfix : ocomp laws (readerWord laws S.reader U) (movedTerm laws g t ℓ) = movedTerm laws g t ℓ)
    (hz : Matrix.trace (R.leftMul (R.slotAction g *ᵥ e'.1)) ≠ 0) :
    ocomp laws (readerWord laws (S.slotTwist g).reader U) (Record.termOf R laws t ℓ) = Record.termOf R laws t ℓ ∧
    FormAt S (cutCornerAt W S Ch hC hRd hc hci hcs hpass hreach).Ch (ρ e') g (R.slotAction g *ᵥ e'.1) U
      (cutStateDensity laws (S.slotTwist g) (R.slotAction g *ᵥ e'.1) U (Record.termOf R laws t ℓ))
      (hullBlocks W Ch ρ proj pass b₀ e' g U t ℓ ps) (fun k => ∃ b, T.member b = e' ∧ S.blockCoeff k = T.coeff b) ∧
    PrintedScalar S (cutCornerAt W S Ch hC hRd hc hci hcs hpass hreach).Ch (ρ e') g (R.slotAction g *ᵥ e'.1) U
      (cutStateDensity laws (S.slotTwist g) (R.slotAction g *ᵥ e'.1) U (Record.termOf R laws t ℓ))
      (hullBlocks W Ch ρ proj pass b₀ e' g U t ℓ ps)
      ((Overlap.Doubling.zeroFlag L).run (hullTrace laws S c e' g U t ℓ))
      (hullTrace laws S c e' g U t ℓ * (Matrix.trace (R.leftMul (R.slotAction g *ᵥ e'.1)))⁻¹) := by
  set K := cutCornerAt W S Ch hC hRd hc hci hcs hpass hreach with hKdef
  have hK : R.prod e'.1 K.c = e'.1 := he'
  have hρe := hρ e' hFe
  obtain ⟨hfit, c₁, y, hy, hact, hω, hstore⟩ := blockData_hulls proj pass T ι hsites hcoeff hA hW hC hRd hc hci hcs
    hpass snake hb hlsupp hmul htrp hTS hρ hFa hneu hreach hsplit e' he' hFe b₀ U t
    (VerificationInput.movedLabels g⁻¹ t ℓ) ps hBps hps hbd
  have hM : W.act K.Ch U (c₁ • y) = cutStateDensity laws S e'.1 U (movedTerm laws g t ℓ) :=
    hact.trans (PhaseComp.stateDensity_eq_cut _ U _)
  have hF₀ := formAt_of_act hW K snake hb (ρ e') hρe g U _ hfit c₁ hy hω hM (fun ht => by
      unfold cutStateDensity
      erw [PassingCorner.pieceProj_eq_zero_of_readers K hK _ ht]
      exact ocomp_zero_left _)
    hBps (Or.inl (by
      show (ps.map fun pos => (_, pos)).map Prod.snd = ps
      rw [List.map_map]
      exact List.map_id'' (fun _ => rfl) ps))
    (Listed := fun k => ∃ b, T.member b = e' ∧ S.blockCoeff k = T.coeff b)
    (fun hM0 kp hkp => (unitBlock_of_atBlock hW T hρ (hstore (fun h0 => hM0 (by
      exact h0)) kp hkp)).imp_right fun h => ⟨h.1, h.2⟩)
  have hden := cutStateDensity_movedTerm S g e'.2.1.1 U t ℓ
  have hF : FormAt S K.Ch (ρ e') g (R.slotAction g *ᵥ e'.1) U
      (cutStateDensity laws (S.slotTwist g) (R.slotAction g *ᵥ e'.1) U (Record.termOf R laws t ℓ))
      (hullBlocks W Ch ρ proj pass b₀ e' g U t ℓ ps) (fun k => ∃ b, T.member b = e' ∧ S.blockCoeff k = T.coeff b) := by
    rw [hden]
    exact hF₀
  have hLL : R.LeftLinear (cutStateDensity laws S e'.1 U (movedTerm laws g t ℓ)) :=
    leftLinear_ocomp_of_left laws
      (leftLinear_ocut_central laws e'.2.1.1 (leftLinear_readerWord (laws := laws) S.reader U)) _
  have htr : Matrix.trace (atUnit (R.regAlgebra laws)
      (cutStateDensity laws (S.slotTwist g) (R.slotAction g *ᵥ e'.1) U (Record.termOf R laws t ℓ))) =
      hullTrace laws S c e' g U t ℓ := by
    rw [hden, otwist_eq_moveRef laws g hLL]
    exact (trace_atUnit_moveRef laws g _).trans (trace_cutStateDensity_eq_densTrace K hK U _)
  exact ⟨readerWord_slotTwist_of_moved S g U t ℓ hfix, hF,
    printedScalar_of_formAt hF hz htr (Overlap.Doubling.zeroFlag_run _)⟩

end Hulls

end SymPlGH.Paper.EntryForm
