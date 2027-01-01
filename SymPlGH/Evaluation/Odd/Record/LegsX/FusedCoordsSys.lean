module

public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedMates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fused coordinates at the pair of a shore with any reader system

Lemma 15.17.

At the fused datum with a reader system on the fused pairs (`ResolvedChargedData.fusedSys`) the fused letter of the
shore `s` is the wire word `V^v V` of the wire of that shore through the coordinates of its word: its passage is the
passage of the word and its cup and cap are the nested cup and cap of the wire word, so the fused coordinates at the
pair of the shore hold (`ResolvedChargedData.fusedCoordsAtSys`). The wire has its two pivotal bends
(`fusedWire_pivotDSys`, `fusedWire_pivotVSys`), and the fused datum has pivotal bends (`fused_pivotalBends'Sys`): its
cups, caps and duals are those of the fused datum with the readers of the slots.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open ExpansionTable (pairDeg pairDegV)

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (srt : Fin 2 → X.base.sorts)
  (rs : (k : Fin 2) → ReaderSystem X.base.slots (srt k))
  (reader : ∀ k, Fin (rs k).n →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

open ChargedInputData (shoreIdx shoreIdx_eq_one)

/-- **The coordinates of the fused letter of a shore, read on the wire word of that shore**: those of its word
`l(s, e) l(s, −e)`. -/
def fusedShoreEquivSys (s : Bool) :
    WordIdx ((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).letterDim [wemb (shoreIdx s)] ≃
      WordIdx ((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).letterDim [wireDual, wire] :=
  (Equiv.prodPUnit _).trans ((X.pairGroupingSys srt rs reader).fuseData.coord (shoreIdx s))

/-- **The passage through the wire word is the passage through the word of the fused letter.** -/
theorem fusedShore_wordCSys (s : Bool) (x1 x2 : Fin qP) (v u : Fin X.base.rdim) (y1 y2 : Fin qP) :
    wordC ((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).passage [wireDual, wire]
        ((x1, (x2, ())), v) (u, (y1, (y2, ()))) =
      wordC ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).passage
        (X.pairOf (shoreIdx s)) ((x1, (x2, ())), v) (u, (y1, (y2, ()))) := by
  cases s
  all_goals
    show (∑ t, X.base.passage (X.base.dual (Charged.dletter period _ (pairDegV period _))) (x1, t) (u, y1) *
        ∑ t', X.base.passage (Charged.dletter period _ (pairDegV period _)) (x2, t') (t, y2) *
          (if v = t' then (1 : X.L.K) else 0)) =
      ∑ t, X.base.passage (Charged.dletter period _ (pairDeg period _)) (x1, t) (u, y1) *
        ∑ t', X.base.passage (Charged.dletter period _ (pairDegV period _)) (x2, t') (t, y2) *
          (if v = t' then (1 : X.L.K) else 0)
    exact Finset.sum_congr rfl fun t _ =>
      congrArg (· * _) (X.base_passage_congr (X.base_dual_leg _) x1 t u y1)

/-- **The nested cup of the word of the fused letter is the nested cup of the wire word.** -/
theorem fusedShore_cupMatSys (s : Bool) (x1 x2 y1 y2 : Fin qP) :
    ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).cupMat (X.pairOf (shoreIdx s))
        (x1, (x2, ())) (y1, (y2, ())) =
      ((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).cupMat [wireDual, wire]
        (x1, (x2, ())) (y1, (y2, ())) := by
  cases s
  all_goals
    show X.base.cup (Charged.dletter period _ (pairDeg period _)) (x1, (y2, ())) () *
        (X.base.cup (Charged.dletter period _ (pairDegV period _)) (x2, (y1, ())) () * (1 : Matrix Unit Unit X.L.K) ()
            ()) =
      X.base.cup (X.base.dual (Charged.dletter period _ (pairDegV period _))) (x1, (y2, ())) () *
        (X.base.cup (Charged.dletter period _ (pairDegV period _)) (x2, (y1, ())) () * (1 : Matrix Unit Unit X.L.K) ()
            ())
    exact congrArg (· * _) (X.base_cup_congr (X.base_dual_leg _).symm x1 y2)

/-- **The nested cap of the word of the fused letter is the nested cap of the wire word.** -/
theorem fusedShore_capMatSys (s : Bool) (y1 y2 x1 x2 : Fin qP) :
    ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).capMat (X.pairOf (shoreIdx s))
        (y1, (y2, ())) (x1, (x2, ())) =
      ((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).capMat [wireDual, wire]
        (y1, (y2, ())) (x1, (x2, ())) := by
  cases s
  · show (1 : Matrix Unit Unit X.L.K) () () *
        X.base.cap (Charged.dletter period false (pairDegV period false)) () (y1, (x2, ())) *
        X.base.cap (Charged.dletter period false (pairDeg period false)) () (y2, (x1, ())) =
      (1 : Matrix Unit Unit X.L.K) () () * X.base.cap (Charged.dletter period false (pairDegV period false)) () (y1,
          (x2, ())) *
        X.base.cap (X.base.dual (Charged.dletter period false (pairDegV period false))) () (y2, (x1, ()))
    rw [X.base_cap_congr (X.base_dual_leg false).symm y2 x1]
  · show (1 : Matrix Unit Unit X.L.K) () () * X.base.cap (Charged.dletter period true (pairDegV period true)) () (y1,
      (x2, ())) *
        X.base.cap (Charged.dletter period true (pairDeg period true)) () (y2, (x1, ())) =
      (1 : Matrix Unit Unit X.L.K) () () * X.base.cap (Charged.dletter period true (pairDegV period true)) () (y1, (x2,
          ())) *
        X.base.cap (X.base.dual (Charged.dletter period true (pairDegV period true))) () (y2, (x1, ()))
    rw [X.base_cap_congr (X.base_dual_leg true).symm y2 x1]

/-- The passage through the fused letter of a shore is the passage through its word, in the coordinates of the word. -/
theorem fusedShore_wordC_letterSys (s : Bool) (i : Fin ((X.fusedSys srt rs reader).letterDim (shoreIdx s)))
    (v u : Fin X.base.rdim) (j : Fin ((X.fusedSys srt rs reader).letterDim (shoreIdx s))) :
    wordC ((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).passage [wemb (shoreIdx s)]
        ((i, ()), v) (u, (j, ())) =
      wordC ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).passage
        (X.pairOf (shoreIdx s)) ((X.pairGroupingSys srt rs reader).fuseData.coord (shoreIdx s) i, v)
        (u, (X.pairGroupingSys srt rs reader).fuseData.coord (shoreIdx s) j) := by
  show ∑ t : Fin X.base.rdim,
      wordC ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).passage
      (X.pairOf (shoreIdx s)) ((X.pairGroupingSys srt rs reader).fuseData.coord (shoreIdx s) i, t)
      (u, (X.pairGroupingSys srt rs reader).fuseData.coord (shoreIdx s) j) * (if v = t then (1 : X.L.K) else 0) = _
  rw [Fintype.sum_eq_single v (fun t ht => by rw [ite_eq_right (Ne.symm ht), mul_zero]), ite_eq_left rfl, mul_one]

/-- **The passage of the fused letter of a shore is the passage of the wire word**, through the reindexing of its
coordinates. -/
theorem fusedShore_pass_naturalSys (hR : ((X.pairGroupingSys srt rs reader).fuseData).ReaderLaws) (s : Bool)
    (q : WordIdx ((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).letterDim [wireDual, wire] ×
      ((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).Reg)
    (p : ((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).Reg ×
      WordIdx ((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).letterDim [wemb (shoreIdx s)]) :
    ∑ x, (wordPassage (((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).refPassage
        (adjoinWire_laws (X.fused_lawsSys srt rs reader hR) (X.fusedWire_lawsSys srt rs reader s))) [wireDual, wire]).c
        q (p.1, x) * RecordDatum.permMat (L := X.L) (X.fusedShoreEquivSys srt rs reader s) x p.2 =
      ∑ y, RecordDatum.permMat (L := X.L) (X.fusedShoreEquivSys srt rs reader s) q.1 y *
        (wordPassage (((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).refPassage
          (adjoinWire_laws (X.fused_lawsSys srt rs reader hR) (X.fusedWire_lawsSys srt rs reader s)))
          [wemb (shoreIdx s)]).c
          (y, q.2) p := by
  rw [wordPassage_c, wordPassage_c,
    Fintype.sum_eq_single (X.fusedShoreEquivSys srt rs reader s p.2) (fun x hx => by simp [RecordDatum.permMat, hx]),
    Fintype.sum_eq_single ((X.fusedShoreEquivSys srt rs reader s).symm q.1) (fun y hy => by
      rw [RecordDatum.permMat, Matrix.of_apply, ite_eq_right (fun h => hy (by rw [h, Equiv.symm_apply_apply])),
        zero_mul])]
  simp only [RecordDatum.permMat, Matrix.of_apply, Equiv.apply_symm_apply, ite_true, mul_one, one_mul]
  obtain ⟨⟨a1, a2, ⟨⟩⟩, v⟩ := q
  obtain ⟨u, ⟨j, ⟨⟩⟩⟩ := p
  refine (X.fusedShore_wordCSys srt rs reader s a1 a2 v u _ _).trans ?_
  refine Eq.trans ?_ (X.fusedShore_wordC_letterSys srt rs reader s _ v u j).symm
  exact congrArg
    (fun z => wordC ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).passage
      (X.pairOf (shoreIdx s)) (z, v) (u, (X.pairGroupingSys srt rs reader).fuseData.coord (shoreIdx s) j))
    (((X.pairGroupingSys srt rs reader).fuseData.coord (shoreIdx s)).apply_symm_apply (a1, (a2, ()))).symm

/-- **The cup of the fused letter of a shore is the nested cup of the wire word**, through the reindexing. -/
theorem fusedShore_cupSys (s : Bool) (i j : Fin ((X.fusedSys srt rs reader).letterDim (shoreIdx s))) :
    (X.fusedSys srt rs reader).cup (shoreIdx s) (i, (j, ())) () =
      ((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).cupMat [wireDual, wire]
        (X.fusedShoreEquivSys srt rs reader s (i, ())) (X.fusedShoreEquivSys srt rs reader s (j, ())) :=
  X.fusedShore_cupMatSys srt rs reader s _ _ _ _

/-- **The cap of the fused letter of a shore is the nested cap of the wire word**, through the reindexing. -/
theorem fusedShore_capSys (s : Bool) (i j : Fin ((X.fusedSys srt rs reader).letterDim (shoreIdx s))) :
    (X.fusedSys srt rs reader).cap (shoreIdx s) () (j, (i, ())) =
      ((X.fusedSys srt rs reader).adjoinWire (X.fusedWireSys srt rs reader s)).capMat [wireDual, wire]
        (X.fusedShoreEquivSys srt rs reader s (j, ())) (X.fusedShoreEquivSys srt rs reader s (i, ())) :=
  X.fusedShore_capMatSys srt rs reader s _ _ _ _

/-- **The fused coordinates at the pair of a shore of the fused charged datum** (Lemma 15.17): the fused letter
of the shore `s` is the wire word `V^v V` of the wire `l(s, −e)` of that shore, through the coordinates of its word;
it is its own dual. -/
def fusedCoordsAtSys (hR : ((X.pairGroupingSys srt rs reader).fuseData).ReaderLaws) (s : Bool) :
    FusedCoordsAt (X.fused_lawsSys srt rs reader hR) (X.fusedWireSys srt rs reader s)
      (X.fusedWire_lawsSys srt rs reader s)
      (shoreIdx s) where
  e := X.fusedShoreEquivSys srt rs reader s
  eD := X.fusedShoreEquivSys srt rs reader s
  pass_natural := X.fusedShore_pass_naturalSys srt rs reader hR s
  pass_naturalD := X.fusedShore_pass_naturalSys srt rs reader hR s
  cup := X.fusedShore_cupSys srt rs reader s
  cap := X.fusedShore_capSys srt rs reader s

section Pivot

variable (hR : ((X.pairGroupingSys srt rs reader).fuseData).ReaderLaws)

/-- **The pivotal bend of `V` against `V^v` at the fused charged datum**: `(cup_V)^† = cap_{V^v}`. -/
theorem fusedWire_pivotVSys (s : Bool) :
    oadj (adjoinWire_laws (X.fused_lawsSys srt rs reader hR) (X.fusedWire_lawsSys srt rs reader s))
        (wireCupV (laws := X.fused_lawsSys srt rs reader hR) (X.fusedWire_lawsSys srt rs reader s)) =
      wireCapD (laws := X.fused_lawsSys srt rs reader hR) (X.fusedWire_lawsSys srt rs reader s) :=
  oadj_wireCupV (laws := X.fused_lawsSys srt rs reader hR) (X.fusedWire_lawsSys srt rs reader s)
    (chargedResolvedWire_capDual_pivot period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields
      X.block X.invRoot X.seed letterSort Fr Lt lrd X.h X.e X.L X.f X.conj X.hf s)

end Pivot

/-- The zero readers at the slots of the sorts of the fused pairs. -/
abbrev zeroReaderSlots : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K := fun _ _ => 0

/-- **The fused datum with a reader system has pivotal bends** (Lemma 15.17): its cups, caps and duals are
those of the fused datum with the readers of the slots. -/
theorem fused_pivotalBends'Sys : (X.fusedSys srt rs reader).PivotalBends' :=
  X.fused_pivotalBends' srt (X.zeroReaderSlots srt)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
