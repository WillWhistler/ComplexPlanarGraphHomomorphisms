module

public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWire
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFused

/-!
# The fused coordinates at the pair of a shore of the fused charged datum

Lemma 15.17.

The fused letter of the shore `s` of the fused charged datum is the word `l(s, e) l(s, −e)` of the base datum
(`e = 1` on the shore `true`, `e = −1` on the shore `false`), and the wire of that shore is `V = l(s, −e)` with
`V^v` its dual (`ResolvedChargedData.fusedWire`). The coordinates of the
fused letter are those of its word (`FuseData.coord`), that is those of the wire word `[V^v, V]`
(`ResolvedChargedData.fusedShoreEquiv`); the fused letter is its own dual. Its passage is the passage of the word, its
cup and cap the nested cup and cap of the word, and these are those of the wire word: the letters of the wire are the
letters of the word, the dual of `l(s, −e)` being `l(s, e)` (`ResolvedChargedData.fusedShore_wordC`,
`fusedShore_cupMat`, `fusedShore_capMat`). So the fused coordinates at the pair of the shore hold
(`ResolvedChargedData.fusedCoordsAt`). On a slot resolution of a code family (`ChargedInputData`) these are the
statements at the data on its resolved frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open ExpansionTable (pairDeg pairDegV)

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

open ChargedInputData (shoreIdx shoreIdx_eq_one)

/-- The dual of the leg `V = l(s, −e)` is `V^v = l(s, e)`. -/
theorem base_dual_leg (s : Bool) :
    X.base.dual (Charged.dletter period s (pairDegV period s)) = Charged.dletter period s (pairDeg period s) :=
  (dual_letter period s _).trans (by rw [ExpansionTable.neg_pairDegV])

/-- The passages of equal letters of the charged datum agree, in the coordinates of the leg. -/
theorem base_passage_congr {a c : Fin X.base.letters} (h : a = c) (i : Fin qP) (v u : Fin X.base.rdim) (j : Fin qP) :
    X.base.passage a (i, v) (u, j) = X.base.passage c (i, v) (u, j) := by
  subst h
  rfl

/-- The cups of equal letters of the charged datum agree, in the coordinates of the leg. -/
theorem base_cup_congr {a c : Fin X.base.letters} (h : a = c) (i j : Fin qP) :
    X.base.cup a (i, (j, ())) () = X.base.cup c (i, (j, ())) () := by
  subst h
  rfl

/-- The caps of equal letters of the charged datum agree, in the coordinates of the leg. -/
theorem base_cap_congr {a c : Fin X.base.letters} (h : a = c) (j i : Fin qP) :
    X.base.cap a () (j, (i, ())) = X.base.cap c () (j, (i, ())) := by
  subst h
  rfl

variable (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

/-- **The coordinates of the fused letter of a shore, read on the wire word of that shore**: those of its word
`l(s, e) l(s, −e)`. -/
def fusedShoreEquiv (s : Bool) :
    WordIdx ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).letterDim [wemb (shoreIdx s)] ≃
      WordIdx ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).letterDim [wireDual, wire] :=
  (Equiv.prodPUnit _).trans ((X.pairGrouping srt reader).fuseData.coord (shoreIdx s))

/-- **The passage through the wire word is the passage through the word of the fused letter.** -/
theorem fusedShore_wordC (s : Bool) (x1 x2 : Fin qP) (v u : Fin X.base.rdim) (y1 y2 : Fin qP) :
    wordC ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).passage [wireDual, wire]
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
theorem fusedShore_cupMat (s : Bool) (x1 x2 y1 y2 : Fin qP) :
    ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).cupMat (X.pairOf (shoreIdx s))
        (x1, (x2, ())) (y1, (y2, ())) =
      ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).cupMat [wireDual, wire]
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
theorem fusedShore_capMat (s : Bool) (y1 y2 x1 x2 : Fin qP) :
    ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).capMat (X.pairOf (shoreIdx s))
        (y1, (y2, ())) (x1, (x2, ())) =
      ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).capMat [wireDual, wire]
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
theorem fusedShore_wordC_letter (s : Bool) (i : Fin ((X.fused srt reader).letterDim (shoreIdx s)))
    (v u : Fin X.base.rdim) (j : Fin ((X.fused srt reader).letterDim (shoreIdx s))) :
    wordC ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).passage [wemb (shoreIdx s)]
        ((i, ()), v) (u, (j, ())) =
      wordC ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).passage
        (X.pairOf (shoreIdx s)) ((X.pairGrouping srt reader).fuseData.coord (shoreIdx s) i, v)
        (u, (X.pairGrouping srt reader).fuseData.coord (shoreIdx s) j) := by
  show ∑ t : Fin X.base.rdim,
      wordC ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).passage
      (X.pairOf (shoreIdx s)) ((X.pairGrouping srt reader).fuseData.coord (shoreIdx s) i, t)
      (u, (X.pairGrouping srt reader).fuseData.coord (shoreIdx s) j) * (if v = t then (1 : X.L.K) else 0) = _
  rw [Fintype.sum_eq_single v (fun t ht => by rw [ite_eq_right (Ne.symm ht), mul_zero]), ite_eq_left rfl, mul_one]

/-- **The passage of the fused letter of a shore is the passage of the wire word**, through the reindexing of its
coordinates. -/
theorem fusedShore_pass_natural (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws) (s : Bool)
    (q : WordIdx ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).letterDim [wireDual, wire] ×
      ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).Reg)
    (p : ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).Reg ×
      WordIdx ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).letterDim [wemb (shoreIdx s)]) :
    ∑ x, (wordPassage (((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).refPassage
        (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))) [wireDual, wire]).c
        q (p.1, x) * RecordDatum.permMat (L := X.L) (X.fusedShoreEquiv srt reader s) x p.2 =
      ∑ y, RecordDatum.permMat (L := X.L) (X.fusedShoreEquiv srt reader s) q.1 y *
        (wordPassage (((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).refPassage
          (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))) [wemb (shoreIdx s)]).c
          (y, q.2) p := by
  rw [wordPassage_c, wordPassage_c,
    Fintype.sum_eq_single (X.fusedShoreEquiv srt reader s p.2) (fun x hx => by simp [RecordDatum.permMat, hx]),
    Fintype.sum_eq_single ((X.fusedShoreEquiv srt reader s).symm q.1) (fun y hy => by
      rw [RecordDatum.permMat, Matrix.of_apply, ite_eq_right (fun h => hy (by rw [h, Equiv.symm_apply_apply])), zero_mul])]
  simp only [RecordDatum.permMat, Matrix.of_apply, Equiv.apply_symm_apply, ite_true, mul_one, one_mul]
  obtain ⟨⟨a1, a2, ⟨⟩⟩, v⟩ := q
  obtain ⟨u, ⟨j, ⟨⟩⟩⟩ := p
  refine (X.fusedShore_wordC srt reader s a1 a2 v u _ _).trans ?_
  refine Eq.trans ?_ (X.fusedShore_wordC_letter srt reader s _ v u j).symm
  exact congrArg
    (fun z => wordC ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).passage
      (X.pairOf (shoreIdx s)) (z, v) (u, (X.pairGrouping srt reader).fuseData.coord (shoreIdx s) j))
    (((X.pairGrouping srt reader).fuseData.coord (shoreIdx s)).apply_symm_apply (a1, (a2, ()))).symm

/-- **The cup of the fused letter of a shore is the nested cup of the wire word**, through the reindexing. -/
theorem fusedShore_cup (s : Bool) (i j : Fin ((X.fused srt reader).letterDim (shoreIdx s))) :
    (X.fused srt reader).cup (shoreIdx s) (i, (j, ())) () =
      ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).cupMat [wireDual, wire]
        (X.fusedShoreEquiv srt reader s (i, ())) (X.fusedShoreEquiv srt reader s (j, ())) :=
  X.fusedShore_cupMat srt reader s _ _ _ _

/-- **The cap of the fused letter of a shore is the nested cap of the wire word**, through the reindexing. -/
theorem fusedShore_cap (s : Bool) (i j : Fin ((X.fused srt reader).letterDim (shoreIdx s))) :
    (X.fused srt reader).cap (shoreIdx s) () (j, (i, ())) =
      ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).capMat [wireDual, wire]
        (X.fusedShoreEquiv srt reader s (j, ())) (X.fusedShoreEquiv srt reader s (i, ())) :=
  X.fusedShore_capMat srt reader s _ _ _ _

/-- **The fused coordinates at the pair of a shore of the fused charged datum** (Lemma 15.17): the fused letter
of the shore `s` is the wire word `V^v V` of the wire `l(s, −e)` of that shore, through the coordinates of its word;
it is its own dual. -/
def fusedCoordsAt (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws) (s : Bool) :
    FusedCoordsAt (X.fused_laws srt reader hR) (X.fusedWire srt reader s) (X.fusedWire_laws srt reader s)
      (shoreIdx s) where
  e := X.fusedShoreEquiv srt reader s
  eD := X.fusedShoreEquiv srt reader s
  pass_natural := X.fusedShore_pass_natural srt reader hR s
  pass_naturalD := X.fusedShore_pass_natural srt reader hR s
  cup := X.fusedShore_cup srt reader s
  cap := X.fusedShore_cap srt reader s

end ResolvedChargedData

namespace ChargedInputData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd)

variable (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

/-- The dual of the leg `V = l(s, −e)` is `V^v = l(s, e)`. -/
theorem base_dual_leg (s : Bool) :
    X.base.dual (Charged.dletter period s (pairDegV period s)) = Charged.dletter period s (pairDeg period s) :=
  X.toResolved.base_dual_leg s

/-- The passages of equal letters of the charged datum agree, in the coordinates of the leg. -/
theorem base_passage_congr {a c : Fin X.base.letters} (h : a = c) (i : Fin qP) (v u : Fin X.base.rdim) (j : Fin qP) :
    X.base.passage a (i, v) (u, j) = X.base.passage c (i, v) (u, j) :=
  X.toResolved.base_passage_congr h i v u j

/-- The cups of equal letters of the charged datum agree, in the coordinates of the leg. -/
theorem base_cup_congr {a c : Fin X.base.letters} (h : a = c) (i j : Fin qP) :
    X.base.cup a (i, (j, ())) () = X.base.cup c (i, (j, ())) () :=
  X.toResolved.base_cup_congr h i j

/-- The caps of equal letters of the charged datum agree, in the coordinates of the leg. -/
theorem base_cap_congr {a c : Fin X.base.letters} (h : a = c) (j i : Fin qP) :
    X.base.cap a () (j, (i, ())) = X.base.cap c () (j, (i, ())) :=
  X.toResolved.base_cap_congr h j i

/-- **The coordinates of the fused letter of a shore, read on the wire word of that shore**: those of its word
`l(s, e) l(s, −e)`. -/
abbrev fusedShoreEquiv (s : Bool) :
    WordIdx ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).letterDim [wemb (shoreIdx s)] ≃
      WordIdx ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).letterDim [wireDual, wire] :=
  X.toResolved.fusedShoreEquiv srt reader s

/-- **The passage through the wire word is the passage through the word of the fused letter.** -/
theorem fusedShore_wordC (s : Bool) (x1 x2 : Fin qP) (v u : Fin X.base.rdim) (y1 y2 : Fin qP) :
    wordC ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).passage [wireDual, wire]
        ((x1, (x2, ())), v) (u, (y1, (y2, ()))) =
      wordC ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).passage
        (X.pairOf (shoreIdx s)) ((x1, (x2, ())), v) (u, (y1, (y2, ()))) :=
  X.toResolved.fusedShore_wordC srt reader s x1 x2 v u y1 y2

/-- **The nested cup of the word of the fused letter is the nested cup of the wire word.** -/
theorem fusedShore_cupMat (s : Bool) (x1 x2 y1 y2 : Fin qP) :
    ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).cupMat (X.pairOf (shoreIdx s))
        (x1, (x2, ())) (y1, (y2, ())) =
      ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).cupMat [wireDual, wire]
        (x1, (x2, ())) (y1, (y2, ())) :=
  X.toResolved.fusedShore_cupMat srt reader s x1 x2 y1 y2

/-- **The nested cap of the word of the fused letter is the nested cap of the wire word.** -/
theorem fusedShore_capMat (s : Bool) (y1 y2 x1 x2 : Fin qP) :
    ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).capMat (X.pairOf (shoreIdx s))
        (y1, (y2, ())) (x1, (x2, ())) =
      ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).capMat [wireDual, wire]
        (y1, (y2, ())) (x1, (x2, ())) :=
  X.toResolved.fusedShore_capMat srt reader s y1 y2 x1 x2

/-- The passage through the fused letter of a shore is the passage through its word, in the coordinates of the word. -/
theorem fusedShore_wordC_letter (s : Bool) (i : Fin ((X.fused srt reader).letterDim (shoreIdx s)))
    (v u : Fin X.base.rdim) (j : Fin ((X.fused srt reader).letterDim (shoreIdx s))) :
    wordC ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).passage [wemb (shoreIdx s)]
        ((i, ()), v) (u, (j, ())) =
      wordC ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).passage
        (X.pairOf (shoreIdx s)) ((X.pairGrouping srt reader).fuseData.coord (shoreIdx s) i, v)
        (u, (X.pairGrouping srt reader).fuseData.coord (shoreIdx s) j) :=
  X.toResolved.fusedShore_wordC_letter srt reader s i v u j

/-- **The passage of the fused letter of a shore is the passage of the wire word**, through the reindexing of its
coordinates. -/
theorem fusedShore_pass_natural (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws) (s : Bool)
    (q : WordIdx ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).letterDim [wireDual, wire] ×
      ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).Reg)
    (p : ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).Reg ×
      WordIdx ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).letterDim [wemb (shoreIdx s)]) :
    ∑ x, (wordPassage (((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).refPassage
        (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))) [wireDual, wire]).c
        q (p.1, x) * RecordDatum.permMat (L := X.L) (X.fusedShoreEquiv srt reader s) x p.2 =
      ∑ y, RecordDatum.permMat (L := X.L) (X.fusedShoreEquiv srt reader s) q.1 y *
        (wordPassage (((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).refPassage
          (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))) [wemb (shoreIdx s)]).c
          (y, q.2) p :=
  X.toResolved.fusedShore_pass_natural srt reader hR s q p

/-- **The cup of the fused letter of a shore is the nested cup of the wire word**, through the reindexing. -/
theorem fusedShore_cup (s : Bool) (i j : Fin ((X.fused srt reader).letterDim (shoreIdx s))) :
    (X.fused srt reader).cup (shoreIdx s) (i, (j, ())) () =
      ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).cupMat [wireDual, wire]
        (X.fusedShoreEquiv srt reader s (i, ())) (X.fusedShoreEquiv srt reader s (j, ())) :=
  X.toResolved.fusedShore_cup srt reader s i j

/-- **The cap of the fused letter of a shore is the nested cap of the wire word**, through the reindexing. -/
theorem fusedShore_cap (s : Bool) (i j : Fin ((X.fused srt reader).letterDim (shoreIdx s))) :
    (X.fused srt reader).cap (shoreIdx s) () (j, (i, ())) =
      ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).capMat [wireDual, wire]
        (X.fusedShoreEquiv srt reader s (j, ())) (X.fusedShoreEquiv srt reader s (i, ())) :=
  X.toResolved.fusedShore_cap srt reader s i j

/-- **The fused coordinates at the pair of a shore of the fused charged datum** (Lemma 15.17): the fused letter
of the shore `s` is the wire word `V^v V` of the wire `l(s, −e)` of that shore, through the coordinates of its word;
it is its own dual. -/
abbrev fusedCoordsAt (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws) (s : Bool) :
    FusedCoordsAt (X.fused_laws srt reader hR) (X.fusedWire srt reader s) (X.fusedWire_laws srt reader s)
      (shoreIdx s) :=
  X.toResolved.fusedCoordsAt srt reader hR s

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
