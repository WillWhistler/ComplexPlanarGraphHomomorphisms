module

public import SymPlGH.Evaluation.Odd.Record.WindowFusedAtoms
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLetterPasses
public import SymPlGH.Evaluation.Odd.Record.HullDensities

/-!
# The inverse transport commutes with the diagrams

Lemma 15.17 (the structural maps lift naturally for the passages through `W` and `W^v` and for the other neutral
lifts), Theorem 15.20 (under a slot move the reading is transported by precomposition with the inverse automorphism;
each block density is the marginal of the actual whole density taken by the neutral units).

Every letter passes the uncut physical reading of a diagram whose further generators it passes, the structural maps
passing by the laws of the whole lifts and the passed maps being closed under composition, tensor products and adjoints
(`WholeLifts.letterPasses_phys`). So the uncut reading of a diagram of the reading generators is a neutral map passed by
every letter, and the inverse transport along a path from `e` to `k` carries its composite with a state neutral at `e`,
cut at `e`, to its composite with the transported state, cut at `k` (`WholeLifts.transportPathInv_phys`). In particular
this holds for the marginal diagrams, a tensor product of identities and positive letter traces
(`WholeLifts.transportPathInv_maskDR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- A letter passing a map passes its cut by the unit. -/
theorem letterPasses_ocut_unit {c : Fin R.letters} {V V' : List W.T} {f : R.OMap (W.wword V) (W.wword V')}
    (h : W.LetterPasses c f) : W.LetterPasses c (ocut R R.unit f) := by
  rw [ocut_unit laws]
  exact h

/-- **Every letter passes the uncut reading of a diagram** whose further generators it passes (Lemma 15.17): the
range projections, the products, the units and the crossings of the whole types pass every letter, and the passed maps
are closed under composition, tensor products and adjoints. -/
theorem letterPasses_phys (hW : W.Laws) {G : W.Gens} (hG : G.Laws) (c : Fin R.letters)
    (hgen : ∀ k, W.LetterPasses c (G.val k)) :
    ∀ {U V : List (Fin G.pieces)} (d : Diag G U V), W.LetterPasses c (d.phys R.unit)
  | _, _, .id _ => letterPasses_ocut_unit (letterPasses_projWord hW c _)
  | _, _, .mul a => letterPasses_ocut_unit (letterPasses_mul hW c (G.ty a))
  | _, _, .unit a => letterPasses_ocut_unit (letterPasses_unit hW c (G.ty a))
  | _, _, .symm a a' => letterPasses_ocut_unit (letterPasses_cross hW c (G.ty a) (G.ty a'))
  | _, _, .gen k => letterPasses_ocut_unit (hgen k)
  | _, _, .comp g f =>
    letterPasses_ocomp c (obimod_phys hW hG (R.isCentral_unit laws) f) (obimod_phys hW hG (R.isCentral_unit laws) g)
      (letterPasses_phys hW hG c hgen f) (letterPasses_phys hW hG c hgen g)
  | _, _, .tensor f g =>
    letterPasses_of_heq (List.map_append ..).symm (List.map_append ..).symm
      ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
      (letterPasses_otensor hW c (obimod_phys hW hG (R.isCentral_unit laws) f)
        (obimod_phys hW hG (R.isCentral_unit laws) g) (letterPasses_phys hW hG c hgen f)
        (letterPasses_phys hW hG c hgen g))
  | _, _, .adj f =>
    letterPasses_oadj hW c (obimod_phys hW hG (R.isCentral_unit laws) f)
      (phys_proj hW hG (R.isCentral_unit laws) f).2 (phys_proj hW hG (R.isCentral_unit laws) f).1
      (letterPasses_phys hW hG c hgen f)

section Transport

variable {V : VerShared R laws} {proj : R.LetterProjections V.base} {pass : R.Passages V.base}
  {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **The inverse transport commutes with the diagrams of the reading generators** (Lemma 15.17 and
Theorem 15.20): along
a path from `e` to `k`, the inverse transport of the composite of the reading of a diagram cut at `e` with a state
neutral at `e` is the composite of its reading cut at `k` with the transported state. The uncut reading is a neutral
map passed by every letter (`neutralMap_phys`, `letterPasses_phys`), so `transportPathInv_ocomp_of_passes` applies,
and the cuts at `e` and `k` act trivially on the states neutral there. -/
theorem transportPathInv_phys (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd) (snake : R.Snake)
    (hT : AtomTransport V Ch) {Lp : List (Fin V.pieces)} {e k : W.Atom} (hek : W.trm rd e Lp = some k)
    {sp : Fin V.pieces → ℕ} {par : Fin V.pieces → ℕ → ZMod 2} {U X : List (Fin V.pieces)}
    (d : Diag (readingGens Ch.ty sp par) U X) {x : R.OMap [] (W.wword (U.map Ch.ty))}
    (hx : W.NeutralAt e (U := []) x)
    (hrb : ∀ a, R.OBimod laws (rd a) := by exact V.obimod_reader)
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a := by exact V.reader_idem)
    (hra : ∀ a, oadj laws (rd a) = rd a := by exact V.oadj_reader) :
    W.transportPathInv Ch Lp (U := []) (ocomp laws (d.phys e.1) x) =
      ocomp laws (d.phys k.1) (W.transportPathInv Ch Lp (U := []) x) := by
  have hg : W.NeutralMap (d.phys R.unit) := neutralMap_phys hW readingGens_laws (W.scalar_unit hW) d
  have pg : ∀ c, W.LetterPasses c (d.phys R.unit) := fun c => letterPasses_phys hW readingGens_laws c (·.elim) d
  have hy : W.NeutralAt k (U := []) (W.transportPathInv Ch Lp (U := []) x) :=
    ⟨hT.neutral_inv hek hx, (transportPathInv_ocut (Ch := Ch) (U := []) hW hrb Lp hek x hx.1.1).symm.trans
      (congrArg (W.transportPathInv Ch Lp) hx.2)⟩
  have ee : ocomp laws (d.phys e.1) x = ocomp laws (d.phys R.unit) x := by
    rw [phys_cut hW readingGens_laws e.2.1 e.2.2.2.1 e.2.2.1 d]
    exact (ocut_ocomp laws e.1 _ x).symm.trans ((ocomp_ocut_right laws e.2.1.1 _ x hg.1.1 hg.1.2.1).symm.trans
      (congrArg (ocomp laws (d.phys R.unit)) hx.2))
  have ek : ocomp laws (d.phys k.1) (W.transportPathInv Ch Lp (U := []) x) =
      ocomp laws (d.phys R.unit) (W.transportPathInv Ch Lp (U := []) x) := by
    rw [phys_cut hW readingGens_laws k.2.1 k.2.2.2.1 k.2.2.1 d]
    exact (ocut_ocomp laws k.1 _ _).symm.trans ((ocomp_ocut_right laws k.2.1.1 _ _ hg.1.1 hg.1.2.1).symm.trans
      (congrArg (ocomp laws (d.phys R.unit)) hy.2))
  exact (congrArg (W.transportPathInv Ch Lp (U := [])) ee).trans
    ((transportPathInv_ocomp_of_passes hW hC hR snake hT hek hg pg hx hrb hri hra).trans ek.symm)

/-- **The inverse transport commutes with the marginal diagrams** (Section 15): along a path from `e` to `k`, the
inverse transport of the marginal at a mask, cut at `e`, of a state neutral at `e` is the marginal, cut at `k`, of the
transported state. -/
theorem transportPathInv_maskDR (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd) (snake : R.Snake)
    (hT : AtomTransport V Ch) {Lp : List (Fin V.pieces)} {e k : W.Atom} (hek : W.trm rd e Lp = some k)
    (U : List (Fin V.pieces)) (m : List Bool) {z : R.OMap [] (W.wword (U.map Ch.ty))}
    (hz : W.NeutralAt e (U := []) z)
    (hrb : ∀ a, R.OBimod laws (rd a) := by exact V.obimod_reader)
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a := by exact V.reader_idem)
    (hra : ∀ a, oadj laws (rd a) = rd a := by exact V.oadj_reader) :
    W.transportPathInv Ch Lp (U := []) (ocomp laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U m).phys e.1) z) =
      ocomp laws ((Diag.maskDR (V.gensWith proj pass) Ch.ty U m).phys k.1) (W.transportPathInv Ch Lp (U := []) z) :=
  transportPathInv_phys hW hC hR snake hT hek _ hz hrb hri hra

end Transport

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
