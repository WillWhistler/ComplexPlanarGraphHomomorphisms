module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransport
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeSyntax
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsFinite
public import SymPlGH.Evaluation.Odd.Record.MiddleCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages of the lifts of grade zero at the pieces (Section 15, Part D)

Two equations of the pieces part of the proof of Section 15, in the formalisation's terms.

The lifts of the objects of grade zero are the whole types `W.T` of a family of whole lifts (`WholeLifts`); the
passage of the lift of `s` through a letter `c` is `W.pass s c`, its passage through a physical word `w` is the cabled
`W.passPhys s w`, and the passage of two lifts is the crossing `W.cross`. A piece `a` is a letter `base a` with its
projection, the reader `rd a`; the algebra of the piece is the whole type `Ch.ty a`, and its action on the piece is
`Ch.act a : A_a Y → Y` (the chart of the piece unbent by the cap of the letter). A whole type passes a map between
physical words (`WholeLifts.PassesMap`) when its passages through the source and the target intertwine the map.

* Equation (15.actpass): the passage of every lift through a piece commutes with the action of the algebra of the
  piece, `R_{X,Y} (1 ⊗ act_Y) = (act_Y ⊗ 1)(1 ⊗ R_{X,Y})(c_{X,A} ⊗ 1)`, for the passage through the letter
  (`piece_actPass`) and for the passage restricted to the piece by its reader (`piece_actPass_reader`). In particular
  every lift passes the caps of the pieces (`passes_pieceCap`, `piece_capPass`).
* Equation (15.arcpass): a system of labelled arcs (`ArcSystem`) is built from the cups of the letters, placed side by
  side or one inserted into another at a junction, the projections of the pieces and their mates applied at the ends,
  and cuts by scalars (the central elements acting alike on both sides of every lift: the realisable central
  projections and the cuts); one arc between a piece and its dual (`labelledArc`) is one
  (`arcSystem_labelledArc`). Every lift passes every arc system unchanged, `R (1 ⊗ C) = C ⊗ 1`
  (`arcSystem_pass`), and its adjoint, `(C^* ⊗ 1) R = 1 ⊗ C^*` (`arcSystem_pass_adj`), by induction on the system
  (`arcSystem_passes`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddWeight

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.RecordDatum
open SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- The composite of two maps cast along equalities of their words is the cast of their composite. -/
theorem ocomp_ocast_ocast_words {u v w u' v' w' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (hw : w = w')
    (g : R.OMap v w) (f : R.OMap u v) :
    ocomp laws (ocast R hv hw g) (ocast R hu hv f) = ocast R hu hw (ocomp laws g f) := by
  subst hu hv hw
  rfl

/-! ### Equation (15.actpass): the passages commute with the action on a piece -/

section ActPass

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
  (hW : W.Laws) (hC : Ch.Laws)
include hW hC

/-- **Equation (15.actpass)** for the passage through the letter of a piece: for a lift `s` of an object of grade
zero, its passage through the piece after the action of the algebra of the piece is the action after the lift has
crossed the algebra and passed the piece, `R_{X,Y} (1 ⊗ act_Y) = (act_Y ⊗ 1)(1 ⊗ R_{X,Y})(c_{X,A} ⊗ 1)`. -/
theorem piece_actPass (s : W.T) (a : Fin p) :
    ocomp laws (W.pass s (base a)) (otensor laws (oid laws (W.word s)) (Ch.act a)) =
      ocomp laws (otensor laws (Ch.act a) (oid laws (W.word s)))
        (ocomp laws (ocast R rfl (List.append_assoc _ _ _).symm
            (otensor laws (oid laws (W.word (Ch.ty a))) (W.pass s (base a))))
          (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
            (otensor laws (W.cross s (Ch.ty a)) (oid laws [base a])))) := by
  have hact := LocalCharts.obimod_act hC a
  have hP := hW.obimod_proj s
  have hPt := hW.obimod_proj (Ch.ty a)
  have key := LocalCharts.pass_act_cross hW hC s a
  rw [ocomp_assoc laws (otensor laws (Ch.act a) (oid laws (W.word s))), ← key]
  simp only [← ocomp_assoc]
  rw [ocomp_ocast_ocast_words,
    ← WholeLifts.otensor_ocomp_oid _ _ _ (hW.obimod_cross _ _), hW.cross_inv]
  -- the projections of the two types are absorbed
  have e1 : HEq (ocast R (List.append_assoc (W.word s) (W.word (Ch.ty a)) [base a])
        (List.append_assoc (W.word s) (W.word (Ch.ty a)) [base a])
        (otensor laws (otensor laws (W.proj s) (W.proj (Ch.ty a))) (oid laws [base a])))
      (otensor laws (W.proj s) (otensor laws (W.proj (Ch.ty a)) (oid laws [base a]))) :=
    (heq_ocast _ _ _).trans (RecordDatum.heq_otensor_assoc _ _ _)
  apply eq_of_heq
  refine HEq.symm ((heq_ocomp rfl rfl rfl HEq.rfl (heq_ocomp rfl rfl rfl HEq.rfl e1)).trans ?_)
  rw [otensor_ocomp_obimod laws _ _ _ _ hP hact, ocomp_oid_left laws _ hP.1, LocalCharts.act_proj hW hC a]
  have e2 : otensor laws (W.proj s) (Ch.act a) =
      ocomp laws (otensor laws (W.proj s) (oid laws [base a])) (otensor laws (oid laws (W.word s)) (Ch.act a)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hact.1]
  rw [e2, ocomp_assoc, hW.pass_proj]

/-- **Equation (15.actpass)** for the passage restricted to the piece: the passage of the lift through the letter
followed by the projection of the piece (its reader) commutes with the action of the algebra of the piece, the lift
crossing the algebra first. -/
theorem piece_actPass_reader (snake : R.Snake) (hrd : ∀ a, R.OBimod laws (rd a)) (s : W.T) (a : Fin p) :
    ocomp laws (ocomp laws (otensor laws (rd a) (oid laws (W.word s))) (W.pass s (base a)))
        (otensor laws (oid laws (W.word s)) (Ch.act a)) =
      ocomp laws (otensor laws (Ch.act a) (oid laws (W.word s)))
        (ocomp laws (ocast R rfl (List.append_assoc _ _ _).symm
            (otensor laws (oid laws (W.word (Ch.ty a)))
              (ocomp laws (otensor laws (rd a) (oid laws (W.word s))) (W.pass s (base a)))))
          (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
            (otensor laws (W.cross s (Ch.ty a)) (oid laws [base a])))) := by
  have hact := LocalCharts.obimod_act hC a
  have hpass := hW.obimod_pass s (base a)
  have hr1 : R.OBimod laws (otensor laws (rd a) (oid laws (W.word s))) := obimod_otensor (hrd a) (obimod_oid laws _)
  have hR : ocast R rfl (List.append_assoc _ _ _).symm (otensor laws (oid laws (W.word (Ch.ty a)))
        (ocomp laws (otensor laws (rd a) (oid laws (W.word s))) (W.pass s (base a)))) =
      ocomp laws (ocast R (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
          (otensor laws (oid laws (W.word (Ch.ty a))) (otensor laws (rd a) (oid laws (W.word s)))))
        (ocast R rfl (List.append_assoc _ _ _).symm
          (otensor laws (oid laws (W.word (Ch.ty a))) (W.pass s (base a)))) := by
    rw [WholeLifts.otensor_oid_ocomp _ _ _ hr1, ocomp_ocast_ocast_words]
  have eA : ocomp laws (otensor laws (Ch.act a) (oid laws (W.word s)))
      (ocast R (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
        (otensor laws (oid laws (W.word (Ch.ty a))) (otensor laws (rd a) (oid laws (W.word s))))) =
      otensor laws (Ch.act a) (oid laws (W.word s)) := by
    have e1 : HEq (ocast R (List.append_assoc (W.word (Ch.ty a)) [base a] (W.word s)).symm
          (List.append_assoc (W.word (Ch.ty a)) [base a] (W.word s)).symm
          (otensor laws (oid laws (W.word (Ch.ty a))) (otensor laws (rd a) (oid laws (W.word s)))))
        (otensor laws (otensor laws (oid laws (W.word (Ch.ty a))) (rd a)) (oid laws (W.word s))) :=
      (heq_ocast _ _ _).trans (RecordDatum.heq_otensor_assoc _ _ _).symm
    have e2 : ocomp laws (otensor laws (Ch.act a) (oid laws (W.word s)))
        (otensor laws (otensor laws (oid laws (W.word (Ch.ty a))) (rd a)) (oid laws (W.word s))) =
        otensor laws (Ch.act a) (oid laws (W.word s)) := by
      rw [← WholeLifts.otensor_ocomp_oid _ _ _ (obimod_otensor (obimod_oid laws _) (hrd a)),
        LocalCharts.act_reader hW hC snake hrd a]
    exact eq_of_heq ((heq_ocomp rfl rfl rfl HEq.rfl e1).trans (heq_of_eq e2))
  rw [hR, ← ocomp_assoc laws (otensor laws (rd a) (oid laws (W.word s))), piece_actPass hW hC s a]
  simp only [← ocomp_assoc]
  rw [ocomp_assoc laws (otensor laws (rd a) (oid laws (W.word s))), ← WholeLifts.otensor_ocomp_oid _ _ _ hact,
    LocalCharts.reader_act hW hC snake hrd a]
  conv_rhs => rw [ocomp_assoc laws (otensor laws (Ch.act a) (oid laws (W.word s))), eA]

end ActPass


/-! ### Maps out of and into the empty word -/

section EmptyWord

variable (hW : W.Laws)
include hW

/-- **A passed map out of the empty word is passed unchanged**: `R_{s,w} (1 ⊗ C) = C ⊗ 1` on the lift of `s`, the
identity of the lift being its range projection. -/
theorem pass_of_passes_source_nil {s : W.T} {w : List (Fin R.letters)} {C : R.OMap [] w} (pC : W.PassesMap s C) :
    ocomp laws (W.passPhys s w) (otensor laws (W.proj s) C) =
      ocast R (List.append_nil _).symm rfl (otensor laws C (W.proj s)) := by
  have hP := hW.obimod_proj s
  unfold PassesMap at pC
  rw [pC]
  apply eq_of_heq
  refine (heq_ocomp (List.append_nil _) rfl rfl HEq.rfl (W.heq_passPhys_nil s)).trans ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  have e : ocomp laws (otensor laws C (W.proj s)) (otensor laws (oid laws []) (W.proj s)) =
      otensor laws C (W.proj s) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hP, ocomp_oid_right, hW.proj_idem]
  exact (heq_ocomp rfl rfl rfl HEq.rfl (heq_of_eq (oid_nil_otensor laws _ hP.1)).symm).trans (heq_of_eq e)

/-- **A passed map into the empty word is passed unchanged**: `(g ⊗ 1) R_{s,w} = 1 ⊗ g` on the lift of `s`. -/
theorem pass_of_passes_target_nil {s : W.T} {w : List (Fin R.letters)} {g : R.OMap w []} (hg : R.OBimod laws g)
    (pg : W.PassesMap s g) :
    ocomp laws (otensor laws g (W.proj s)) (W.passPhys s w) =
      ocast R rfl (List.append_nil _) (otensor laws (W.proj s) g) := by
  have hP := hW.obimod_proj s
  unfold PassesMap at pg
  rw [← pg]
  apply eq_of_heq
  have e : ocomp laws (otensor laws (W.proj s) (oid laws [])) (otensor laws (W.proj s) g) =
      otensor laws (W.proj s) g := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hP (obimod_oid laws _), ocomp_oid_left laws _ hg.1, hW.proj_idem]
  refine (heq_ocomp rfl (List.append_nil _) rfl (W.heq_passPhys_nil s)
    (heq_ocast rfl (List.append_nil _) (otensor laws (W.proj s) g)).symm).trans ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  exact (heq_ocomp rfl (List.append_nil _).symm (List.append_nil _).symm (heq_proj_oid_nil hW s).symm
    (heq_ocast _ _ _)).trans (heq_of_eq e)

/-- **A scalar cut of a passed map is passed**: a central element acting alike on both sides of every whole type
commutes with the passages. -/
theorem passes_ocut_scalar {z : R.Reg → L.K} (hz : W.Scalar z) {s : W.T} {w w' : List (Fin R.letters)}
    {g : R.OMap w w'} (hg : R.OBimod laws g) (pg : W.PassesMap s g) : W.PassesMap s (ocut R z g) := by
  unfold PassesMap at *
  have hp := obimod_passPhys hW s w'
  rw [← otensor_rcut_left laws hz.1 _ _ hg.1, ← hz.2 s, otensor_ocut_left laws hz.1,
    ocomp_ocut_right laws hz.1 _ _ hp.1 hp.2.1, pg, ocut_ocomp, otensor_ocut_left laws hz.1]

end EmptyWord

/-! ### The caps of the pieces -/

section Caps

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  (hW : W.Laws) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a))
include hW hR hrd

/-- **Every lift passes the cap of a piece**, the cap of its letter after its projection. -/
theorem passes_pieceCap (s : W.T) (a : Fin p) : W.PassesMap s (pieceCap laws rd a) :=
  passes_ocomp hW (obimod_ocap laws _) (obimod_otensor (obimod_oid laws _) (hrd a)) (passes_ocap hW s _)
    (passes_otensor hW (obimod_oid laws _) (hrd a) (passes_oid hW s _) (passes_reader hW hR s a))

/-- **The lift passes the caps of the pieces**: `(ev_Y ⊗ 1)(1 ⊗ R_{X,Y})(R_{X,Y^v} ⊗ 1) = 1 ⊗ ev_Y`, the passage
through the dual letter and the letter of the piece being cabled. -/
theorem piece_capPass (s : W.T) (a : Fin p) :
    ocomp laws (otensor laws (pieceCap laws rd a) (W.proj s)) (W.passPhys s [R.dual (base a), base a]) =
      ocast R rfl (List.append_nil _) (otensor laws (W.proj s) (pieceCap laws rd a)) :=
  pass_of_passes_target_nil hW (obimod_ocomp (obimod_ocap laws _) (obimod_otensor (obimod_oid laws _) (hrd a)))
    (passes_pieceCap hW hR hrd s a)

end Caps

/-! ### Equation (15.arcpass): the transparency of the labelled arcs -/

section Arcs

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The systems of labelled arcs**: built from the cup of a letter (one arc, the cup of a leg); two systems side by
side; a system inserted at the junction between the two ends of another (an arc enclosing a system, the inner system
inserted between its two ends); the projection of a piece or its mate applied at one end; and the cut by a scalar of
the lifts (a realisable central projection or a cut). -/
inductive ArcSystem (W : R.WholeLifts laws) (rd : R.PieceReaders base) : ∀ {w : List (Fin R.letters)},
    R.OMap [] w → Prop
  | cup (c : Fin R.letters) : ArcSystem W rd (ocup laws c)
  | side {w w' : List (Fin R.letters)} {f : R.OMap [] w} {g : R.OMap [] w'} :
      ArcSystem W rd f → ArcSystem W rd g → ArcSystem W rd (otensor laws f g)
  | enclose {u v m : List (Fin R.letters)} {f : R.OMap [] (u ++ v)} {g : R.OMap [] m} :
      ArcSystem W rd f → ArcSystem W rd g →
        ArcSystem W rd (ocomp laws (otensor laws (oid laws u) (otensor laws g (oid laws v))) f)
  | reader {u v : List (Fin R.letters)} (a : Fin p) {f : R.OMap [] (u ++ ([base a] ++ v))} :
      ArcSystem W rd f → ArcSystem W rd (ocomp laws (otensor laws (oid laws u) (otensor laws (rd a) (oid laws v))) f)
  | mate {u v : List (Fin R.letters)} (a : Fin p) {f : R.OMap [] (u ++ ([R.dual (base a)] ++ v))} :
      ArcSystem W rd f → ArcSystem W rd (ocomp laws (otensor laws (oid laws u)
        (otensor laws (mateLetter laws (base a) (rd a)) (oid laws v))) f)
  | cut {w : List (Fin R.letters)} {f : R.OMap [] w} {k : R.Reg → L.K} :
      W.Scalar k → ArcSystem W rd f → ArcSystem W rd (ocut R k f)

variable (laws) in
/-- **One labelled arc** between a piece and its dual: the cup of the letter of the piece, the projection of the piece
at its first end and the mate of the projection at its second end, cut by `k`. -/
def labelledArc (rd : R.PieceReaders base) (k : R.Reg → L.K) (a : Fin p) :
    R.OMap [] ([base a] ++ ([R.dual (base a)] ++ [])) :=
  ocut R k (ocomp laws (otensor laws (oid laws [base a]) (otensor laws (mateLetter laws (base a) (rd a)) (oid laws [])))
    (ocomp laws (otensor laws (u := []) (v := []) (u' := [base a] ++ [R.dual (base a)])
        (v' := [base a] ++ [R.dual (base a)]) (oid laws []) (otensor laws (rd a) (oid laws [R.dual (base a)])))
      (ocup laws (base a))))

/-- **One labelled arc cut by a scalar is a system of labelled arcs.** -/
theorem arcSystem_labelledArc {rd : R.PieceReaders base} (a : Fin p) {k : R.Reg → L.K} (hk : W.Scalar k) :
    ArcSystem W rd (labelledArc laws rd k a) :=
  .cut hk (.mate (u := [base a]) (v := []) a (.reader (u := []) (v := [R.dual (base a)]) a (.cup (base a))))

variable {rd : R.PieceReaders base} (hW : W.Laws) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a))
include hW hR hrd

/-- **Every lift passes the mate of the projection of a piece.** -/
theorem passes_mateReader (s : W.T) (a : Fin p) : W.PassesMap s (mateLetter laws (base a) (rd a)) := by
  have e : W.passPhys s [R.dual (base a)] = W.pass s (R.dual (base a)) :=
    eq_of_heq (heq_passPhys_single hW s (R.dual (base a)))
  unfold PassesMap
  rw [e]
  exact hR.pass_mateReader s a

/-- **A system of labelled arcs is a bimodule map passed by every lift.** -/
theorem arcSystem_passes {w : List (Fin R.letters)} {C : R.OMap [] w} (hC : ArcSystem W rd C) :
    R.OBimod laws C ∧ ∀ s, W.PassesMap s C := by
  induction hC with
  | cup c => exact ⟨obimod_ocup laws c, fun s => passes_ocup hW s c⟩
  | side _ _ ihf ihg =>
    exact ⟨obimod_otensor ihf.1 ihg.1, fun s => passes_otensor hW ihf.1 ihg.1 (ihf.2 s) (ihg.2 s)⟩
  | @enclose u v m f g _ _ ihf ihg =>
    have hI := obimod_otensor (obimod_oid laws u) (obimod_otensor ihg.1 (obimod_oid laws v))
    exact ⟨obimod_ocomp hI ihf.1, fun s => passes_ocomp hW hI ihf.1
      (passes_otensor hW (obimod_oid laws _) (obimod_otensor ihg.1 (obimod_oid laws _)) (passes_oid hW s _)
        (passes_otensor hW ihg.1 (obimod_oid laws _) (ihg.2 s) (passes_oid hW s _))) (ihf.2 s)⟩
  | @reader u v a f _ ihf =>
    have hI := obimod_otensor (obimod_oid laws u) (obimod_otensor (hrd a) (obimod_oid laws v))
    exact ⟨obimod_ocomp hI ihf.1, fun s => passes_ocomp hW hI ihf.1
      (passes_otensor hW (obimod_oid laws _) (obimod_otensor (hrd a) (obimod_oid laws _)) (passes_oid hW s _)
        (passes_otensor hW (hrd a) (obimod_oid laws _) (passes_reader hW hR s a) (passes_oid hW s _))) (ihf.2 s)⟩
  | @mate u v a f _ ihf =>
    have hm := obimod_mateLetter (hrd a)
    have hI := obimod_otensor (obimod_oid laws u) (obimod_otensor hm (obimod_oid laws v))
    exact ⟨obimod_ocomp hI ihf.1, fun s => passes_ocomp hW hI ihf.1
      (passes_otensor hW (obimod_oid laws _) (obimod_otensor hm (obimod_oid laws _)) (passes_oid hW s _)
        (passes_otensor hW hm (obimod_oid laws _) (passes_mateReader hW hR hrd s a) (passes_oid hW s _)))
      (ihf.2 s)⟩
  | cut hk _ ihf =>
    exact ⟨obimod_ocut hk.1 ihf.1, fun s => passes_ocut_scalar hW hk ihf.1 (ihf.2 s)⟩

/-- **Equation (15.arcpass)**: the lift of every object of grade zero passes a system of labelled arcs unchanged,
`R_{X,T_I} (1 ⊗ C) = C ⊗ 1`. -/
theorem arcSystem_pass {w : List (Fin R.letters)} {C : R.OMap [] w} (hC : ArcSystem W rd C) (s : W.T) :
    ocomp laws (W.passPhys s w) (otensor laws (W.proj s) C) =
      ocast R (List.append_nil _).symm rfl (otensor laws C (W.proj s)) :=
  pass_of_passes_source_nil hW ((arcSystem_passes hW hR hrd hC).2 s)

/-- **Equation (15.arcpass), the adjoint form**: `(C^* ⊗ 1) R_{X,T_I} = 1 ⊗ C^*`. -/
theorem arcSystem_pass_adj {w : List (Fin R.letters)} {C : R.OMap [] w} (hC : ArcSystem W rd C) (s : W.T) :
    ocomp laws (otensor laws (oadj laws C) (W.proj s)) (W.passPhys s w) =
      ocast R rfl (List.append_nil _) (otensor laws (W.proj s) (oadj laws C)) :=
  have h := arcSystem_passes hW hR hrd hC
  pass_of_passes_target_nil hW (obimod_oadj laws h.1) (passes_oadj hW h.1 (h.2 s))

end Arcs

end SymPlGH.Paper.OddWeight
