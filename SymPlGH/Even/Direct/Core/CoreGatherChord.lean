module

public import SymPlGH.Even.Direct.Core.CoreGatherOwner
public import SymPlGH.Even.Direct.Tag3.Tag3Core

/-!
# The gather of the interior of a chord as a program

Theorem 14.10 and Lemmas 14.11 and 14.23: after the clearing
of a white bigon, the gather fuses the interior of the chord read off the cleared drawing
(`ReplayTable.FoldedExtraction.chordGatherPre`): one disk on both inner sides when they are joined through the interior,
otherwise the part on `w`, then, on the data after its gather, the part on `u`. Each fusion needs its disk to be one
the fusion takes (`FuseTakes`: the drawing is well formed, the disk is part of its nodes, of nodes the fusion takes,
reading its internal ribbons and its boundary, whose ribbons are named in the drawing and carry old words based at the
source one); `GatherFuses` asks it of the fusions of the gather.

On a state the gather is a function of the state, the inner sides and the interior (`chordGatherL`), and with the
interior and its internal ribbons read off the drawing (`gatherPreL`) a program (`gatherPreProgram`, `gatherPreProgram_run`). When
the fusions of the gather take their disks, it writes data with the drawing data of the gather, the step after it,
the gathered owners, its born wires, its events and a ledger of its scale (`chordGatherL_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

/-- Clearing data have the same core as themselves. -/
theorem ClearData.SameCore.refl (D : ClearData) : D.SameCore D := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Having the same core is symmetric. -/
theorem ClearData.SameCore.symm {D D' : ClearData} (h : D.SameCore D') : D'.SameCore D :=
  ⟨h.m.symm, h.hostIn.symm, h.legs.symm, h.root.symm, h.stem.symm, h.fringe.symm⟩

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The fusion takes the disk `O` of the drawing `m`**, with internal ribbons `IO` and boundary ports `Bd`: the
drawing is well formed, the disk is part of its nodes, of nodes the fusion takes, its ports lie on its internal ribbons
and its boundary, which are ribbons of the drawing carrying old words based at the source one. -/
structure FuseTakes (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) : Prop where
  wf : m.WellFormed
  nodes : ∃ Z : List MacroVertex, m.2.2.Perm (O ++ Z)
  kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v
  port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst
  in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst
  oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m e)

/-- **The fusions of the gather of the interior of a chord take their disks**: the one disk on both inner sides, or
the part on `w` and, on the data after its gather beside the others `rest`, the part on `u`. -/
def GatherFuses (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex) (IO : List ℕ) : Prop :=
  if NamesLinked O u w then X.FuseTakes D.m O IO [(u, false), (w, true)]
  else X.FuseTakes D.m (unlinkedPart O u) (unlinkedNames IO O u) [(w, true)] ∧
    X.FuseTakes (X.ownerGatherD M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u)
      [(w, true)]).1.m (linkedPart O u) (linkedNames IO O u) [(u, false)]

end ReplayTable.FoldedExtraction

namespace CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB RB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run)

section Chord

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (tab : FuseTables) {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- **The output of the gather of a chord**: the state, the step after it, the gathered owners, the born wires, the
events and a ledger of its scale. -/
abbrev GChordOut (G : Type) [CommGroup G] (k : ℕ) :=
  CS × (ℕ × (List MacroVertex × (List (ℕ × Word) × (List WiringEvent × ScalarLedger G k))))

/-- The encoding of the output of the gather of a chord. -/
abbrev gChordOutB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (GChordOut G k) :=
  prodBitEncoding cSB (prodBitEncoding NB (prodBitEncoding VsB (prodBitEncoding bornB
    (prodBitEncoding (listBitEncoding wiringEventBits) (scalarLedgerBits G k)))))

/-- **The gather of the interior `O` of a chord on a state** (`ReplayTable.FoldedExtraction.chordGatherPre`): the
gather of one owner on both inner sides when they are joined through `O`, otherwise of the part on `w` at the step `8`,
then of the part on `u` on the state after it. -/
def chordGatherL (m : Macro) (t : DataTab) (Q : ℕ) (sQ : Bool) (nQ b u w : ℕ) (O : List MacroVertex)
    (IO : List ℕ) : GChordOut G k :=
  if NamesLinked O u w then
    ((ownGatherL T tab lt m t Q sQ nQ b 8 O IO [(u, false), (w, true)]).1,
      (ownGatherL T tab lt m t Q sQ nQ b 8 O IO [(u, false), (w, true)]).2.1,
      [(ownGatherL T tab lt m t Q sQ nQ b 8 O IO [(u, false), (w, true)]).2.2.1],
      (ownGatherL T tab lt m t Q sQ nQ b 8 O IO [(u, false), (w, true)]).2.2.2.1,
      (ownGatherL T tab lt m t Q sQ nQ b 8 O IO [(u, false), (w, true)]).2.2.2.2.1,
      (ownGatherL T tab lt m t Q sQ nQ b 8 O IO [(u, false), (w, true)]).2.2.2.2.2)
  else
    let gw := ownGatherL T tab lt m t Q sQ nQ b 8 (unlinkedPart O u) (unlinkedNames IO O u) [(w, true)]
    let gu := ownGatherL T tab lt gw.1.1 gw.1.2 Q sQ nQ b gw.2.1 (linkedPart O u) (linkedNames IO O u) [(u, false)]
    (gu.1, gu.2.1, [gw.2.2.1, gu.2.2.1], gw.2.2.2.1 ++ gu.2.2.2.1, gw.2.2.2.2.1 ++ gu.2.2.2.2.1,
      gw.2.2.2.2.2 * gu.2.2.2.2.2)

/-- **The gather of a white bigon before the bundling, on a cleared state** (`ReplayTable.tag3GatherPre`): the gather
of the interior read off the drawing, the nodes that are not physical joined to the inner sides `u`, the slot `4` of
the step `5`, and `w`. -/
def gatherPreL (m : Macro) (t : DataTab) (Q : ℕ) (sQ : Bool) (nQ b w : ℕ) : GChordOut G k :=
  chordGatherL T tab lt m t Q sQ nQ b (sweepName b 5 4) w
    (bigonInterior (T.nonPhys m.2.2) (sweepName b 5 4) w)
    (bigonIO (bigonInterior (T.nonPhys m.2.2) (sweepName b 5 4) w) (sweepName b 5 4) w)

/-- **The input of the gather of a chord**: the state, the dart `Q`, the base and the inner side `w`. -/
abbrev GChordIn := CS × (QCtx × (ℕ × ℕ))

/-- The encoding of the input of the gather of a chord. -/
abbrev gChordInB : BitEncoding GChordIn := prodBitEncoding cSB (prodBitEncoding qCB (prodBitEncoding NB NB))

section Fields

variable {I : Type} {eI : BitEncoding I} (x : Program I GChordIn eI gChordInB)

/-- The state. -/
def gcSt : Program I CS eI cSB := (projectFirst cSB _).comp x
/-- The dart `Q` with its shore and name. -/
def gcQ : Program I QCtx eI qCB := (projectFirst qCB _).comp ((projectSecond cSB _).comp x)
/-- The base. -/
def gcB : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectSecond qCB _).comp ((projectSecond cSB _).comp x))
/-- The inner side `w`. -/
def gcW : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectSecond qCB _).comp ((projectSecond cSB _).comp x))

/-- Running the program `gcSt x` on `i` returns `(x.run i).1`. -/
@[simp] theorem gcSt_run (i : I) : (gcSt x).run i = (x.run i).1 := rfl
/-- Running the program `gcQ x` on `i` returns `(x.run i).2.1`. -/
@[simp] theorem gcQ_run (i : I) : (gcQ x).run i = (x.run i).2.1 := rfl
/-- Running the program `gcB x` on `i` returns `(x.run i).2.2.1`. -/
@[simp] theorem gcB_run (i : I) : (gcB x).run i = (x.run i).2.2.1 := rfl
/-- Running the program `gcW x` on `i` returns `(x.run i).2.2.2`. -/
@[simp] theorem gcW_run (i : I) : (gcW x).run i = (x.run i).2.2.2 := rfl

end Fields

/-- **The gather of a white bigon before the bundling, as a program** (`gatherPreL`), for the labels `pl` of the
physical coupons. -/
def gatherPreProgram (C : CoreLabels) (pl : List ℕ) : Program GChordIn (GChordOut G k) gChordInB (gChordOutB G k) :=
  let x : Program GChordIn GChordIn gChordInB gChordInB := Program.identity gChordInB
  let st := gcSt x
  let q := gcQ x
  let b := gcB x
  let w := gcW x
  let u : Program GChordIn ℕ gChordInB NB := sweepNameProgram b (natProgram 5) (natProgram 4)
  let O : Program GChordIn (List MacroVertex) gChordInB VsB :=
    bigonInteriorProgram (nonPhysProgram pl (nodesP ((projectFirst MB dTB).comp st))) u w
  let IO : Program GChordIn (List ℕ) gChordInB nsB := bigonIOP O u w
  let g := (ownGatherProgram tab lt C).comp (st.fanout (q.fanout ((b.fanout (natProgram 8)).fanout (O.fanout (IO.fanout
    (consP (portP u false) (singleProgram (portP w true))))))))
  let one : Program GChordIn (GChordOut G k) gChordInB (gChordOutB G k) :=
    ((projectFirst _ _).comp g).fanout (((projectFirst _ _).comp ((projectSecond _ _).comp g)).fanout
      ((singleProgram ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp g)))).fanout
        ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp g)))))
  let gw := (ownGatherProgram tab lt C).comp (st.fanout (q.fanout ((b.fanout (natProgram 8)).fanout ((unlinkedPartProgram O u).fanout
    ((unlinkedNamesProgram IO O u).fanout (singleProgram (portP w true)))))))
  let gu := (ownGatherProgram tab lt C).comp (((projectFirst _ _).comp gw).fanout (q.fanout ((b.fanout
    ((projectFirst _ _).comp ((projectSecond _ _).comp gw))).fanout ((linkedPartProgram O u).fanout
      ((linkedNamesProgram IO O u).fanout (singleProgram (portP u false)))))))
  let ownerOf := fun (g' : Program GChordIn (GOwnOut G k) gChordInB (gOwnOutB G k)) =>
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp g'))
  let bornOf := fun (g' : Program GChordIn (GOwnOut G k) gChordInB (gOwnOutB G k)) =>
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp g')))
  let evOf := fun (g' : Program GChordIn (GOwnOut G k) gChordInB (gOwnOutB G k)) =>
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      ((projectSecond _ _).comp g'))))
  let ledOf := fun (g' : Program GChordIn (GOwnOut G k) gChordInB (gOwnOutB G k)) =>
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      ((projectSecond _ _).comp g'))))
  let two : Program GChordIn (GChordOut G k) gChordInB (gChordOutB G k) :=
    ((projectFirst _ _).comp gu).fanout (((projectFirst _ _).comp ((projectSecond _ _).comp gu)).fanout
      ((consP (ownerOf gw) (singleProgram (ownerOf gu))).fanout ((appP (bornOf gw) (bornOf gu)).fanout
        ((appP (evOf gw) (evOf gu)).fanout (ledMulProgram (ledOf gw) (ledOf gu))))))
  ifProgram (linkedProgram O u w) one two

/-- **The program of the gather of a white bigon before the bundling computes it.** -/
theorem gatherPreProgram_run (m : Macro) (t : DataTab) (Q : ℕ) (sQ : Bool) (nQ b w : ℕ) :
    (gatherPreProgram tab lt (ofTable T) (CompileProg.physList T)).run ((m, t), ((Q, sQ, nQ), (b, w))) =
      gatherPreL T tab lt m t Q sQ nQ b w := by
  unfold gatherPreProgram gatherPreL chordGatherL
  simp only [ifProgram_run, linkedProgram_run, Program.comp_run, Program.fanout_run, Program.identity_run, gcSt_run, gcQ_run,
    gcB_run, gcW_run, sweepNameProgram_run, natProgram_run, bigonInteriorProgram_run, nonPhysProgram_run, nodesP_run, projectFirst_run,
    projectSecond_run, bigonIOP_run, consP_run, portP_run, singleProgram_run, ownGatherProgram_run, unlinkedPartProgram_run,
    unlinkedNamesProgram_run, linkedPartProgram_run, linkedNamesProgram_run, appP_run, ledMulProgram_run]
  by_cases h : NamesLinked (bigonInterior (T.nonPhys m.2.2) (sweepName b 5 4) w) (sweepName b 5 4) w
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ## The gather of a chord is the gather -/

variable {T}

omit [Fintype (CommGroup.torsion G)] in
/-- **The gather of the interior of a chord on a state is the gather** (Section 14):
when its fusions take their disks, with tables and ledgers of the folded extraction, it writes data with the drawing
data of the gather on the data of the state, at the dart `Q` of the bigon; it gives the step after the gather, the
gathered owners, the born wires and the events; and the value of its ledger is the product of the scales of its
fusions. -/
theorem chordGatherL_spec (X : T.FoldedExtraction) (val : ScalarLedger G k →* K) (htab : tab.Correct T X)
    (hlt : lt.Correct X val) (M : LiveMap) (d : ℕ) (m : Macro) (t : DataTab) (b u w : ℕ) (O rest : List MacroVertex)
    (IO : List ℕ) (hF : X.GatherFuses M (toClear m t) d b u w O rest IO) :
    let r := chordGatherL T tab lt m t (M.bigonQ d) (M.shore (M.bigonQ d)) (M.name (M.bigonQ d)) b u w O IO
    (X.chordGatherPre M (toClear m t) d b u w O rest IO).1.SameCore (toClearS r.1) ∧
      r.2.1 = (X.chordGatherPre M (toClear m t) d b u w O rest IO).2.1 ∧
      r.2.2.1 = (X.chordGatherPre M (toClear m t) d b u w O rest IO).2.2 ∧
      r.2.2.2.1 = X.chordBorn M (toClear m t) d b u w O rest IO ∧
      r.2.2.2.2.1 = X.chordEvents M (toClear m t) d b u w O rest IO ∧
      val r.2.2.2.2.2 = (if NamesLinked O u w then (X.fusedNode m O IO [(u, false), (w, true)]).2.scale
        else (X.fusedNode m (unlinkedPart O u) (unlinkedNames IO O u) [(w, true)]).2.scale *
          (X.fusedNode (X.ownerGatherD M (toClear m t) d b 8 (unlinkedPart O u) (linkedPart O u ++ rest)
            (unlinkedNames IO O u) [(w, true)]).1.m (linkedPart O u) (linkedNames IO O u) [(u, false)]).2.scale) := by
  dsimp only
  unfold chordGatherL ReplayTable.FoldedExtraction.chordGatherPre ReplayTable.FoldedExtraction.chordBorn
    ReplayTable.FoldedExtraction.chordEvents
  unfold ReplayTable.FoldedExtraction.GatherFuses at hF
  by_cases h : NamesLinked O u w
  · simp only [h, ↓reduceIte] at hF ⊢
    obtain ⟨Z, hn⟩ := hF.nodes
    obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆⟩ := ownGatherL_spec tab lt X val htab hlt M d m t b 8 O rest IO
      [(u, false), (w, true)] hF.wf hn hF.kinds hF.port_in hF.in_names hF.oldBased
    exact ⟨s₁, s₂, by rw [s₃], s₄, s₅, s₆⟩
  · simp only [h, ↓reduceIte] at hF ⊢
    unfold ReplayTable.FoldedExtraction.chordGatherTwo ReplayTable.FoldedExtraction.chordBornTwo
      ReplayTable.FoldedExtraction.chordEventsTwo
    dsimp only
    obtain ⟨Fw, Fu⟩ := hF
    set Ou := linkedPart O u with hOu
    set Ow := unlinkedPart O u with hOw
    set IOu := linkedNames IO O u with hIOu
    set IOw := unlinkedNames IO O u with hIOw
    obtain ⟨Zw, hnw⟩ := Fw.nodes
    obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆⟩ := ownGatherL_spec tab lt X val htab hlt M d m t b 8 Ow (Ou ++ rest) IOw
      [(w, true)] Fw.wf hnw Fw.kinds Fw.port_in Fw.in_names Fw.oldBased
    set gw := ownGatherL T tab lt m t (M.bigonQ d) (M.shore (M.bigonQ d)) (M.name (M.bigonQ d)) b 8 Ow IOw
      [(w, true)] with hgw
    set Dw := (X.ownerGatherD M (toClear m t) d b 8 Ow (Ou ++ rest) IOw [(w, true)]).1 with hDw
    set restU := X.ownerRest (toClear m t) b 8 Ow (Ou ++ rest) rest IOw [(w, true)] with hrestU
    have hm : gw.1.1 = Dw.m := w₁.m.symm
    have Fu' : X.FuseTakes gw.1.1 Ou IOu [(u, false)] := by rw [hm]; exact Fu
    obtain ⟨Zu, hnu⟩ := Fu'.nodes
    obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆⟩ := ownGatherL_spec tab lt X val htab hlt M d gw.1.1 gw.1.2 b gw.2.1 Ou restU IOu
      [(u, false)] Fu'.wf hnu Fu'.kinds Fu'.port_in Fu'.in_names Fu'.oldBased
    have hD : Dw.SameCore (toClear gw.1.1 gw.1.2) := w₁
    obtain ⟨hU, kU⟩ := X.ownerGatherD_sameCore M hD d b gw.2.1 Ou restU restU IOu [(u, false)]
    rw [← w₂]
    refine ⟨hU.trans u₁, ?_, ?_, ?_, ?_, ?_⟩
    · rw [u₂, kU]
    · rw [w₃, u₃, X.ownerAfter_eq hD b gw.2.1 Ou restU restU IOu [(u, false)]]
    · rw [w₄, u₄, X.ownerBorn_eq hD b gw.2.1 Ou IOu [(u, false)]]
    · rw [w₅, u₅, X.ownerEvents_eq hD b gw.2.1 Ou IOu [(u, false)]]
    · rw [map_mul, w₆, u₆, hm]

end Chord

end CoreProg

end SymPlGH.Record.Direct
