module

public import SymPlGH.Even.Direct.Core.CoreGatherChord
public import SymPlGH.Even.Direct.Tag3.Tag3ProgClearEvents
public import SymPlGH.Even.Direct.Tag3.Tag3Scale

/-!
# The gather of a white bigon as a program

Theorem 14.10 and Lemmas 14.11 and 14.23: after the
gather of the interior of the chord, the stem of `Q` is bundled from its corner (`ReplayTable.tag3Gathered`); the
interior of the chord is the gathered owners with the unbundling junction (`ReplayTable.tag3GatherInterior`), its
internal ribbons are the first sides of the links of `Q` before the bundling (`ReplayTable.tag3GatherIO`), the events
of the gather of the interior and of the bundling follow those of the clearing (`ReplayTable.tag3InteriorEvents`,
`ReplayTable.tag3GatherEvents`) and the gather bears its wires (`ReplayTable.tag3Born`).

On the state after the clearing, the gather is one program (`gatherP`): the gather of the interior read off the drawing
(`gatherPreProgram`), the bundling from the corner (`bunCornerProgram`), the junction (`unbundleNodeProgram`), the first sides of the
links, and the events of the gather of the interior and of the bundling at the step after the gather (`bunEvKP`). When
the fusions of the gather take their disks, it writes data with the drawing data of the gather of the white bigon and
gives the step of the bundling, the interior of the chord, its internal ribbons, the born wires, the events of the
gather and a ledger of the scale of the gather (`gatherP_spec`, the scale
`ReplayTable.FoldedExtraction.chordGatherScale`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The fusions of the gather take their disks on data with the same drawing data.** -/
theorem GatherFuses.of_sameCore (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (d b u w : ℕ)
    (O rest : List MacroVertex) (IO : List ℕ) :
    X.GatherFuses M D d b u w O rest IO → X.GatherFuses M D' d b u w O rest IO := by
  unfold GatherFuses
  rw [h.m, (X.ownerGatherD_sameCore M h d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (linkedPart O u ++ rest)
    (unlinkedNames IO O u) [(w, true)]).1.m]
  exact id

end ReplayTable.FoldedExtraction

namespace CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB RB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run)

section Events

variable {I : Type} {eI : BitEncoding I}

/-- **The events of the bundling of a chain on a drawing at the step `kk`** (`bundleEventsD`), the step read with the
input. -/
def bunEvKP (m : Program I Macro eI MB) (links : Program I (List StripLink) eI linksB) (b kk : Program I ℕ eI NB) :
    Program I (List WiringEvent) eI evsB :=
  clearEventsProgram (((wordLensProgram.comp (wordsP m)).fanout (ribsProgram m)).fanout (b.fanout (kk.fanout (natProgram 5)))) links
    (constant _ _ []) (sweepNameProgram b kk (natProgram 3)) (sweepNameProgram b kk (natProgram 4))

/-- Running the program `bunEvKP m links b kk` on `i` returns `bundleEventsD (m.run i) (links.run i)
(b.run i) (kk.run i)`. -/
theorem bunEvKP_run (m : Program I Macro eI MB) (links : Program I (List StripLink) eI linksB)
    (b kk : Program I ℕ eI NB) (i : I) :
    (bunEvKP m links b kk).run i = bundleEventsD (m.run i) (links.run i) (b.run i) (kk.run i) := by
  have h := evCtx_len (m.run i) (b.run i) (kk.run i) 5
  simp only [bunEvKP, clearEventsProgram_run, Program.fanout_run, Program.comp_run, wordLensProgram_run, wordsP_run, ribsProgram_run,
    natProgram_run, constant_run, sweepNameProgram_run, bundleEventsD]
  rw [← evCtx_tmp (m.run i) (b.run i) (kk.run i) 5, ← h]
  rfl

end Events

section Gather

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (tab : FuseTables) {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- **The input of the gather of a white bigon**: the state after the clearing, the dart of `Q`, the base and the
empty word, and the inner side `w`. -/
abbrev GathIn := CS × (DartCtx × ((ℕ × ℕ) × ℕ))

/-- The encoding of the input of the gather. -/
abbrev gathInB : BitEncoding GathIn :=
  prodBitEncoding cSB (prodBitEncoding dartCB (prodBitEncoding (prodBitEncoding NB NB) NB))

/-- **The output of the gather of a white bigon**: the state after the bundling, the step of the bundling, the interior
of the chord, its internal ribbons, the born wires, the events of the gather of the interior and of the bundling, and a
ledger of the scale. -/
abbrev GathOut (G : Type) [CommGroup G] (k : ℕ) :=
  CS × (ℕ × (List MacroVertex × (List ℕ × (List (ℕ × Word) × (List WiringEvent × ScalarLedger G k)))))

/-- The encoding of the output of the gather. -/
abbrev gathOutB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (GathOut G k) :=
  prodBitEncoding cSB (prodBitEncoding NB (prodBitEncoding VsB (prodBitEncoding nsB (prodBitEncoding bornB
    (prodBitEncoding evsB (scalarLedgerBits G k))))))

/-- **The gather of a white bigon as a program**, for the labels `pl` of the physical coupons. -/
def gatherP (C : CoreLabels) (pl : List ℕ) : Program GathIn (GathOut G k) gathInB (gathOutB G k) :=
  let x : Program GathIn GathIn gathInB gathInB := Program.identity gathInB
  let st : Program GathIn CS gathInB cSB := (projectFirst cSB _).comp x
  let c : Program GathIn DartCtx gathInB dartCB := (projectFirst dartCB _).comp ((projectSecond cSB _).comp x)
  let be : Program GathIn (ℕ × ℕ) gathInB (prodBitEncoding NB NB) :=
    (projectFirst (prodBitEncoding NB NB) NB).comp ((projectSecond dartCB _).comp ((projectSecond cSB _).comp x))
  let b : Program GathIn ℕ gathInB NB := (projectFirst NB NB).comp be
  let e₀ : Program GathIn ℕ gathInB NB := (projectSecond NB NB).comp be
  let w : Program GathIn ℕ gathInB NB :=
    (projectSecond (prodBitEncoding NB NB) NB).comp ((projectSecond dartCB _).comp ((projectSecond cSB _).comp x))
  let Qi : Program GathIn ℕ gathInB NB := (projectFirst NB _).comp c
  let c₃ := (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c))
  let q : Program GathIn QCtx gathInB qCB :=
    Qi.fanout (((projectFirst BB _).comp c₃).fanout ((projectFirst NB NB).comp ((projectSecond BB _).comp c₃)))
  let pre := (gatherPreProgram tab lt C pl).comp (st.fanout (q.fanout (b.fanout w)))
  let st' : Program GathIn CS gathInB cSB := (projectFirst cSB _).comp pre
  let kk : Program GathIn ℕ gathInB NB := (projectFirst NB _).comp ((projectSecond cSB _).comp pre)
  let rest₂ := (projectSecond NB _).comp ((projectSecond cSB _).comp pre)
  let owners : Program GathIn (List MacroVertex) gathInB VsB := (projectFirst VsB _).comp rest₂
  let born : Program GathIn (List (ℕ × Word)) gathInB bornB :=
    (projectFirst bornB _).comp ((projectSecond VsB _).comp rest₂)
  let evs : Program GathIn (List WiringEvent) gathInB evsB :=
    (projectFirst _ _).comp ((projectSecond bornB _).comp ((projectSecond VsB _).comp rest₂))
  let led : Program GathIn (ScalarLedger G k) gathInB (scalarLedgerBits G k) :=
    (projectSecond _ _).comp ((projectSecond bornB _).comp ((projectSecond VsB _).comp rest₂))
  let m' : Program GathIn Macro gathInB MB := (projectFirst MB dTB).comp st'
  let dQ := tabAtProgram ((projectSecond MB dTB).comp st') Qi
  let L := revLinksProgram (ddRootProgram dQ) (ddStemProgram dQ)
  let bundled := (bunCornerProgram C).comp (st'.fanout (c.fanout ((b.fanout (kk.fanout e₀)).fanout (constant _ nsB []))))
  let junction := unbundleNodeProgram e₀ (crossAtProgram m' (chainCrossProgram L)) (sweepNameProgram b kk (natProgram 3)) (chainPartnerProgram L)
    (chainCrossProgram L)
  let io : Program GathIn (List ℕ) gathInB nsB := mapWithProgram (ddStemProgram dQ) ((projectFirst NB _).comp (entProgram LinkB))
  bundled.fanout (kk.fanout ((appP owners (singleProgram junction)).fanout (io.fanout (born.fanout
    ((appP evs (bunEvKP m' L b kk)).fanout led)))))

/-- **The program of the gather computes it**: the gather of the interior, then the bundling from the corner of `Q`,
the junction, the first sides of the links, and the events of the gather of the interior and of the bundling. -/
theorem gatherP_run (st : CS) (c : DartCtx) (b e₀ w : ℕ) :
    (gatherP tab lt (ofTable T) (CompileProg.physList T)).run (st, (c, ((b, e₀), w))) =
      ((bunCornerProgram (ofTable T)).run (((gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).1.1,
          (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).1.2),
        (c, ((b, ((gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).2.1, e₀)), []))),
      (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).2.1,
      (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).2.2.1 ++
        [unbundleNode e₀ ((gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).1.1.crossAt
          (chainCross (revLinks (tabAt (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).1.2 c.1).2.2.1
            (tabAt (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).1.2 c.1).2.2.2.1)))
          (sweepName b (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).2.1 3)
          (chainPartner (revLinks (tabAt (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).1.2 c.1).2.2.1
            (tabAt (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).1.2 c.1).2.2.2.1))
          (chainCross (revLinks (tabAt (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).1.2 c.1).2.2.1
            (tabAt (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).1.2 c.1).2.2.2.1))],
      (tabAt (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).1.2 c.1).2.2.2.1.map (·.1),
      (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).2.2.2.1,
      (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).2.2.2.2.1 ++
        bundleEventsD (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).1.1
          (revLinks (tabAt (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).1.2 c.1).2.2.1
            (tabAt (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).1.2 c.1).2.2.2.1) b
          (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).2.1,
      (gatherPreL T tab lt st.1 st.2 c.1 c.2.2.2.1 c.2.2.2.2.1 b w).2.2.2.2.2) := by
  obtain ⟨m, t⟩ := st
  obtain ⟨Q, f, p, sQ, nQ, v⟩ := c
  simp only [gatherP, Program.comp_run, Program.fanout_run, Program.identity_run, projectFirst_run,
    projectSecond_run, gatherPreProgram_run, constant_run, appP_run, singleProgram_run, unbundleNodeProgram_run, crossAtProgram_run,
    chainCrossProgram_run, chainPartnerProgram_run, revLinksProgram_run, ddRootProgram_run, ddStemProgram_run, tabAtProgram_run, sweepNameProgram_run,
    natProgram_run, mapWithProgram_run, entProgram_run, bunEvKP_run]

/-! ## The gather of the program is the gather -/

variable {T}

/-- **The gather of a white bigon on the cleared state is the gather** (for Lemma 14.13): on a state
with the drawing data of the data `D₀` after the clearing, when the fusions of the gather take
their disks, with tables and ledgers of the folded extraction, the program of the gather writes data with the drawing
data of the gather of the white bigon; it gives the step of the bundling, the interior of the chord, its internal
ribbons, the born wires, and the events of the gather of the interior and of the bundling, and the value of its ledger
is the scale of the gather. -/
theorem gatherP_spec (X : T.FoldedExtraction) (val : ScalarLedger G k →* K) (htab : tab.Correct T X)
    (hlt : lt.Correct X val) (M : LiveMap) (D₀ : ClearData) (d : ℕ) (m : Macro) (t : DataTab) (b e₀ : ℕ)
    (rest : List MacroVertex) (hc : (T.tag3ClearedD M D₀ d b e₀).SameCore (toClear m t))
    (hF : X.GatherFuses M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀)
      (T.tag3Interior M D₀ d b e₀) rest
      (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀))) :
    let r := (gatherP tab lt (ofTable T) (CompileProg.physList T)).run
      ((m, t), (dartCtx M (M.bigonQ d), ((b, e₀), T.tag3ClearedW M D₀ d b e₀)))
    (T.tag3Gathered X M D₀ d b e₀ rest).SameCore (toClearS r.1) ∧
      r.2.1 = (T.tag3GatherPre X M D₀ d b e₀ rest).2.1 ∧
      r.2.2.1 = T.tag3GatherInterior X M D₀ d b e₀ rest ∧
      r.2.2.2.1 = T.tag3GatherIO X M D₀ d b e₀ rest ∧
      r.2.2.2.2.1 = T.tag3Born X M D₀ d b e₀ rest ∧
      r.2.2.2.2.2.1 = T.tag3InteriorEvents X M D₀ d b e₀ rest ++
        bundleEventsD (T.tag3GatherPre X M D₀ d b e₀ rest).1.m
          (revLinks ((T.tag3GatherPre X M D₀ d b e₀ rest).1.root (M.bigonQ d))
            ((T.tag3GatherPre X M D₀ d b e₀ rest).1.stem (M.bigonQ d))) b (T.tag3GatherPre X M D₀ d b e₀ rest).2.1 ∧
      val r.2.2.2.2.2.2 = X.chordGatherScale M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4)
        (T.tag3ClearedW M D₀ d b e₀) (T.tag3Interior M D₀ d b e₀) rest
        (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀)) := by
  dsimp only
  rw [gatherP_run]
  have c₁ : (dartCtx M (M.bigonQ d)).1 = M.bigonQ d := rfl
  have c₂ : (dartCtx M (M.bigonQ d)).2.2.2.1 = M.shore (M.bigonQ d) := rfl
  have c₃ : (dartCtx M (M.bigonQ d)).2.2.2.2.1 = M.name (M.bigonQ d) := rfl
  simp only [c₁, c₂, c₃]
  have hOm : bigonInterior (T.nonPhys m.2.2) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀) =
      T.tag3Interior M D₀ d b e₀ := by
    rw [ReplayTable.tag3Interior, hc.m]
    rfl
  have hP : gatherPreL T tab lt m t (M.bigonQ d) (M.shore (M.bigonQ d)) (M.name (M.bigonQ d)) b
      (T.tag3ClearedW M D₀ d b e₀) = chordGatherL T tab lt m t (M.bigonQ d) (M.shore (M.bigonQ d))
      (M.name (M.bigonQ d)) b (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀) (T.tag3Interior M D₀ d b e₀)
      (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀)) := by
    unfold gatherPreL
    rw [hOm]
  rw [hP, ReplayTable.tag3Gathered, ReplayTable.tag3GatherInterior, ReplayTable.tag3GatherIO, ReplayTable.tag3Born,
    ReplayTable.tag3InteriorEvents, ReplayTable.tag3GatherPre]
  generalize T.tag3ClearedD M D₀ d b e₀ = D₁ at hc hF ⊢
  generalize T.tag3ClearedW M D₀ d b e₀ = w at hF ⊢
  generalize T.tag3Interior M D₀ d b e₀ = O at hF ⊢
  generalize sweepName b 5 4 = u at hF ⊢
  have hF' := ReplayTable.FoldedExtraction.GatherFuses.of_sameCore X M hc d b u w O rest _ hF
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆⟩ := chordGatherL_spec tab lt X val htab hlt M d m t b u w O rest _ hF'
  obtain ⟨p₁, p₂, p₃⟩ := X.chordGatherPre_sameCore M hc d b u w O rest rest (bigonIO O u w)
  generalize chordGatherL T tab lt m t (M.bigonQ d) (M.shore (M.bigonQ d)) (M.name (M.bigonQ d)) b u w O
    (bigonIO O u w) = P at s₁ s₂ s₃ s₄ s₅ s₆ ⊢
  have hcore := p₁.trans s₁
  have hk := s₂.trans p₂.symm
  refine ⟨?_, hk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hk]
    exact (T.bundleCornerD_sameCore M hcore (M.bigonQ d) b P.2.1 e₀).trans
      (bunCornerProgram_sameCore T M P.1.1 P.1.2 (M.bigonQ d) b P.2.1 e₀ [])
  · rw [← hk, s₃, ← p₃]
    unfold gatherJunction
    rw [hcore.m, hcore.root, hcore.stem]
    rfl
  · rw [hcore.stem]
    rfl
  · rw [s₄, X.chordBorn_eq M hc d b u w O rest rest (bigonIO O u w)]
  · rw [s₅, ← X.chordEvents_eq M hc d b u w O rest rest (bigonIO O u w), ← hk, hcore.m, hcore.root, hcore.stem]
    rfl
  · have hm : D₁.m = m := hc.m
    rw [s₆]
    unfold ReplayTable.FoldedExtraction.chordGatherScale
    rw [hm, (X.ownerGatherD_sameCore M hc d b 8 (unlinkedPart O u) (linkedPart O u ++ rest)
      (linkedPart O u ++ rest) (unlinkedNames (bigonIO O u w) O u) [(w, true)]).1.m]

end Gather

end CoreProg

end SymPlGH.Record.Direct
