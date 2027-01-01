module

public import SymPlGH.Paper.Section14PlusC1CapLetters
public import SymPlGH.Paper.Section14PlusDiscVarRunC1

/-!
# The letters of the caps of the closings and the rotations at the run (Lemma 14.36, Lemma 14.47)

For the entries `Record.c1Ext` read through `extMapAll`, at the closed record of an outcome of the run whose root has
an expansion: the letters of the cap of a closing and of the caps of a rotation with an expansion go under the letter
map to the letters of the caps of the pairings of their discs in the disc of the root, at a place of the disc of the
node there, and carry turn coordinates of the written-out disc of the root (`Record.letterMapD'_closeCap_run`,
`Record.letterMapD'_closeCap_turn_run`, `Record.letterMapD'_rotateCap_run`, `Record.letterMapD'_rotateCap_turn_run`).
The maps `rotateM`, `closeM`, `detachedM` are arbitrary: the entries of `Record.c1Ext` are entries of one letter, read by
`extMapOne`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

section General

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}

/-- At a closing, `Record.c1Ext` gives the entries of the closing. -/
theorem c1Ext_close {i a n p : ℕ} (he : r.exprs[i]? = some (.close a n p)) :
    ∀ o sub, Record.c1Ext Cat K r leg cands i o sub = Record.closeLetterEs Cat K r i o sub := fun o sub => by
  simp only [Record.c1Ext, Record.rotExtLetterEs, he]

/-- At a rotation, `Record.c1Ext` gives the entries of the rotation. -/
theorem c1Ext_rotate {i a k : ℕ} (he : r.exprs[i]? = some (.rotate a k)) :
    ∀ o sub, Record.c1Ext Cat K r leg cands i o sub = Record.rotateLetterEs Cat K r i o sub := fun o sub => by
  simp only [Record.c1Ext, Record.rotExtLetterEs, he]

/-- `extMapAll` reads an entry of one letter at its own letter. -/
theorem extMapAll_hg (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)) :
    ∀ b o p u v, extMapAll rotateM closeM detachedM b o rotOneTag [p, u, v] (o, p) = some (b + u, v) :=
  fun b o p u v => by rw [extMapAll_one]; exact extMapOne_eq

/-- **A child of a node with an expansion is an earlier node**, at a closing. -/
theorem Record.close_child_lt {i a n p : ℕ} (he : r.exprs[i]? = some (.close a n p))
    (hs : (r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K i).isSome) :
    a < i := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  by_contra ha
  have hn : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K i = none := by
    rw [plusAt_eq _ _ _ _ _ hi, he']; simp [PlusCatalogue.nodePlus, ha]
  rw [hn] at hs
  exact absurd hs (by simp)

/-- **A child of a node with an expansion is an earlier node**, at a rotation. -/
theorem Record.rotate_child_lt {i a k : ℕ} (he : r.exprs[i]? = some (.rotate a k))
    (hs : (r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K i).isSome) :
    a < i := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  by_contra ha
  have hn : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K i = none := by
    rw [plusAt_eq _ _ _ _ _ hi, he']; simp [PlusCatalogue.nodePlus, ha]
  rw [hn] at hs
  exact absurd hs (by simp)

end General

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The legs of the discs. -/
local notation "𝐋" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The legs of the expansion. -/
local notation "rleg" => (concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)
/-- The entries of the nodes read at their own. -/
local notation "𝐄𝐱" => Record.c1Ext (concreteCat X) (recordKit X Cp.tagPeriod) r
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X)
/-- The map of the entries of the nodes read at their own. -/
local notation "𝐌𝐱" => extMapAll rotateM closeM detachedM
/-- The word program of the expansion. -/
local notation "𝐖" => (concreteCat X).plusProgram r.program
/-- The flattened term of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (Δr.term (plusKinds (concreteCat X) r.program))
/-- The letter map. -/
local notation "𝐥𝐦" => Record.letterMapD' 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 𝐌𝐱 𝐜𝐃

set_option maxHeartbeats 4000000 in
/-- **The letters of the cap of a closing at the run** (`Record.letterMapD'_closeCap` for `Record.c1Ext` read through
`extMapAll`): at a closing with an expansion whose items split into `cd`, at a place of its disc in the disc of the
root, the letter number `k` of the source of the cap of the expansion goes under the letter map to the letter number `k`
of the source of a cap leaf `cap_p` of the written-out disc of the root. -/
theorem Record.letterMapD'_closeCap_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (hs : (r.plusAt 𝐂 (rleg) 𝐊 r.rootNode).isSome) {Δr : Disc Letter (Section14Composite.Piece (plusDataAt X
      (routeTyping X) (concExtra X)))} {i o a n p : ℕ} {cd : (List Item × List Item) × (List Item × List Item)}
    (he : r.exprs[i]? = some (.close a n p)) (hsi : (r.plusAt 𝐂 (rleg) 𝐊 i).isSome)
    (hcd : ((r.exprLegs 𝐊 a).bind fun la => (splitItems r.program n la.2).bind fun c =>
      (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = some cd)
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 Δr i o Pth F σ E') :
    ∃ PD : List Step, ∀ (k : ℕ) (y : (ℕ × ℕ) × Bool),
      (runSrc 𝐖 (CExpr.cap ((concreteCat X).flatAddr r.program p, true) : CExpr (plusRD X (routeTyping X)
        (concExtra X)).signature) (Record.childOff 𝐂 𝐊 r i [Step.compR, Step.tens_r, Step.tens_l] o))[k]? = some y →
      compressedSub 𝐜𝐃 PD = some (CExpr.cap ((concreteCat X).flatAddr r.program p, true)) ∧
      (runSrc 𝐖 (CExpr.cap ((concreteCat X).flatAddr r.program p, true) : CExpr (plusRD X (routeTyping X)
        (concExtra X)).signature) (compressedBase 𝐜𝐃 PD 0))[k]? = some (𝐥𝐦 y.1, y.2) :=
  Record.letterMapD'_closeCap he (Record.close_child_lt he hsi) hcd (c1Ext_close he) (c1_hext 𝐌𝐱)
    (c1_root_apart_run X H h rotateM closeM detachedM hs) (extMapAll_hg rotateM closeM detachedM) hlink

set_option maxHeartbeats 4000000 in
/-- **The image of a letter of the cap of a closing carries a turn coordinate of the disc of the root, at the run**
(`Record.letterMapD'_closeCap_turn` for `Record.c1Ext` read through `extMapAll`). -/
theorem Record.letterMapD'_closeCap_turn_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (hs : (r.plusAt 𝐂 (rleg) 𝐊 r.rootNode).isSome)
    (Xe : CompressedExpansion (plusRD X (routeTyping X) (concExtra X)).signature)
    (letterCup : ∀ a : Letter, OExpr (plusRD X (routeTyping X) (concExtra X)).signature []
      [Xe.letterOf a, Xe.letterOf (dualLetter a)])
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
    {Δr : Disc Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {i o a n p : ℕ}
    {cd : (List Item × List Item) × (List Item × List Item)}
    (he : r.exprs[i]? = some (.close a n p)) (hsi : (r.plusAt 𝐂 (rleg) 𝐊 i).isSome)
    (hcd : ((r.exprLegs 𝐊 a).bind fun la => (splitItems r.program n la.2).bind fun c =>
      (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = some cd)
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 Δr i o Pth F σ E') (k : ℕ) (y : (ℕ × ℕ) × Bool)
    (hy : (runSrc 𝐖 (CExpr.cap ((concreteCat X).flatAddr r.program p, true) : CExpr (plusRD X (routeTyping X)
        (concExtra X)).signature) (Record.childOff 𝐂 𝐊 r i [Step.compR, Step.tens_r, Step.tens_l] o))[k]? = some y) :
    ∃ tb', (𝐥𝐦 y.1, tb' + k) ∈ turnLetters Xe 𝐖 letterCup tabTurns 𝐜𝐃 0 0 :=
  Record.letterMapD'_closeCap_turn Xe letterCup tabTurns he (Record.close_child_lt he hsi) hcd (c1Ext_close he)
    (c1_hext 𝐌𝐱) (c1_root_apart_run X H h rotateM closeM detachedM hs) (extMapAll_hg rotateM closeM detachedM) hlink
    k y hy

set_option maxHeartbeats 4000000 in
/-- **The letters of the caps of a rotation at the run** (`Record.letterMapD'_rotateCap` for `Record.c1Ext` read through
`extMapAll`): at a rotation with an expansion whose target items split into `c₁` and `c₂`, at a place of its disc in
the disc of the root, a letter of the caps of the expansion in the slot `j` goes under the letter map to the letter `0`
of the leaf of the slot `j` of the nested caps of the pairing in the written-out disc of the root. -/
theorem Record.letterMapD'_rotateCap_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (hs : (r.plusAt 𝐂 (rleg) 𝐊 r.rootNode).isSome) {Δr : Disc Letter (Section14Composite.Piece (plusDataAt X
      (routeTyping X) (concExtra X)))} {i o a k : ℕ} {c₁ c₂ : List Item}
    (he : r.exprs[i]? = some (.rotate a k)) (hsi : (r.plusAt 𝐂 (rleg) 𝐊 i).isSome)
    (hc : (r.exprLegs 𝐊 a).bind (fun la => splitItems r.program k la.2) = some (c₁, c₂))
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 Δr i o Pth F σ E') :
    ∃ PD : List Step, ∀ (z : ℕ × ℕ) (j : ℕ),
      capGroupIndex (portLens 𝐖 ((concreteCat X).ports r.program c₁))
        (Record.childOff 𝐂 𝐊 r i [Step.compR, Step.compR, Step.tens_l] o) z = some j →
      compressedSub 𝐜𝐃 PD = some ((concreteCat X).capPorts r.program
        (Section14Composite.leafPorts 𝐂 r.program (discLetters 𝐂 r.program c₁))) ∧
      𝐥𝐦 z = (compressedBase 𝐜𝐃 PD 0 + capSlotBase 𝐂 r.program (Section14Composite.leafPorts 𝐂 r.program
        ((concreteCat X).pws r.program ((concreteCat X).ports r.program c₁))) j, 0) :=
  Record.letterMapD'_rotateCap he (Record.rotate_child_lt he hsi) hc (c1Ext_rotate he) (c1_hext 𝐌𝐱)
    (c1_root_apart_run X H h rotateM closeM detachedM hs) (extMapAll_hg rotateM closeM detachedM) hlink

set_option maxHeartbeats 4000000 in
/-- **The image of a letter of the caps of a rotation carries a turn coordinate of the disc of the root, at the run**
(`Record.letterMapD'_rotateCap_turn` for `Record.c1Ext` read through `extMapAll`). -/
theorem Record.letterMapD'_rotateCap_turn_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (hs : (r.plusAt 𝐂 (rleg) 𝐊 r.rootNode).isSome)
    (Xe : CompressedExpansion (plusRD X (routeTyping X) (concExtra X)).signature)
    (letterCup : ∀ a : Letter, OExpr (plusRD X (routeTyping X) (concExtra X)).signature []
      [Xe.letterOf a, Xe.letterOf (dualLetter a)])
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
    {Δr : Disc Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {i o a k : ℕ}
    {c₁ c₂ : List Item}
    (he : r.exprs[i]? = some (.rotate a k)) (hsi : (r.plusAt 𝐂 (rleg) 𝐊 i).isSome)
    (hc : (r.exprLegs 𝐊 a).bind (fun la => splitItems r.program k la.2) = some (c₁, c₂))
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 Δr i o Pth F σ E') (z : ℕ × ℕ) (j : ℕ)
    (hz : capGroupIndex (portLens 𝐖 ((concreteCat X).ports r.program c₁))
      (Record.childOff 𝐂 𝐊 r i [Step.compR, Step.compR, Step.tens_l] o) z = some j)
    (hlen : 0 < (portWordAt 𝐖 ((Section14Composite.leafPorts 𝐂 r.program
      ((concreteCat X).pws r.program ((concreteCat X).ports r.program c₁))).getD j (0, false))).length) :
    ∃ tb', (𝐥𝐦 z, tb') ∈ turnLetters Xe 𝐖 letterCup tabTurns 𝐜𝐃 0 0 :=
  Record.letterMapD'_rotateCap_turn Xe letterCup tabTurns he (Record.rotate_child_lt he hsi) hc (c1Ext_rotate he)
    (c1_hext 𝐌𝐱) (c1_root_apart_run X H h rotateM closeM detachedM hs) (extMapAll_hg rotateM closeM detachedM) hlink
    z j hz hlen

end SymPlGH.Paper.Section14Record
