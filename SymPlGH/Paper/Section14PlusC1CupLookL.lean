module

public import SymPlGH.Paper.Section14PlusC1CupSoundLt
public import SymPlGH.Paper.Section14PlusC1CupOutcome

/-!
# The letter of `D⁺` of a cup leaf, at a node of the program (Lemma 14.36)

As `cupLook_spec` and `cupLook_spec_outcome`, with the port of the cup of `D⁺` a node of the program below its length
(`cupLook_specL`, `cupLook_spec_outcomeL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option maxHeartbeats 1600000 in
/-- **The letter of `D⁺` of a cup leaf of a local tensor of the family of the root, at a node of the program**: a letter of a cup of `D⁺` of a node
of the program, with the letter of the string of the cup there, taken by the letter map of `D⁺` to the leaf of the
cup leaf in the written-out disc of the root. -/
theorem cupLook_specL
    (hcupW : ∀ (i p : ℕ), (r.exprs[i]? = some (ENode.cup p) ∨ ∃ a n, r.exprs[i]? = some (ENode.placeCup p a n)) →
      p < r.program.length)
    (hshape : ExprsTgtShape r.exprs) (hw : WrapNodeAt Cat K r r.rootNode 0)
    {Δ : Disc Letter (Piece P)} (hΔ : (Record.partsAt' Cat leg cands K r r.rootNode).disc = some Δ)
    {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) r.rootNode 0).1.Pairwise
      (CoverApart extCov))
    {u : Word} {l : Term Letter (Piece P)} {b : Body Letter (Piece P)} {p : List Step}
    (hf : (Disc.local u (some l) b, p) ∈ Δ.family)
    {X : Word} {o' j jloc : ℕ} (hX : ((plusKinds Cat r.program).cup X, o') ∈ atomsAt Cat r.program l 0)
    {a : Letter} (ha : X[j]? = some a) (hj : jloc = o' + 2 * j) :
    Record.letterMapD' Cat K r leg cands (Record.c1Ext Cat K r leg cands) extMap
        (flatten Cat r.program (Δ.term (plusKinds Cat r.program)))
        (cupLook (Record.cupRows Cat K r leg cands r.rootNode 0).1 p jloc) =
      (compressedBase (flatten Cat r.program (Δ.term (plusKinds Cat r.program))) (p ++ [Step.compL]) 0 + jloc, 0) ∧
    ∃ p', p' < r.program.length ∧ ((cupLook (Record.cupRows Cat K r leg cands r.rootNode 0).1 p jloc).1,
        CExpr.cup (Cat.flatAddr r.program p', false)) ∈ leavesFrom (Record.plusD Cat K r) 0 ∧
      (portWordAt (Cat.plusProgram r.program) (Cat.flatAddr r.program p', false))[
        (cupLook (Record.cupRows Cat K r leg cands r.rootNode 0).1 p jloc).2]? = some a := by
  set rows := (Record.cupRows Cat K r leg cands r.rootNode 0).1 with hrows
  obtain ⟨-, s, hs⟩ := AtomOff.of_mem_atomsAt hX
  simp only [Nat.sub_zero] at hs
  have hL := LamIn.of_family Δ hf s
  obtain ⟨c0, hc0, h01, h02, h03⟩ := (Record.cupRows_complete (Cat := Cat) (K := K) (r := r) (leg := leg) (cands := cands) hshape r.rootNode 0).1 Δ hΔ _ _ _ X o'
    hL hs
  have hjX : j < X.length := (List.getElem?_eq_some_iff.mp ha).1
  have hcand0 : cupCand p jloc c0 = true := by
    simp only [cupCand, h01, h02, h03, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, by simp; omega⟩, by omega⟩
    simp
  have hne : rows.filter (cupCand p jloc) ≠ [] := fun h => by
    have := List.mem_filter.mpr ⟨hc0, hcand0⟩; rw [h] at this; cases this
  obtain ⟨c, hcb⟩ := Option.isSome_iff_exists.mp (cupBest_isSome hne)
  obtain ⟨hcf, hcmax⟩ := cupBest_spec hcb
  obtain ⟨hcr, hcc⟩ := List.mem_filter.mp hcf
  have hle0 := hcmax c0 (List.mem_filter.mpr ⟨hc0, hcand0⟩)
  rw [h03] at hle0
  simp only [cupCand, Bool.and_eq_true, decide_eq_true_eq] at hcc
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcc
  have hlook : cupLook rows p jloc = cupLetter c ((jloc - c.2.2.2.1) / 2) := by simp only [cupLook, hcb]
  obtain ⟨lc, Xc, sc, hsc, hLc, hAc, hRT⟩ :=
    (Record.cupRows_soundL Cat K r leg cands hcupW hshape r.rootNode 0 hw).1 Δ hΔ c hcr
  obtain ⟨pre, hpre1, hpre2⟩ := LamIn.split (K := plusKinds Cat r.program) hLc
  obtain ⟨pre', hpre1', hpre2'⟩ := LamIn.split (K := plusKinds Cat r.program) hL
  have ep' : pre' = p := (List.append_cancel_right hpre1').symm
  subst pre'
  have ep : pre = p := by
    have hl1 : pre.length = p.length := by
      have := congrArg List.length hpre1; simp at this; omega
    have := hc1.symm.trans hpre1
    exact (List.append_inj this hl1.symm).1.symm
  subst pre
  have elc : lc = l := by rw [hpre2] at hpre2'; exact Option.some.inj hpre2'
  subst elc
  have hsc' : sc = s := by
    by_contra hne'
    have hlc := leafCount_pos ((plusKinds Cat r.program).cup Xc).expr
    have hXlen : 2 * j + 1 ≤ leafCount ((plusKinds Cat r.program).cup X).expr := by
      cases X with
      | nil => simp at hjX
      | cons x xs =>
          simp only [plusKinds, leafPorts, List.map_cons]
          rw [cupGroup_count]
          simp at hjX ⊢; omega
    rcases AtomOff.apart hAc hs hne' with h | h <;> omega
  subst hsc'
  obtain ⟨ePiece, eoff⟩ := AtomOff.unique hAc hs
  have eX := cup_piece_inj ePiece
  subst eX
  have hg : (jloc - c.2.2.2.1) / 2 = j := by omega
  rw [hlook, hg]
  obtain ⟨hcov, hT⟩ := hRT
  obtain ⟨w, bb, hleaf, hword, ⟨p', hp', hsrc⟩⟩ := hT j hjX
  obtain ⟨hpart, e, he, he1, he2⟩ := (Record.cupRows_ent Cat K r leg cands r.rootNode 0).1 c hcr
  have hB : compressedBase (flatten Cat r.program (Δ.term (plusKinds Cat r.program))) (e.1 ++ e.2.2.1) 0 =
      compressedBase (flatten Cat r.program (Δ.term (plusKinds Cat r.program))) (p ++ [Step.compL]) 0 +
        c.2.2.2.1 := by
    rw [he1, hpre1, show p ++ Step.compL :: sc = (p ++ [Step.compL]) ++ sc by simp,
      compressedBase_append_of _ _ _ _ _ (compressedSub_flatten hpre2), hAc.base]
  refine ⟨?_, p', hp', ?_, ?_⟩
  · obtain ⟨pos, w', q, oT, part⟩ := e
    simp only at he2 he1 hB
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he2
    unfold cupLetter
    generalize hcp : c.2.2.2.2 = cp at hcov hpart he ⊢
    cases cp with
    | cup len st =>
        obtain ⟨hl, rfl⟩ := hcov
        rw [letterMapD'_cup_apart hext hap he hB (by omega) (by omega)]
        simp; omega
    | cups ls =>
        rw [letterMapD'_cups_apart hext hap he hB (hcov j hjX)]
        simp; omega
    | _ => simp [cupPartB] at hpart
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsrc; exact hleaf
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsrc; rw [hword, ha]

end SymPlGH.Paper.Section14Composite

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => concreteCat X
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐋" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "rleg" => (concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)

set_option maxHeartbeats 1600000 in
/-- **The letter of `D⁺` of a cup leaf of a local tensor of the family of the root, at an outcome of the run, at a node of the program**:
`cupLook_specL` at the closed record of the outcome, with the disc with the seams of its root and the entries
`Record.c1Ext` read through `extMapAll`. -/
theorem cupLook_spec_outcomeL {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    {Δ : Disc Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hΔ : (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r r.rootNode).disc = some Δ)
    {u : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {p : List Step}
    (hf : (Disc.local u (some l) b, p) ∈ Δ.family)
    {Xw : Word} {o' j jloc : ℕ} (hX : ((plusKinds 𝐂 r.program).cup Xw, o') ∈ atomsAt 𝐂 r.program l 0)
    {a : Letter} (ha : Xw[j]? = some a) (hj : jloc = o' + 2 * j) :
    Record.letterMapD' 𝐂 𝐊 r 𝐋 (plusSeamCands X) (Record.c1Ext 𝐂 𝐊 r 𝐋 (plusSeamCands X))
        (extMapAll rotateM closeM detachedM)
        (flatten 𝐂 r.program (Δ.term (plusKinds 𝐂 r.program)))
        (cupLook (Record.cupRows 𝐂 𝐊 r 𝐋 (plusSeamCands X) r.rootNode 0).1 p jloc) =
      (compressedBase (flatten 𝐂 r.program (Δ.term (plusKinds 𝐂 r.program))) (p ++ [Step.compL]) 0 + jloc, 0) ∧
    ∃ p', p' < r.program.length ∧ ((cupLook (Record.cupRows 𝐂 𝐊 r 𝐋 (plusSeamCands X) r.rootNode 0).1 p jloc).1,
        CExpr.cup (𝐂.flatAddr r.program p', false)) ∈ leavesFrom (Record.plusD 𝐂 𝐊 r) 0 ∧
      (portWordAt (𝐂.plusProgram r.program) (𝐂.flatAddr r.program p', false))[
        (cupLook (Record.cupRows 𝐂 𝐊 r 𝐋 (plusSeamCands X) r.rootNode 0).1 p jloc).2]? = some a := by
  obtain ⟨c, hc⟩ := c1_plusAt_root H h
  have hs : (r.plusAt 𝐂 (rleg) 𝐊 r.rootNode).isSome := by rw [hc]; rfl
  exact cupLook_specL 𝐂 𝐊 r 𝐋 (plusSeamCands X) (c1_cupWords H h) (H.concrete.pieces.outcome_tgtShape h)
    (WrapNodeAt.root hc) hΔ (c1_hext _) (c1_root_apart_run X H h rotateM closeM detachedM hs) hf hX ha hj

end SymPlGH.Paper.Section14Record
