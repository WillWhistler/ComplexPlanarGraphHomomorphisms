module

public import SymPlGH.Paper.Section14RecordZstarGateIslandKit
public import SymPlGH.Paper.Section14RecordZstarGateIsland
public import SymPlGH.Paper.Section14RecordZstarGateRoots

/-!
# The island cores of the detached trees at the kit read and select well with their kept selections forward
(Section 14.10, Lemma 14.46; Lemma 14.37)

At the kit of the route, at the starts of the runs, the evaluation of a covered detached node reads and selects well,
and its kept selections for the island sites with the bank start are forward (`kit_nodeInv_detached`): its bank leg is
a dual reader or the identity of the bank letter, its closure is a root leaf, its core is built from decoders reading
from the empty word, aligned with orientations with the listed readouts of the rest of the tree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

local notation "𝒞" => plusCatalogue X (routeBlocks X) (routeBanks X)


local notation "𝐁" => routeBlocks X
local notation "𝐕" => routeBanks X
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

/-- **The evaluation of a covered detached node reads and selects well with its kept selections forward** at the kit
of the route, at the starts of the runs, for the island sites with the bank start. -/
theorem kit_nodeInv_detached (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram) {d : ℕ}
    (c₁ : Fin d) (env : ℕ → Option (CExpr (plusDataKit X 𝐁 𝐕).R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
    (hi : r.exprs.getD i (.cup 0) = .detached t w) (hcov : (𝒞).NodeCovered r.program K (.detached t w))
    {c c'' : CExpr (plusDataKit X 𝐁 𝐕).R.signature}
    (hc : (𝒞).nodePlus r.program ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r)) K
      (r.exprLegs K) env i (.detached t w) = some c)
    (hc'' : evalIsland (𝒞) 𝐄 K ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r)) r i t w =
      some c'') :
    NodeInv (𝒞) ((𝒞).plusProgram r.program ++ more) (plusOb (X := X) (B := 𝐁) (V := 𝐕))
      (KRootKind (X := X) (B := 𝐁) (V := 𝐕)) c''
      (islandSitesB (kitForced X 𝐁 𝐕) c₁ c c'') := by
  set lg := (𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r) with hlg
  have hcov₀ := hcov
  obtain ⟨m, hm, hinc, -, -, -⟩ := hcov
  obtain ⟨b, mb⟩ := m
  have hmb : mb = false := hK t r.program w (b, mb) hm
  subst hmb
  set s := (𝒞).side (b, false) with hs
  obtain ⟨kincl, hk⟩ := Option.isSome_iff_exists.mp hinc
  have hbank : b ∈ 𝐕.banks s := by
    by_contra hbn
    have h0 : (if b ∈ 𝐕.banks s then keyAt X (routeTyping X) (kitExtra X 𝐁 𝐕) (closureKey X 𝐁 𝐕 s b false)
        (flatLetter 𝐁.wl (b, false)) [colourAt X (routeTyping X) s true, kitColour X s] else none) = some kincl := hk
    rw [if_neg hbn] at h0
    cases h0
  have hwl : (𝒞).wl (b, false) = [((routeExtraction X).vacLetter (𝐕.vacOf b), true)] :=
    𝐕.bankWord s b hbank
  -- the private node
  have hdet : evalDetached (𝒞) 𝐄 K r.program t w = some (s, b, (𝒞).detachedP r.program t) := by
    simp only [evalDetached, hm]
    rfl
  have hbw : evalBankWord (𝒞) K r.program t w = (𝒞).wl (b, false) := by simp only [evalBankWord, hm]
  have hc''₀ := hc''
  unfold evalIsland at hc''
  rw [hdet, Option.bind_some] at hc''
  obtain ⟨core0, hcore0, rfl⟩ := Option.map_eq_some_iff.mp hc''
  unfold islandCore at hcore0
  obtain ⟨body, hbody, rfl⟩ := Option.map_eq_some_iff.mp hcore0
  simp only at hc''₀
  rw [hbw] at hc''₀ ⊢
  -- the public node
  have hc₀ := hc
  simp only [PlusCatalogue.nodePlus, hm, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    PlusCatalogue.occAt] at hc
  obtain ⟨incl, ⟨kk, hkk, rfl⟩, one, hone', tm, htm, two, htwo', l, hl, rfl⟩ := hc
  obtain ⟨one₁, two₁, tm₁, j₁, l₁, hone₁, htm₁, htwo₁, hl₁, hrest⟩ := nodePlus_detached_rest (𝒞) r.program lg K _ env hc₀ hm
  obtain rfl : kincl = kk := Option.some.inj (hk.symm.trans hkk)
  have hob : ∀ a : Letter, plusOb (X := X) (B := 𝐁) (V := 𝐕) ((plusDataKit X 𝐁 𝐕).X.letterOf a) = a.2 :=
    fun a => plusOb_lo a
  have hsel : Record.fwdOut (𝒞) K r i 0 0 = false := by
    unfold Record.fwdOut
    rw [fwdNode_detached_zero r hi, Bool.false_and]
  have hx : IsBankLeg (lg i 0 0 ((routeExtraction X).vacLetter (𝐕.vacOf b), true)) := by
    unfold IsBankLeg
    simp only [hlg, PlusCatalogue.stdLegS, hsel, Bool.false_eq_true, ↓reduceIte, PlusCatalogue.stdLeg]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hT := stdLegS_detached_colour (𝒞) K r hi hm true
  have hF := stdLegS_detached_colour (𝒞) K r hi hm false
  rw [hwl] at hT hF
  simp only [↓reduceIte, Nat.add_zero, Bool.false_eq_true, List.length_singleton] at hT hF
  have huv : Record.legWords (𝒞) K r i 0 = some ([((routeExtraction X).vacLetter (𝐕.vacOf b), true)],
      [(𝒞).colourLetter s true, (𝒞).colourLetter s false]) := by
    unfold Record.legWords
    rw [hi]
    simp [hm, hwl, hs]
  have hR := legsDual_readsAt_stdLegS (𝒞) K r hob more huv
    (fun a ha => (𝒞).wl_listed (b, false) a (by rw [hwl]; exact ha)) [((routeExtraction X).vacLetter (𝐕.vacOf b), true)] 0
    (fun m _ => by simp)
  have hA := kit_readsAlignedO_detached X K r hb env i t w _ _ _ _ _ hi hcov₀ hc₀ hc''₀
  rw [hwl]
  erw [islandSitesB_detached (𝒞) r.program (plusDataKit X 𝐁 𝐕).X ((𝒞).plusProgram r.program) (kitForced X 𝐁 𝐕) c₁
    (lg i 0) (legPiece_stdLegS (𝒞) r.program _ _ i 0) kincl (kitForced_inclusion X 𝐁 𝐕 s b hk) _ _ _ hx ⟨_, hT⟩ ⟨_, hF⟩]
  have hlenR : (reflSrc (plusDataKit X 𝐁 𝐕).X ((𝒞).plusProgram r.program)
      ((𝒞).readsAt r.program (lg i 0) 0 [((routeExtraction X).vacLetter (𝐕.vacOf b), true)])).length =
      nVars ((𝒞).readsAt r.program (lg i 0) 0 [((routeExtraction X).vacLetter (𝐕.vacOf b), true)]) := by
    have h1 := congrArg Prod.fst (reflSites_bankLeg (d := d) (plusDataKit X 𝐁 𝐕).X ((𝒞).plusProgram r.program) hx
      ((𝒞).emptyAddr r.program, false))
    simp only at h1
    show (reflSrc (plusDataKit X 𝐁 𝐕).X ((𝒞).plusProgram r.program)
      (.tensor (lg i 0 0 ((routeExtraction X).vacLetter (𝐕.vacOf b), true)) (.identity ((𝒞).emptyAddr r.program, false)))).length =
      nVars (CExpr.tensor (lg i 0 0 ((routeExtraction X).vacLetter (𝐕.vacOf b), true))
        (.identity ((𝒞).emptyAddr r.program, false)))
    rw [h1]
    rcases hx with ⟨a, ha⟩ | ⟨p, hp⟩
    · rw [ha]; simp [isReadLeg, nVars, CExpr.varKinds]
    · rw [hp]; simp [isReadLeg, nVars, CExpr.varKinds]
  have hroot : KRootKind (X := X) (B := 𝐁) (V := 𝐕) (.table (kitCloseLabel X 𝐁 𝐕 s b)
      ((kitEvalData X 𝐁 𝐕).bankP r.program b) (islandPortsAt ((kitEvalData X 𝐁 𝐕).leafP r.program)
        ((𝒞).colourLetter s false) ((kitEvalData X 𝐁 𝐕).decZ s) (evalBase (𝒞) (kitEvalData X 𝐁 𝐕) K r i)
        ((𝒞).detachedP r.program t) ((𝒞).emptyAddr r.program, false) (kitCloseLabel X 𝐁 𝐕 s b)
        ((kitEvalData X 𝐁 𝐕).labCu s) ((kitEvalData X 𝐁 𝐕).labDp s) ((kitEvalData X 𝐁 𝐕).labSl s)
        ((kitEvalData X 𝐁 𝐕).labDl s) ((kitEvalData X 𝐁 𝐕).decs s)).root) :=
    Or.inr ⟨_, _, _, rfl, kitCloseLabel_ne X 𝐁 𝐕 s b,
      by unfold coreStripL; rw [kitCloseLabel_coreOf X 𝐁 𝐕 s hbank],
      by unfold coreLeafL; rw [kitCloseLabel_coreOf X 𝐁 𝐕 s hbank]⟩
  have hdecIn : ∀ (l : ℕ) (dk : Fin (plusRD X (routeTyping X) (kitExtra X 𝐁 𝐕)).signature.coupons),
      kitDec X 𝐁 𝐕 l = some dk → (plusRD X (routeTyping X) (kitExtra X 𝐁 𝐕)).signature.input dk = [] := by
    intro l dk h
    obtain ⟨v, -, hk'⟩ := kitDec_eq_some X 𝐁 𝐕 h
    exact (oldAt_words X (routeTyping X) (kitExtra X 𝐁 𝐕) hk').1
  exact nodeInv_island (plusDataKit X 𝐁 𝐕).X ((𝒞).plusProgram r.program) (kitForced X 𝐁 𝐕) c₁ hR hlenR hroot
    (DecGood.comp (decGood_table _ _ _) (decGood_islandBody _ (fun l dk h => hdecIn l dk h) _ 0 body hbody)
      (fun _ h => by cases h)) hA _ _

end Kit

end SymPlGH.Paper.Section14Record
