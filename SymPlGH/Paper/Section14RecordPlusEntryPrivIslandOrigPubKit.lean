module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigPub

/-!
# The position at an output of occurrences of a detached site (Section 14.10; proof of Lemma 14.23)

At the kit, at a reading of the expansion of a covered detached node of `D⁺` whose letters carry positions, every
output letter whose origin is the output of an occurrence is the letter of an identity leaf of the expansion (the
backward identity leg of its listed readout), and the position at the output there is the position at the letter of
that leaf (`kit_island_hPub`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X 𝐁 𝐕)

variable {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (rail : Letter → Bool)
  (hlo : (𝐗).letterOf = 𝐐.X.letterOf) (c₁ : Fin d) (hc₁ : Expr.decodePerm code c₁ = some 1)
  (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1) (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
  (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
  (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)

include hlo hc₁ hact1 hactOne hactMul hactComp hσ in
set_option maxHeartbeats 16000000 in
/-- **The position at an output of occurrences of a detached site is that of its backward identity leg**: at a reading
of the expansion of a covered detached node of `D⁺` whose letters carry positions, an output letter whose origin is the
output of an occurrence is the letter of an identity leaf of the expansion, and the position at the output there is
the position at the letter of that leaf. -/
theorem kit_island_hPub (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram)
    (hmore : Record.evalProgram (𝐂) 𝐄 K r = (𝐂).plusProgram r.program ++ more)
    (env : ℕ → Option (CExpr 𝐐.R.signature)) {i : ℕ} {t : RTree} {w : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .detached t w) (hcov : (𝐂).NodeCovered r.program K (.detached t w))
    {dP dE : CExpr 𝐐.R.signature}
    (hdP : (𝐂).nodePlus r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) env i (.detached t w) = some dP)
    (hdE : evalIsland (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r i t w =
      some dE)
    (htyp : LetTyped 𝐐.X ((𝐂).plusProgram r.program) dP)
    (letterCup : ∀ a : Letter, OExpr 𝐐.R.signature [] [𝐐.X.letterOf a, 𝐐.X.letterOf (dualLetter a)])
    (letterCup' : ∀ a : Letter, OExpr 𝐐.R.signature [] [(𝐗).letterOf a, (𝐗).letterOf (dualLetter a)])
    (tabSteps tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
    (hreaders : ∀ l a, RT.readerCount (TL.lo l a) = 𝐐.R.readerCount a)
    (couponOutL : H → Fin 𝐐.R.signature.coupons → RT.Perms → TSel 𝐐.R.readerCount → TSel 𝐐.R.readerCount)
    (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel 𝐐.R.readerCount → TSel 𝐐.R.readerCount)
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) (ρ : H) (ys ts : List (Fin d)) (σ : TSel 𝐐.R.readerCount)
    (hTS : TablesShape 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps dP)
    (hLO : LettersOK TL hreaders code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X ((𝐂).plusProgram r.program) letterCup couponOutL tabF
      (plusPasses ((𝐂).plusProgram r.program)) tabTurns ρ dP 0 0 0 ys ts σ)
    (kO : ℕ) (hkO : kO < (outLettersC 𝐐.X ((𝐂).plusProgram r.program) dP).length)
    (hoO : (outOrigins 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) dP 0 0).getD kO .occOut = .occOut) :
    ∃ (ol : ℕ) (q : ℕ × Bool), (ol, CExpr.identity q) ∈ leavesFrom dP 0 ∧
      ∀ w, ((ol, 0), w) ∈ letterVals TL hreaders code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X ((𝐂).plusProgram r.program) letterCup
        couponOutL tabF ρ dP 0 0 0 ys ts σ →
      𝐐.R.posOf (flowAt TL hreaders code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X ((𝐂).plusProgram r.program) letterCup couponOutL tabF
        ρ dP 0 0 ys ts σ) kO = w := by
  set lg := (𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r) with hlg
  have hpiece : ∀ i j o a, legPiece (lg i j o a) = true := fun i j o a =>
    legPiece_stdLegS (𝐂) r.program _ _ i j o a
  have hcov₀ := hcov
  obtain ⟨m, hm, hinc, -, -, htree⟩ := hcov
  obtain ⟨b, mb⟩ := m
  have hmb : mb = false := hK t r.program w (b, mb) hm
  subst hmb
  set s := (𝐂).side (b, false) with hs
  obtain ⟨kincl, hk⟩ := Option.isSome_iff_exists.mp hinc
  have hbank : b ∈ 𝐕.banks s := by
    by_contra hb'
    have h0 : (if b ∈ 𝐕.banks s then keyAt X (routeTyping X) 𝐱 (closureKey X 𝐁 𝐕 s b false)
        (flatLetter 𝐁.wl (b, false)) [colourAt X (routeTyping X) s true, kitColour X s] else none) = some kincl := hk
    rw [if_neg hb'] at h0
    cases h0
  have hwl : (𝐂).wl (b, false) = [((routeExtraction X).vacLetter (𝐕.vacOf b), true)] := 𝐕.bankWord s b hbank
  set x := ((routeExtraction X).vacLetter (𝐕.vacOf b), true) with hx
  -- the public node
  have hc₀ := hdP
  simp only [PlusCatalogue.nodePlus, hm, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    PlusCatalogue.occAt] at hdP
  obtain ⟨incl, ⟨kk, hkk, rfl⟩, one, hone', tm, htm, two, htwo', l, hl, rfl⟩ := hdP
  rw [← hs, hk] at hkk
  cases hkk
  have hfk : kitForced X 𝐁 𝐕 kincl = true := kitForced_inclusion X 𝐁 𝐕 s b hk
  -- the private node
  have hdet : evalDetached (𝐂) 𝐄 K r.program t w = some (s, b, (𝐂).detachedP r.program t) := by
    simp only [evalDetached, hm]
    rfl
  have hbw : evalBankWord (𝐂) K r.program t w = (𝐂).wl (b, false) := by simp only [evalBankWord, hm]
  have hdE₀ := hdE
  unfold evalIsland at hdE
  rw [hdet, Option.bind_some] at hdE
  obtain ⟨cc, hcc, rfl⟩ := Option.map_eq_some_iff.mp hdE
  unfold islandCore at hcc
  obtain ⟨body, hbody, rfl⟩ := Option.map_eq_some_iff.mp hcc
  rw [hwl] at htyp
  -- the ports of the island core
  set I := islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) (evalBase (𝐂) 𝐄 K r i)
    ((𝐂).detachedP r.program t) ((𝐂).emptyAddr r.program, false) (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s)
    (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s) with hI
  have hlt : i < r.exprs.length := by
    by_contra h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
    cases hi
  obtain ⟨m', hm'⟩ := evalWords_prefix (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)
  have good : ∀ ξ ∈ islandPortLists (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s)
      ((𝐂).detachedP r.program t), ∀ e ∈ ξ.map Prod.fst, e < evalBase (𝐂) 𝐄 K r i := by
    intro ξ hξ e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hlt : p.1 < ((𝐂).plusProgram r.program).length := by
      rcases mem_islandPortLists (𝐂) r.program _ _ _ ξ hξ p hp with ⟨a, rfl⟩ | ⟨y, hy, he⟩
      · exact leafAddr_lt_plusProgram (𝐂) r.program a
      · rw [he]; exact (𝐂).detachedP_ports_lt r.program t y hy
    unfold evalBase
    rw [hm', List.length_append]
    omega
  have hpl := islandPlaced_evalIsland (𝐂) 𝐄 K r hlt hi hdet good ((𝐂).emptyAddr r.program, false)
    (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s)
  have hws₂ : ∀ p : ℕ × Bool, p.1 < ((𝐂).plusProgram r.program).length →
      portWordAt (Record.evalProgram (𝐂) 𝐄 K r) p = portWordAt ((𝐂).plusProgram r.program) p := fun p hp => by
    rw [hmore]; exact portWordAt_append_lt _ more p hp
  have hW : ∀ j < ((𝐂).plusProgram r.program).length,
      (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word j =
        ((𝐂).plusProgram r.program).word j := fun j hj => by
    rw [hm']; exact word_prefix _ _ _ hj
  have hAmem := leaf_colourLetter_mem (𝐂) s false
  have hVmem := leaf_colourLetter_mem (𝐂) s true
  have hct := kitCatalogue_colourLetter X 𝐁 𝐕 s true
  have hcf := kitCatalogue_colourLetter X 𝐁 𝐕 s false
  have hAbar : (((𝐂).colourLetter s false).1, !((𝐂).colourLetter s false).2) = (𝐂).colourLetter s true := by
    rw [hct, hcf]; rfl
  have hleafW : ∀ c' : Bool, (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word
      ((𝐂).leafAddr r.program ((𝐂).colourLetter s c')) = [(𝐂).colourLetter s c'] := fun c' => by
    rw [hW _ (leafAddr_lt_plusProgram (𝐂) r.program _),
      (𝐂).word_leafAddr r.program _ (leaf_colourLetter_mem (𝐂) s c')]
  have hlegW : portWordAt (Record.evalProgram (𝐂) 𝐄 K r) I.leg =
      [(𝐂).colourLetter s true, (𝐂).colourLetter s true, (𝐂).colourLetter s false] := by
    show (Record.evalProgram (𝐂) 𝐄 K r).word (islandAddr (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s)
      (evalBase (𝐂) 𝐄 K r i) ((𝐂).detachedP r.program t) 1) = _
    rw [word_evalProgram_island (𝐂) 𝐄 K r hlt hi hdet good 1 _ rfl]
    simp only [legPorts, SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      SymPlGH.Record.Direct.portWord, Bool.false_eq_true, ↓reduceIte]
    rw [show (𝐄.leafP r.program (((𝐂).colourLetter s false).1, !((𝐂).colourLetter s false).2)).1 =
        (𝐂).leafAddr r.program ((𝐂).colourLetter s true) by rw [hAbar]; rfl,
      show (𝐄.leafP r.program ((𝐂).colourLetter s false)).1 = (𝐂).leafAddr r.program ((𝐂).colourLetter s false) from rfl,
      hleafW true, hleafW false]
    rfl
  have hleg : ∀ a ∈ portWordAt (Record.evalProgram (𝐂) 𝐄 K r) I.leg, TL.σ ((𝐗).letterOf a) = 1 := by
    intro a ha
    rw [hlegW] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rw [hlo]
    rcases ha with rfl | rfl | rfl <;> exact hσ _ _
  -- the tree and its enlarged tree
  have hlegC : portWordAt (Record.evalProgram (𝐂) 𝐄 K r) I.leg = SymPlGH.Record.Direct.crossWord
      (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word
      (legPorts (𝐄.leafP r.program) ((𝐂).colourLetter s false)) := by
    show (Record.evalProgram (𝐂) 𝐄 K r).word (islandAddr (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s)
      (evalBase (𝐂) 𝐄 K r i) ((𝐂).detachedP r.program t) 1) = _
    rw [word_evalProgram_island (𝐂) 𝐄 K r hlt hi hdet good 1 _ rfl]
  obtain ⟨e₀, he₀, hLeg⟩ := kit_legOut_tree X TL code act rail hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K r
    hb (Record.runStarts (𝐂) K r) (startsAux_runStarts (𝐂) K r) hi hm (Record.evalProgram (𝐂) 𝐄 K r) hws₂ _ hW I
    (evalBase (𝐂) 𝐄 K r i) (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s) rfl letterCup letterCup' tabSteps tabSteps' hlegC
    hleg hpl htree htm
  obtain ⟨e, he, hTR, -, -⟩ := kit_origRel_tree X TL code act rail hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K r
    hb (Record.runStarts (𝐂) K r) (startsAux_runStarts (𝐂) K r) hi hm (Record.evalProgram (𝐂) 𝐄 K r) hws₂ _ hW I
    (evalBase (𝐂) 𝐄 K r i) (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s) rfl letterCup letterCup' tabSteps tabSteps' hlegC
    hleg hpl htree htm
  obtain rfl : e = body := Option.some.inj (he.symm.trans hbody)
  have hTR₀ := hTR.1
  -- the equality tensors of one and two legs
  obtain ⟨kone, hkone, rfl⟩ := hone'
  have hj' := treeMap_snd_eq_localWords (𝐂) r.program lg i s t 2 tm.1 tm.2 htm
  obtain ⟨ktwo, hktwo, rfl⟩ := htwo'
  have hone := occAt_eqOne_detached (𝐂) K r (startsAux_runStarts (𝐂) K r) hi hm
    ((𝐂).wrapOcc r.program (lg i 1) kone [] [(𝐂).colourLetter s false])
    (by simp only [PlusCatalogue.occAt, hkone, Option.map_some]; rfl)
  have htwo := occAt_eqTwo_detached (𝐂) K r (startsAux_runStarts (𝐂) K r) hi hm
    ((𝐂).wrapOcc r.program (lg i tm.2) ktwo [(𝐂).colourLetter s true, (𝐂).colourLetter s false] [])
    (by rw [← hj']; simp only [PlusCatalogue.occAt, hktwo, Option.map_some]; rfl)
  rw [hkone] at hone
  rw [hktwo] at htwo
  simp only [Option.map_some, Option.getD_some] at hone htwo
  rw [hone, htwo] at htyp hoO hLO hTS ⊢
  -- the units of the rest
  obtain ⟨f, g, hfg, hf⟩ := treeMap_head (𝐂) r.program lg i s t 2 tm.1 tm.2 htm
  have h1 : wrapUnits (CExpr.comp ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone []
      [(𝐂).colourLetter s false]) tm.1) = wrapUnits ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone []
      [(𝐂).colourLetter s false]) ++ wrapUnits tm.1 := by
    rw [hfg]
    cases f with
    | occ k => exact absurd rfl (hf k)
    | _ => rfl
  set Y := (𝐂).ports r.program (dualItems l) with hY
  have hWU : wrapUnits (.comp (.tensor (.identity ((𝐂).colourPort r.program s true))
      (.tensor (.comp ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false]) tm.1)
        (.identity ((𝐂).colourPort r.program s false))))
      (.comp (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y))
        (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
          [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y)))) =
      [(kone, ([] : Word).map fun _ => false, [(𝐂).colourLetter s false].map fun _ => false)] ++
        (wrapUnits tm.1 ++ [(ktwo, [(𝐂).colourLetter s true, (𝐂).colourLetter s false].map fun _ => false,
          ([] : Word).map fun _ => false)]) := by
    show [] ++ (wrapUnits (CExpr.comp _ tm.1) ++ []) ++
      (([] ++ wrapUnits ((𝐂).crossLeft r.program s false _)) ++
        (wrapUnits ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo _ []) ++ wrapUnits ((𝐂).idPorts r.program _))) = _
    rw [h1, wrapUnits_noVars _ (cexprNoVars_crossLeft (𝐂) r.program _ _ _),
      wrapUnits_noVars _ (cexprNoVars_idPorts (𝐂) r.program _), wrapUnits_wrapOcc_idLegs, wrapUnits_wrapOcc_idLegs]
    simp
  -- the rail keeps the permutation
  have hbY := kit_portOK_dualItems X 𝐁 𝐕 r.program s t l htree hl
  have holdY := kit_old_portsWord X 𝐁 𝐕 r.program Y hbY
  obtain ⟨ERL, ERR, psR, hERL, hERR, -⟩ := kit_rail_value X 𝐁 𝐕 s r.program Y hbY holdY hktwo
  have hinRL := EvenProg.inLettersC_spec 𝐐.X ((𝐂).plusProgram r.program) _ hERL
  have houtRR := outLettersC_spec 𝐐.X ((𝐂).plusProgram r.program) _ hERR
  have hPQ : outPC TL 𝐐.X ((𝐂).plusProgram r.program)
      (.tensor (.identity ((𝐂).colourPort r.program s true))
        (.tensor (.comp ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false]) tm.1)
          (.identity ((𝐂).colourPort r.program s false)))) =
      outPC TL 𝐐.X ((𝐂).plusProgram r.program)
        (.comp (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y))
          (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
            [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y))) := by
    have ht := htyp.2.1.2.2
    simp only [outPC]
    rw [ht]
    show wordPerm TL.σ (inLettersC 𝐐.X ((𝐂).plusProgram r.program)
      (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y))) =
      wordPerm TL.σ (outLettersC 𝐐.X ((𝐂).plusProgram r.program)
        (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
          [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y)))
    rw [← hinRL, ← houtRR]
    simp only [List.map_append, List.map_cons, List.map_nil, wordPerm_append, wordPerm_cons, wordPerm_nil,
      hσ, one_mul, mul_one]
  -- the root
  have hT := stdLegS_detached_colour (𝐂) K r hi hm true
  have hF := stdLegS_detached_colour (𝐂) K r hi hm false
  rw [hwl] at hT hF
  simp only [↓reduceIte, Nat.add_zero, Bool.false_eq_true, List.length_singleton] at hT hF
  have hxleg : IsBankLeg (lg i 0 0 x) := by
    have hsel : Record.fwdOut (𝐂) K r i 0 0 = false := by
      unfold Record.fwdOut
      rw [fwdNode_detached_zero r hi, Bool.false_and]
    unfold IsBankLeg
    simp only [hlg, PlusCatalogue.stdLegS, hsel, Bool.false_eq_true, ↓reduceIte, PlusCatalogue.stdLeg]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hpC : outPC TL 𝐐.X ((𝐂).plusProgram r.program) (.identity ((𝐂).colourPort r.program s false)) = 1 := by
    simp only [outPC, outLettersC, PlusCatalogue.colourPort, portWordAt, Bool.false_eq_true, ↓reduceIte,
      (𝐂).word_leafAddr r.program _ hAmem, List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil, hσ, one_mul]
  have hRRTop : ∀ ρ : H, topCL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program))
      (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
      (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
        [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y)) [c₁] ρ = 1 := by
    intro ρ'
    rw [topCL_tensor_free_right code act _ _ hactOne _ _
      (occFree_of_cexprNoVars _ (cexprNoVars_idPorts (𝐂) r.program _)), nVars_wrapOcc_idLegs]
    exact topCL_wrapOcc_idLegs (𝐂) r.program code act _ _ hactOne hc₁ ktwo _ _ _
  have hxmem : x ∈ (𝐂).letters := (𝐂).wl_listed (b, false) x (by rw [hwl]; exact List.mem_singleton_self _)
  have hxl : (𝐂).leafAddr r.program x < ((𝐂).plusProgram r.program).length := leafAddr_lt_plusProgram (𝐂) r.program x
  have hel : (𝐂).emptyAddr r.program < ((𝐂).plusProgram r.program).length := emptyAddr_lt_plusProgram (𝐂) r.program
  have hRRo : (outLettersC 𝐐.X ((𝐂).plusProgram r.program)
      (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
        [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y))).length =
      (outLettersC 𝐐.X ((𝐂).plusProgram r.program) tm.1).length := by
    have ht := htyp.2.1.2.2
    rw [show inLettersC 𝐐.X ((𝐂).plusProgram r.program)
        (.comp (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y))
          (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
            [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y))) =
        inLettersC 𝐐.X ((𝐂).plusProgram r.program)
          (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y)) from rfl,
      ← hinRL] at ht
    simp only [outLettersC, PlusCatalogue.colourPort, portWordAt, Bool.false_eq_true, ↓reduceIte,
      (𝐂).word_leafAddr r.program _ (leaf_colourLetter_mem (𝐂) _ _), List.map_cons, List.map_nil,
      List.map_append] at ht
    have ht' := List.append_cancel_right (List.append_cancel_left ht)
    rw [← houtRR, ht']
    try rfl
  have hTV := plusTabOrig_not_var ((𝐂).plusProgram r.program)
  have hTV' := privIslandTabOrigL_not_var X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)
  have hpCv : (portWordAt ((𝐂).plusProgram r.program) ((𝐂).colourPort r.program s true)).length = 1 := by
    simp [PlusCatalogue.colourPort, portWordAt, (𝐂).word_leafAddr r.program _ hVmem]
  have hcolF : (portWordAt ((𝐂).plusProgram r.program) ((𝐂).colourPort r.program s false)).length = 1 := by
    simp [PlusCatalogue.colourPort, portWordAt, (𝐂).word_leafAddr r.program _ hAmem]
  have hE : (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) ((𝐂).emptyAddr r.program, false)).length = 0 := by
    rw [hws₂ _ hel]; simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_emptyAddr r.program,
      List.length_nil]
  have hwo : ∀ (ρ' : H) (vb tb : ℕ) (y : List (Fin d)), (outFlowL TL code act
      (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X
      ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) ρ'
      ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
        [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) vb tb y).length = 0 := by
    intro ρ' vb tb y
    simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, outFlowL, portWordAt, (𝐂).word_emptyAddr r.program]
  have hinwo : inLen ((𝐂).plusProgram r.program) ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
      [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) = 2 := by
    simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, PlusCatalogue.idLegs, inLen, portWordAt,
      (𝐂).word_emptyAddr r.program, (𝐂).word_leafAddr r.program _ hAmem, (𝐂).word_leafAddr r.program _ hVmem]
  have hY : railPortsLen (𝐂) r.program Y = (outLettersC 𝐐.X ((𝐂).plusProgram r.program) tm.1).length := by
    rw [← hRRo, ← length_outLettersC_idPorts]
    simp [outLettersC, PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, portWordAt, (𝐂).word_emptyAddr r.program]
  have hqF : ∀ q ∈ Y.reverse, portWordAt ((𝐂).plusProgram r.program)
      ((𝐂).catAddr r.program q.1 q.2 s false false, false) =
      (𝐂).colourLetter s false :: portWordAt ((𝐂).plusProgram r.program) q := by
    intro q hq
    have hq1 := (hbY q (List.mem_reverse.mp hq)).1
    simp [portWordAt, (𝐂).word_catAddr r.program q.1 hq1, word_portNode (Cat := 𝐂) (ws := r.program) hq1 q.2]
  have hqT : ∀ q ∈ Y.reverse, (portWordAt ((𝐂).plusProgram r.program)
      ((𝐂).catAddr r.program q.1 q.2 s false true, false)).length =
      (portWordAt ((𝐂).plusProgram r.program) q).length + 1 := by
    intro q hq
    have hq1 := (hbY q (List.mem_reverse.mp hq)).1
    simp [portWordAt, (𝐂).word_catAddr r.program q.1 hq1, word_portNode (Cat := 𝐂) (ws := r.program) hq1 q.2]
  have hrail : ∀ (ρ' : H) (vb tb vb' tb' : ℕ) (y : List (Fin d)),
      ∀ j < (outLettersC 𝐐.X ((𝐂).plusProgram r.program) tm.1).length,
      FOrig.through (outFlowL TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program))
          (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X ((𝐂).plusProgram r.program) letterCup
          (plusTabOrig ((𝐂).plusProgram r.program)) ρ'
          (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y)) vb tb y)
        ((outFlowL TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program))
          (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X ((𝐂).plusProgram r.program) letterCup
          (plusTabOrig ((𝐂).plusProgram r.program)) ρ'
          (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
            [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y)) vb' tb' y).getD j
          FOrig.dflt) = (.inp (j + 1), 1) := by
    intro ρ' vb tb vb' tb' y j hj
    rw [← hY] at hj
    have hip := (outFlowL_idPorts (𝐂) r.program (T := TL) (code := code) (act := act)
      (inProgram := inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outP := outPC TL 𝐐.X ((𝐂).plusProgram r.program))
      (X := 𝐐.X) (letterCup := letterCup) (tabOrig := plusTabOrig ((𝐂).plusProgram r.program)) hactOne ρ' y Y
      (vb' + nVars ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
        [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []))
      (tb' + nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
        [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []))).2 j hj
    have hcl := (outFlowL_crossLeftRev (𝐂) r.program (T := TL) (code := code) (act := act)
      (inProgram := inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outP := outPC TL 𝐐.X ((𝐂).plusProgram r.program))
      (X := 𝐐.X) (letterCup := letterCup) hactOne s false ρ' y Y.reverse hqF hqT hcolF
      (vb + nVars (CExpr.identity (S := 𝐐.R.signature) ((𝐂).colourPort r.program s true)))
      (tb + nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup (.identity ((𝐂).colourPort r.program s true)))).2 j
      (by rw [railPortsLen_reverse]; exact hj)
    simp only [outFlowL]
    rw [FOrig.getD_appendO_right _ _ (by rw [List.length_map, hwo]; omega), FOrig.getD_map_shiftInpF,
      List.length_map, hwo, Nat.sub_zero, hip, hinwo]
    simp only [FOrig.shiftInp, PosSrc.shiftInp]
    rw [FOrig.through_inpF _ _ _ (.inp (j + 1), 1) (by
      rw [FOrig.getD_appendO_right _ _ (by simp [hpCv]), FOrig.getD_map_shiftInpF, List.length_map, List.length_map,
        List.length_range, hpCv, show j + 2 - 1 = j + 1 by omega]
      show FOrig.shiftInp _ ((outFlowL TL code act _ _ 𝐐.X ((𝐂).plusProgram r.program) letterCup
        (plusTabOrig ((𝐂).plusProgram r.program)) ρ' ((𝐂).crossLeftRev r.program s false Y.reverse) _ _ y).getD
        (j + 1) FOrig.dflt) = _
      rw [hcl]
      simp [FOrig.shiftInp, PosSrc.shiftInp, inLen, hpCv])]
    simp
  have hk₁ : kO < (outLettersC 𝐐.X ((𝐂).plusProgram r.program) tm.1).length := by rw [← hRRo]; exact hkO
  have hrailO : ∀ vb tb, (outOrigins 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program))
      (.comp (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y))
        (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
          [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y))) vb tb).getD kO
        .occOut = .inp (kO + 1) := by
    intro vb tb
    rw [← fst_getD_outFlowL (T := TL) (code := code) (act := act) (inProgram := inPC TL 𝐐.X ((𝐂).plusProgram r.program))
      (outP := outPC TL 𝐐.X ((𝐂).plusProgram r.program)) ρ _ vb tb ys kO]
    show ((List.map (FOrig.through _) _).getD kO FOrig.dflt).1 = _
    rw [FOrig.getD_map_throughF, hrail ρ _ _ _ _ ys kO hk₁]
  have htwoO : (outLettersC 𝐐.X ((𝐂).plusProgram r.program) ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
      [(𝐂).colourLetter s true, (𝐂).colourLetter s false] [])).length = 0 := by
    simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, outLettersC, portWordAt, (𝐂).word_emptyAddr r.program]
  exact pub_detached_root (𝐂) r.program hactOne tabSteps s Y (fun q hq => (hbY q hq).1)
    ((𝐂).colourPort r.program s true) ((𝐂).colourPort r.program s false) ((𝐂).colourPort r.program s true)
    hpCv hpCv hinwo htwoO hTS.2.1.2.1.2 hLeg hY.symm ρ ys ts σ kO hk₁ hrailO hLO hoO
end Kit

end SymPlGH.Paper.Section14Record
