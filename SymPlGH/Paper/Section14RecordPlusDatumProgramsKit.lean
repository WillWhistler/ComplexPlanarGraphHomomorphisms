module

public import SymPlGH.Paper.Section14RecordPlusDatumProgramsTransport
public import SymPlGH.Paper.Section14RecordProgramRotRoute
public import SymPlGH.Paper.Section14RecordProgramGather
public import SymPlGH.Paper.Section14RecordPlusDecoProgramMain

/-!
# The programs of the kit of the values at the matrix of the datum (Section 14.10)

The kit of the values of the record (`recordKit`) gives the expansion three things to read: the letter of a wire
(the wire in its own orientation), the items of the source and the target of a map `β` of the string of a node past a
wire, and the source of the map `φ_ψ` of a detached tree (the wire alone).

The items of a map `β` are the node and one wire. At a bank wire type the wire of the inverse map is the target of
the bent transport, the bank wire type of the vacuum carried back across the dual of the spelled string
(`rotTarget`), read off the table of the transport of the dual of the node (`datumRotTargetP`). At every other wire
it is the bank wire type whose current is the transported current of the wire (`transWire`): the vacua of the two
sides are apart (`vacua_apart`) and a vacuum is the vacuum of its current, so this bank wire type is unique
(`bankWire_unique`) and found in a table on the currents of the bank wire types (`bankOfCurrentP`), at the current
past the string of the node (`datumTrNodeP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Paper.Section14Record.TreeEval
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run subP subP_run isNatProgram isNatProgram_run consP consP_run
  singleProgram singleProgram_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

local notation "𝕋" => routeTable X (routeTyping X)
local notation "κR" => routeKeyData X (routeTyping X)
local notation "𝒞" => plusCatalogue X (routeBlocks X) (routeBanks X)

/-! ## The bank wire type of a current -/

/-- **The vacua of the two sides are apart.** -/
theorem vacua_apart {ω : ℕ} (h₁ : ω ∈ (𝕋).vacua false) (h₂ : ω ∈ (𝕋).vacua true) : False :=
  TableLabel.not_mem_numbersWhere_of (fun l hl => by cases l <;> simp_all [TableLabel.isVacuum]) h₁ h₂

theorem bankWires_cases {b : ℕ} (hb : b ∈ bankWires X) :
    ∃ s ω, ω ∈ (𝕋).vacua s ∧ b = bankBlock s ω ∧ (routeBanks X).vacOf b = ω := by
  rcases List.mem_append.1 hb with h | h <;>
  · obtain ⟨ω, hω, rfl⟩ := List.mem_map.1 h
    exact ⟨_, ω, hω, rfl, (bankBlock_digits _ ω).2.1⟩

/-- **A bank wire type is the only one on its current.** -/
theorem bankWire_unique {b₁ b₂ : ℕ} (h₁ : b₁ ∈ bankWires X) (h₂ : b₂ ∈ bankWires X)
    (h : (routeExtraction X).vacLetter ((routeBanks X).vacOf b₁) =
      (routeExtraction X).vacLetter ((routeBanks X).vacOf b₂)) : b₁ = b₂ := by
  obtain ⟨s₁, ω₁, hω₁, rfl, hv₁⟩ := bankWires_cases X h₁
  obtain ⟨s₂, ω₂, hω₂, rfl, hv₂⟩ := bankWires_cases X h₂
  rw [hv₁, hv₂] at h
  have e : ω₁ = ω₂ := by
    rw [← (routeExtraction X).vacuumOf_letter s₁ ω₁ hω₁, ← (routeExtraction X).vacuumOf_letter s₂ ω₂ hω₂, h]
  subst e
  have es : s₁ = s₂ := by
    cases s₁ <;> cases s₂
    · rfl
    · exact (vacua_apart X hω₁ hω₂).elim
    · exact (vacua_apart X hω₂ hω₁).elim
    · rfl
  rw [es]

/-- The bank wire type on a current, if there is one. -/
def bankOfCurrent (V : ℕ) : Option ℕ :=
  (bankWires X).find? fun b => decide ((routeExtraction X).vacLetter ((routeBanks X).vacOf b) = V)

/-- **The wire of the transported current is the bank wire type on it**, the wire itself if there is none. -/
theorem transWire_eq (Y : Word) (w : ℕ) :
    transWire X Y w = match bankOfCurrent X (trW (routeTr κR) Y (transCurrent X w)) with
      | some b => (b, true)
      | none => (w, true) := by
  unfold transWire
  split_ifs with h
  · obtain ⟨hb, hv⟩ := h.choose_spec
    have hs : bankOfCurrent X (trW (routeTr κR) Y (transCurrent X w)) = some h.choose := by
      unfold bankOfCurrent
      cases hf : (bankWires X).find? (fun b => decide ((routeExtraction X).vacLetter ((routeBanks X).vacOf b) =
          trW (routeTr κR) Y (transCurrent X w))) with
      | none => exact absurd (decide_eq_true hv) (by simpa using List.find?_eq_none.1 hf _ hb)
      | some b₀ =>
          have hm := List.mem_of_find?_eq_some hf
          have hp : _ = _ := of_decide_eq_true (List.find?_some (p := fun b => decide
            ((routeExtraction X).vacLetter ((routeBanks X).vacOf b) = trW (routeTr κR) Y (transCurrent X w))) hf)
          rw [bankWire_unique X hm hb (hp.trans hv.symm)]
    rw [hs]
  · have hs : bankOfCurrent X (trW (routeTr κR) Y (transCurrent X w)) = none := by
      unfold bankOfCurrent
      rw [List.find?_eq_none]
      intro b hb hv
      exact h ⟨b, hb, by simpa using hv⟩
    rw [hs]

/-- **The bank wire type on a current**, a table on the currents of the bank wire types. -/
def bankOfCurrentP : Program ℕ (Option ℕ) NB optNB :=
  fixedFiniteValueTableProgram NB optNB
    ((bankWires X).map fun b => (routeExtraction X).vacLetter ((routeBanks X).vacOf b)) (bankOfCurrent X) none

theorem bankOfCurrentP_run (V : ℕ) : (bankOfCurrentP X).run V = bankOfCurrent X V := by
  refine fixedTable_run _ _ _ _ _ (fun k hk => ?_) V
  unfold bankOfCurrent
  rw [List.find?_eq_none]
  intro b hb hv
  exact hk (List.mem_map.2 ⟨b, hb, by simpa using hv⟩)

/-! ## The items of the maps `β` -/

/-- **The items of the source and the target of a map `β`** of the string of the node `p` past the wire `w`. -/
def trItemsOf (ws : WordProgram) (p w : ℕ) (inv : Bool) : List Item × List Item :=
  if w ∈ bankWires X then
    (if inv then ([Item.wire (w, false), Item.node p false],
        [Item.node p false, Item.wire (rotTarget X (ws.word p) w, false)])
      else ([Item.node p false, Item.wire (w, false)], [Item.node p false]))
  else if inv then ([Item.wire (w, false), Item.node p false],
      [Item.node p false, Item.wire (transWire X (WordNode.dualWord ((𝒞).flatW (ws.word p))) w)])
    else ([Item.node p false, Item.wire (w, false)],
      [Item.wire (transWire X ((𝒞).flatW (ws.word p)) w), Item.node p false])

theorem trItems_eq (r : ℕ) (ws : WordProgram) (p w : ℕ) (inv : Bool) :
    (kitItems ws p (!inv) ((recordKit X r).transport (ws.word p) w inv).src,
      kitItems ws p inv ((recordKit X r).transport (ws.word p) w inv).tgt) = trItemsOf X ws p w inv := by
  show (kitItems ws p (!inv) (recordTransport X (ws.word p) w inv).src,
    kitItems ws p inv (recordTransport X (ws.word p) w inv).tgt) = _
  unfold trItemsOf recordTransport
  by_cases hb : w ∈ bankWires X
  · cases inv <;>
      simp [hb, kitItems, bentTransport, transSrc]
  · cases inv <;>
      simp [hb, kitItems, transportOf, transSrc, transTgt]

/-! ## The programs -/

/-- The context of the items of a map `β`: the program, the node, the wire and the orientation. -/
abbrev TrItemsIn : Type := WordProgram × (ℕ × (ℕ × Bool))

/-- The encoding of the context of the items of a map `β`. -/
abbrev trItemsInBits : BitEncoding TrItemsIn :=
  prodBitEncoding programBits (prodBitEncoding NB (prodBitEncoding NB BB))

section Fields

/-- The program. -/
abbrev tiWs : Program TrItemsIn WordProgram trItemsInBits programBits := projectFirst _ _

/-- The node. -/
abbrev tiP : Program TrItemsIn ℕ trItemsInBits NB := (projectFirst NB _).comp (projectSecond programBits _)

/-- The wire. -/
abbrev tiW : Program TrItemsIn ℕ trItemsInBits NB :=
  (projectFirst NB BB).comp ((projectSecond NB _).comp (projectSecond programBits _))

/-- The orientation. -/
abbrev tiInv : Program TrItemsIn Bool trItemsInBits BB :=
  (projectSecond NB BB).comp ((projectSecond NB _).comp (projectSecond programBits _))

end Fields

/-- **The table of the transport of the dual of the string of a node**, by a machine. -/
def dualNodeTableP : Program TrItemsIn (List ℕ) trItemsInBits LNB :=
  (projectSecond LNB LNB).comp (getDP tiP ((tabsProgram (rotLetters X) (rotCap X)).comp tiWs)
    (idTransTable X, idTransTable X))

theorem dualNodeTableP_run (ws : WordProgram) (p w : ℕ) (inv : Bool) :
    (dualNodeTableP X).run (ws, (p, (w, inv))) = wordTable X (WordNode.dualWord (ws.word p)) := by
  simp only [dualNodeTableP, Program.comp_run, getDP_run, projectFirst_run, projectSecond_run,
    tabsProgram_run (rotLetters X) (rotLetters_small X) (rotCap X) le_rfl, gTabsFrom_getD]
  rfl

/-- The side of a wire type, by arithmetic: the parity of its number divided by four. -/
def sideOfBlockP {J : Type} {eJ : BitEncoding J} (w : Program J ℕ eJ NB) : Program J Bool eJ BB :=
  let n : Program J ℕ eJ NB := divTwo.comp (divTwo.comp w)
  isNatProgram (subP n (natMulProgram (natProgram 2) (divTwo.comp n))) 1

theorem sideOfBlockP_run {J : Type} {eJ : BitEncoding J} (w : Program J ℕ eJ NB) (j : J) :
    (sideOfBlockP w).run j = Section14RecordKit.sideOf (w.run j / 4) := by
  simp only [sideOfBlockP, isNatProgram_run, subP_run, natMulProgram_run, natProgram_run, Program.comp_run, divTwo_run,
    Section14RecordKit.sideOf]
  have : w.run j / 2 / 2 - 2 * (w.run j / 2 / 2 / 2) = w.run j / 4 % 2 := by omega
  rw [this]

/-- **The target of the bent transport** across the string of a node at a bank wire type, by a machine. -/
def datumRotTargetP : Program TrItemsIn ℕ trItemsInBits NB :=
  (rotWireTP X).comp ((sideOfBlockP tiW).fanout ((dualNodeTableP X).fanout tiW))

theorem datumRotTargetP_run (ws : WordProgram) (p w : ℕ) (inv : Bool) :
    (datumRotTargetP X).run (ws, (p, (w, inv))) = rotTarget X (ws.word p) w := by
  simp only [datumRotTargetP, Program.comp_run, Program.fanout_run, sideOfBlockP_run, dualNodeTableP_run,
    rotWireTP_run, projectFirst_run, projectSecond_run]
  rw [← rotWire_eq_rotWireT]
  unfold rotTarget rotTargetVac rotWire
  rw [expandW_dual]

/-- **The wire of the transported current** past the string of a node, or its dual, by a machine. -/
def datumTransWireP : Program TrItemsIn Letter trItemsInBits PB :=
  let o : Program TrItemsIn (Option ℕ) trItemsInBits optNB :=
    (bankOfCurrentP X).comp ((datumTrNodeP X).comp (tiWs.fanout (tiP.fanout (tiInv.fanout
      ((datumWireCurrentP X).comp tiW)))))
  ifProgram (gIsSomeP o) ((gGetP o).fanout (constant _ BB true)) (tiW.fanout (constant _ BB true))

theorem datumTransWireP_run (ws : WordProgram) (p w : ℕ) (inv : Bool) :
    (datumTransWireP X).run (ws, (p, (w, inv))) =
      transWire X (if inv then WordNode.dualWord ((𝒞).flatW (ws.word p)) else (𝒞).flatW (ws.word p)) w := by
  rw [transWire_eq]
  simp only [datumTransWireP, ifProgram_run, gIsSomeP_run, gGetP_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, datumWireCurrentP_run, datumTrNodeP_run, bankOfCurrentP_run,
    constant_run]
  have e : (plusCatalogue X (routeBlocks X) (routeBanks X)).trW = trW (routeTr κR) := rfl
  have e2 : wireCurrent X (routeBlocks X) w = transCurrent X w := rfl
  rw [e, e2]
  have e3 : ∀ W : Word, W.flatMap (𝒞).wl = (𝒞).flatW W := fun _ => rfl
  simp only [e3]
  cases bankOfCurrent X (trW (routeTr κR) (if inv then WordNode.dualWord ((𝒞).flatW (ws.word p))
    else (𝒞).flatW (ws.word p)) (transCurrent X w)) <;> rfl

/-- **The items of the source and the target of a map `β`**, by a machine. -/
def datumTrItemsP : Program TrItemsIn (List Item × List Item) trItemsInBits LegsB :=
  let node : Program TrItemsIn Item trItemsInBits itemBits := nodeItemP tiP false
  let wire : Program TrItemsIn Item trItemsInBits itemBits := wireItemP (tiW.fanout (constant _ BB false))
  let isB : Program TrItemsIn Bool trItemsInBits BB := (memNatProgram (bankWires X)).comp tiW
  ifProgram isB
    (ifProgram tiInv ((EvenProg.consP wire (singleProgram node)).fanout
        (EvenProg.consP node (singleProgram (wireItemP ((datumRotTargetP X).fanout (constant _ BB false))))))
      ((EvenProg.consP node (singleProgram wire)).fanout (singleProgram node)))
    (ifProgram tiInv ((EvenProg.consP wire (singleProgram node)).fanout
        (EvenProg.consP node (singleProgram (wireItemP (datumTransWireP X)))))
      ((EvenProg.consP node (singleProgram wire)).fanout (EvenProg.consP (wireItemP (datumTransWireP X)) (singleProgram node))))

theorem datumTrItemsP_run (ws : WordProgram) (p w : ℕ) (inv : Bool) :
    (datumTrItemsP X).run (ws, (p, (w, inv))) = trItemsOf X ws p w inv := by
  unfold trItemsOf
  by_cases hb : w ∈ bankWires X <;> cases inv <;>
    simp [datumTrItemsP, hb, datumRotTargetP_run, datumTransWireP_run, constant_run]

/-- **The source of the map `φ_ψ` of a detached tree**: the wire alone. -/
def datumDetSrcP : Program (RTree × (WordProgram × ℕ)) Word (prodBitEncoding rtreeBits (prodBitEncoding programBits NB))
    WB :=
  singleProgram (((projectSecond programBits NB).comp (projectSecond rtreeBits _)).fanout (constant _ BB false))

/-- **The programs of the kit of the values at the matrix of the datum.** -/
def datumKitPrograms (r : ℕ) : (recordKit X r).PlusPrograms where
  wire := wireP
  wire_run w := wireP_run X r w
  trItems := datumTrItemsP X
  trItems_run ws p w inv := by rw [datumTrItemsP_run, trItems_eq]
  detSrc := datumDetSrcP
  detSrc_run t ws w := by
    simp only [datumDetSrcP, singleProgram_run, Program.fanout_run, Program.comp_run, projectSecond_run, constant_run]
    exact (detachedMapR_src t ws w).symm

end SymPlGH.Paper.Section14Record
