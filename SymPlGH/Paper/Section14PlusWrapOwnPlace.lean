module

public import SymPlGH.Paper.Section14PlusWrapOwnIH
public import SymPlGH.Paper.Section14PlusC1BandSound
public import SymPlGH.Paper.Section14PlusDiscNodeStepKinds
public import SymPlGH.Paper.Section14PlusDiscFamilyEntCupSuffix
public import SymPlGH.Paper.Section14PlusDiscRotateSim
public import SymPlGH.Paper.Section14PlusDiscRotPortsPlus
public import SymPlGH.Paper.Section14PlusLiftFacts

/-! # The lifts of the band rows at a cup placed in the front of a disc -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m i o p a n : ℕ}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐅" => bandTLift Cat K r T
local notation "𝐓" => Record.plusD Cat K r
local notation "𝐈" => Record.BandLiftAt Cat K r leg cands T
local notation "𝐋" => BandPartsLift Cat r.program T (𝐅)
local notation "𝐍" => Record.partsAt' Cat leg cands K r
local notation "𝐞" => Record.bandRows Cat K r leg cands
local notation "𝐩" => Record.childOff Cat K r i [Step.compL] o
local notation "𝐜" => Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o

set_option maxHeartbeats 1000000 in
/-- In the original text the new cup sits to the left of the identities of the suffix.
Their output permutation gives the right lift of the cup. -/
theorem Record.bandLiftAt_placeCup
    (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
    (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (he : r.exprs[i]? = some (.placeCup p a n)) (hw : WrapNodeAt Cat K r i o)
    (hs : Record.BandSoundAt Cat K r leg cands a (𝐩)) (ha : 𝐈 a (𝐩)) : 𝐈 i o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hai, c, hc, hx⟩ := Record.xAt_placeCup hw he
  have hwa := (Record.childAt Cat K r hw he .placeCup).2
  have ho : 𝐩 = o := by simp [Record.childOff,hx,compressedBase]
  intro iT vbT lT hp
  rw [hx] at hp
  have hchild := ha _ _ _ (ho ▸ hp.compL)
  change 𝐋 (𝐍 i) (𝐞 i o) lT
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.bandRows, dite_eq_left hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  simp only [nodeParts, Record.envParts', dite_eq_left hai, ite_eq_left hai, hc]
  rcases hda : (𝐍 a).disc with _ | da
  · exact BandPartsLift.empty _
  obtain ⟨hv,hpl,hn,hX⟩ := Record.placeCup_allowed HD hnc hS i p a n he c da hc hda
  obtain ⟨hf,hw'⟩ := Record.placeCup_front_split HD hnc hS he hc hda
  have hd := ((Record.partsAt'_letters HD hnc hrot hS (hai.trans hi)).1 da hda).2.1
  have hl := cupBlocks_listed Cat r.program (pws_listedW Cat r.program HD.pieces.listed) p (Record.gapPlan Cat K r)
  apply BandPartsLift.of_disc
  refine BandRowLift.place HD.pieces hσ hv hd hpl hn hX hl ?_ (hchild.1 da hda) hw' ?_
  · intro u hu
    obtain ⟨S,hS',-⟩ := (hs hwa).1 da hda u hu
    exact ⟨S,hS'⟩
  · intro st _
    have hpos := hp.compR.tens_r.tens_l
    rw [outPC_idPorts] at hpos
    have hsuffix : (Disc.front 𝐊 da).drop (discLetters Cat r.program c.1).length =
        discLetters Cat r.program c.2 := by rw [hf,List.drop_left]
    rw [hsuffix]
    simp only [Record.childOff,hx,compressedBase]
    exact ⟨_,_,_,_,hpos,rfl⟩


end SymPlGH.Paper.Section14Record
