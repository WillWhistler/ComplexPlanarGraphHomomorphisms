module

public import SymPlGH.Paper.Section14PlusWrapOwnPair
public import SymPlGH.Paper.Section14PlusWrapOwnIH
public import SymPlGH.Paper.Section14PlusDiscNodeStepJuxt
public import SymPlGH.Paper.Section14PlusDiscNodeStepParts
public import SymPlGH.Paper.Section14PlusC1BandSound

/-! # The lift of a cup through juxtaposition, tensor, application and composition -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {F : ℕ → ℕ → H → Prop} {l : H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat ws a))

variable {na nb : NodeParts P} {ca cb : List CupRow × List CupRow}

theorem BandPartsLift.tensor {x : H} {port : Option (Term Letter 𝐀)}
    (ha : BandPartsLift Cat ws T F na ca (permLift x l))
    (hb : BandPartsLift Cat ws T F nb cb l)
    (ho : (∀ d, nb.disc = some d → x = 𝐨 (d.term 𝐊)) ∧ (∀ b, nb.body = some b → x = 𝐨 (b.term 𝐊)))
    (hcs : ∀ b, na.body = some b → ∀ c ∈ ca.2, ∃ S, BCupB b c.1 S) :
    BandPartsLift Cat ws T F
      ⟨na.disc.bind fun da => nb.disc.map fun db =>
          .local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil)),
        na.body.bind fun ba => nb.body.map fun bb => ba.append bb, port⟩
      (cupPrefR [Step.tens_l] ca.1 ++ cupPrefR [Step.tens_r, Step.tens_l] cb.1,
        ca.2 ++ cupPrefR (tensRs ((na.body.map fun bd => bd.items.length).getD 0)) cb.2) l := by
  constructor
  · intro Δ hΔ
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
    obtain ⟨a,hda,b,hdb,rfl⟩ := hΔ
    rw [ho.1 b hdb] at ha
    exact (ha.1 a hda).pair (hb.1 b hdb)
  · intro B hB
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hB
    obtain ⟨a,hba,b,hbb,rfl⟩ := hB
    simp only [hba, Option.map_some, Option.getD_some]
    rw [ho.2 b hbb] at ha
    exact BandRowLift.append (hcs a hba) (ha.2 a hba) (hb.2 b hbb)

theorem compParts_bandLift (na : NodeParts P) (hb : BandPartsLift Cat ws T F nb cb l) :
    BandPartsLift Cat ws T F (compParts Cat ws na nb)
      (cupPrefR [Step.compR] cb.2, cupPrefR [Step.tens_l] (cupPrefR [Step.compR] cb.2)) l := by
  unfold compParts
  rcases ha : na.port with _ | t <;> rcases hbb : nb.body with _ | b
  any_goals (simp [BandPartsLift]; done)
  dsimp only
  split_ifs
  · apply BandPartsLift.discParts
    intro c hc
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
    exact hb.2 b hbb u hu
  · simp [BandPartsLift]

open Classical in
theorem regroupParts_bandLift (U : Option (List Item))
    (ha : BandPartsLift Cat ws T F na ca l) (hb : BandPartsLift Cat ws T F nb cb l) :
    let cs := match na.disc, nb.port, U with
      | some Δ, some t, some u => if t.atoms = 0 ∧ GapsOK Cat ws Δ u then ca.1 else cupPrefR [Step.compR] cb.2
      | _, _, _ => cupPrefR [Step.compR] cb.2
    BandPartsLift Cat ws T F (regroupParts Cat ws na nb U) (cs, cupPrefR [Step.tens_l] cs) l := by
  unfold regroupParts
  rcases hd : na.disc with _ | d <;> rcases ht : nb.port with _ | t <;> rcases U with _ | u <;> dsimp only
  all_goals try exact compParts_bandLift na hb
  split_ifs
  · exact BandPartsLift.discParts (ha.1 d hd)
  · exact compParts_bandLift na hb


variable {K : RecordKit} {r : Record} {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {i o a b : ℕ}

local notation "𝐈" => Record.BandLiftAt Cat K r leg cands T
local notation "𝐋" => BandPartsLift Cat r.program T (bandTLift Cat K r T)
local notation "𝐍" => Record.partsAt' Cat leg cands K r
local notation "𝐞" => Record.bandRows Cat K r leg cands
local notation "𝐩" p:arg => Record.childOff Cat K r i [p] o


set_option maxHeartbeats 1500000 in
theorem Record.bandLiftAt_juxt (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (he : r.exprs[i]? = some (.juxt a b)) (hw : WrapNodeAt Cat K r i o)
    (hs : Record.BandSoundAt Cat K r leg cands a (𝐩 Step.tens_l))
    (ha : 𝐈 a (𝐩 Step.tens_l)) (hb : 𝐈 b (𝐩 Step.tens_r)) : 𝐈 i o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hai,hbi,hx⟩ := Record.xAt_juxt hw he
  have hwa := (Record.childAt Cat K r hw he .juxtL).2
  have hwb := (Record.childAt Cat K r hw he .juxtR).2
  have ho := Record.bandRightOut T HD hnc hrot hS (hbi.trans hi) hwb
  intro j v l hp
  rw [hx] at hp
  rw [Record.childOff_tens_l hx] at ha
  rw [Record.childOff_tens_r hx] at hb
  have hA := ha _ _ _ hp.tens_l
  have hB := hb _ _ _ hp.tens_r
  change 𝐋 (𝐍 i) (𝐞 i o) l
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.bandRows, dite_eq_left hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  simp only [nodeParts, Record.envParts', dite_eq_left hai, dite_eq_left hbi, ite_eq_left hai, ite_eq_left hbi]
  refine BandPartsLift.tensor (na := 𝐍 a) (nb := 𝐍 b) ?_ ?_ ho ?_
  · rw [Record.childOff_tens_l hx]
    exact hA
  · rw [Record.childOff_tens_r hx]
    exact hB
  · intro B hB c hc
    obtain ⟨S,hS,-⟩ := (hs hwa).2 B hB c hc
    exact ⟨S,hS⟩

set_option maxHeartbeats 1500000 in
theorem Record.bandLiftAt_mtensor (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (he : r.exprs[i]? = some (.mtensor a b)) (hw : WrapNodeAt Cat K r i o)
    (hs : Record.BandSoundAt Cat K r leg cands a (𝐩 Step.tens_l))
    (ha : 𝐈 a (𝐩 Step.tens_l)) (hb : 𝐈 b (𝐩 Step.tens_r)) : 𝐈 i o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hai,hbi,hx⟩ := Record.xAt_mtensor hw he
  have hwa := (Record.childAt Cat K r hw he .mtensorL).2
  have hwb := (Record.childAt Cat K r hw he .mtensorR).2
  have ho := Record.bandRightOut T HD hnc hrot hS (hbi.trans hi) hwb
  intro j v l hp
  rw [hx] at hp
  rw [Record.childOff_tens_l hx] at ha
  rw [Record.childOff_tens_r hx] at hb
  have hA := ha _ _ _ hp.tens_l
  have hB := hb _ _ _ hp.tens_r
  change 𝐋 (𝐍 i) (𝐞 i o) l
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.bandRows, dite_eq_left hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  simp only [nodeParts, Record.envParts', dite_eq_left hai, dite_eq_left hbi, ite_eq_left hai, ite_eq_left hbi]
  refine BandPartsLift.tensor (na := 𝐍 a) (nb := 𝐍 b) ?_ ?_ ho ?_
  · rw [Record.childOff_tens_l hx]
    exact hA
  · rw [Record.childOff_tens_r hx]
    exact hB
  · intro B hB c hc
    obtain ⟨S,hS,-⟩ := (hs hwa).2 B hB c hc
    exact ⟨S,hS⟩

set_option maxHeartbeats 1500000 in
theorem Record.bandLiftAt_apply (he : r.exprs[i]? = some (.apply b a)) (hw : WrapNodeAt Cat K r i o)
    (hm : 𝐈 b (𝐩 Step.compR)) : 𝐈 i o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hai,hbi,hx⟩ := Record.xAt_apply hw he
  intro j v l hp
  rw [hx] at hp
  have ho : 𝐩 Step.compR = o + leafCount (Record.xAt Cat K r a) := by
    simp [Record.childOff, hx, compressedBase]
  have hM := hm _ _ _ (ho ▸ hp.compR)
  change 𝐋 (𝐍 i) (𝐞 i o) l
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.bandRows, dite_eq_left hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  simp only [nodeParts, Record.envParts', dite_eq_left hbi, ite_eq_left hai, ite_eq_left hbi]
  exact compParts_bandLift (nb := 𝐍 b) (cb := 𝐞 b (𝐩 Step.compR)) (𝐍 a) hM

set_option maxHeartbeats 1500000 in
theorem Record.bandLiftAt_mcomp (he : r.exprs[i]? = some (.mcomp a b)) (hw : WrapNodeAt Cat K r i o)
    (ha : 𝐈 a (𝐩 Step.compL)) (hb : 𝐈 b (𝐩 Step.compR)) : 𝐈 i o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hai,hbi,hx⟩ := Record.xAt_mcomp hw he
  intro j v l hp
  rw [hx] at hp
  have hoL : 𝐩 Step.compL = o := by simp [Record.childOff, hx, compressedBase]
  have hoR : 𝐩 Step.compR = o + leafCount (Record.xAt Cat K r a) := by
    simp [Record.childOff, hx, compressedBase]
  have hA := ha _ _ _ (hoL ▸ hp.compL)
  have hB := hb _ _ _ (hoR ▸ hp.compR)
  change 𝐋 (𝐍 i) (𝐞 i o) l
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.bandRows, dite_eq_left hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  simp only [nodeParts, Record.envParts', dite_eq_left hai, dite_eq_left hbi, ite_eq_left hai, ite_eq_left hbi]
  exact regroupParts_bandLift (na := 𝐍 a) (nb := 𝐍 b) (ca := 𝐞 a (𝐩 Step.compL)) (cb := 𝐞 b (𝐩 Step.compR))
    ((r.exprLegs K b).map Prod.snd) hA hB



end SymPlGH.Paper.Section14Record
