module

public import SymPlGH.Paper.Section14PlusDiscFamilyBandGate
public import SymPlGH.Paper.Section14PlusDiscFamilyBandIds
public import SymPlGH.Paper.Section14PlusDiscFamilyBandFront
public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths
public import SymPlGH.Paper.Section14RecordPlusValuePieces

/-! The actual lifted letter and inside label in a band of listed letters. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)


open SymPlGH.Paper.StepsDiscs
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
variable {Cat ws} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}
  {l : H} {o vb : ℕ}

set_option quotPrecheck false
set_option hygiene false


variable {Xs : Word} {b : CExpr P.R.signature} {turn : ℕ × ℕ → ℕ → Prop}

local notation "𝐰𝐬" => Cat.plusProgram ws
local notation "𝐋" => inPC T X (𝐰𝐬)
local notation "𝐎" => outPC T X (𝐰𝐬)
local notation "𝐰" => WireMove T code act (𝐋) (𝐎) X (𝐰𝐬) passes ρ c y
local notation "𝐛" => WireBands T code act (𝐋) (𝐎) X (𝐰𝐬) passes ρ c y
local notation "𝐞" => FeedsTurn T code act (𝐋) (𝐎) X (𝐰𝐬) passes ρ c y turn
local notation "𝐢" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws Xs)
local notation "𝐣" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (WordNode.dualWord Xs))
local notation "𝐂" => CExpr.tensor (CExpr.identity (S := P.R.signature) (Cat.emptyAddr ws,false))
  (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Xs))
local notation "𝐈" => CExpr.tensor (𝐢) (𝐣)
local notation "𝐖" => CExpr.comp (𝐂) (.comp (𝐈) (.tensor (𝐢) (.tensor b (𝐣))))
local notation "𝐠" => topCL code act (𝐋) (𝐎) b
  ((y.drop (vb + nVars (𝐂) + nVars (𝐈))).take (nVars b)) (permLift ((𝐎) (𝐣)) l)
local notation "𝐝" => bandRightW (fun x => X.letterOf (dualLetter x)) Xs
local notation "𝐫" => leftLift T.σ (vd ++ (𝐝)) l

set_option maxHeartbeats 1200000 in
/-- At the i-th left slot the label acts at the lift of the suffix from i on.
The dual slot in the reversed string is carried unchanged. -/
theorem WireBands.bandGate_lift (h : 𝐛 l (𝐖) o vb) (hact : ∀ t, act t 1 = 1)
    (hl : Cat.Listed Xs) {vd : List (Fin P.R.letters)} (hb : CExpr.Typed X (𝐰𝐬) b [] vd)
    {fr : List ℕ} (hfr : FrontFeeds (𝐰𝐬) (𝐞) (𝐖) o fr)
    {g : RT.Perms} (hg : (𝐠) = g) {i : ℕ} {x : Letter} (hx : Xs[i]? = some x) :
    (∃ w, 𝐰 (o + 1 + 2*i, 0) w
        (moveAtEquiv g (T.lo (leftLift T.σ ((Xs.drop i).map X.letterOf) (𝐫)) (X.letterOf x))) ∧
        turn w (fr.getD i 0)) ∧
      (∃ w, 𝐰 (o + 1 + 2*i, 0) w 1 ∧ turn w (fr.getD (Xs.length + vd.length + (Xs.length-1-i)) 0)) := by
  have hs (t : ℕ) : runSrc (𝐰𝐬) b t = [] := List.length_eq_zero_iff.mp (hb.lengths t).1
  have ht (t : ℕ) : (runTgt (𝐰𝐬) b t).length = vd.length := (hb.lengths t).2
  obtain ⟨ed, ps, he⟩ := hb
  have hil : inLen (𝐰𝐬) b = 0 := (inLen_spec X (𝐰𝐬) b he).symm
  have ho : outLettersC X (𝐰𝐬) b = vd := (outLettersC_spec X (𝐰𝐬) b he).symm
  have hd : Cat.Listed (WordNode.dualWord Xs) := PlusCatalogue.listed_dual.mpr hl
  have hp : (Section14Composite.leafPorts Cat ws Xs).length = Xs.length := List.length_map _
  have hd' : (WordNode.dualWord Xs).length = Xs.length := by simp [WordNode.dualWord]
  have hw := h.bandGate hact (bandIds_empty Cat ws) (bandIds_single Cat ws Xs hl)
    (bandIds_free Cat ws _) (bandIds_free Cat ws _) (rotPos_ends Cat ws _) (rotPos_ends Cat ws _)
    ((bandIds_inLen Cat ws Xs hl).trans hp.symm) (fun t => (bandIds_tgt Cat ws Xs hl t).trans hp.symm)
    (fun t => (bandIds_tgt Cat ws _ hd t).trans (hd'.trans hp.symm)) hil hs (bandIds_zero Cat ws _) hfr ht i
    (hp.symm ▸ (List.getElem?_eq_some_iff.mp hx).1)
  have hdmap : outLettersC X (𝐰𝐬) (𝐣) = (𝐝) := by
    rw [bandIds_out Cat ws X _ hd, bandRightW_eq_reverse]
    simp [WordNode.dualWord, List.map_reverse, dualLetter, Function.comp_def]
  have hA : (T.word (inLettersC X (𝐰𝐬) (𝐢))
      (permLift ((𝐋) (𝐢)) (permLift ((𝐎) (.tensor b (𝐣))) l)))[i]? =
      some (T.lo (leftLift T.σ ((Xs.drop i).map X.letterOf) (𝐫)) (X.letterOf x)) := by
    simp only [inPC, outPC, bandIds_in Cat ws X Xs hl, outLettersC, ho, hdmap]
    exact band_word_get T X.letterOf Xs (𝐫) hx
  rw [hg, hA, hp] at hw
  exact hw

end SymPlGH.Paper.Section14Record
