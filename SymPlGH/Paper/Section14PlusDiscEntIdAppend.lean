module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntFront
public import SymPlGH.Paper.Section14PlusDiscFamilyEntShift
public import SymPlGH.Paper.Section14PlusDiscLeafIdent

/-!
# The typed letters of identities of ports read at a construction followed by the rest (Section 14.10, Lemma 14.47)

A construction (C1) `B` with cups placed in the front of a construction `b` is read in the disc of the root followed
by the rest `Bpost` of its segment, the right lift of the segment before the rest being the right lift of the whole moved
by the output permutation of the rest. The lifted word of the front of the whole at the right lift of the whole begins
with the lifted word of the front of `B` at the right lift of the segment, and a cup keeps the lifted letters of the old
front at their moved places (`BodyInsAt.typed_slot`). So identities of ports whose string is the front of `b`, standing
in `D⁺` at the right lift of the segment, have their typed letters at their images, when the letter map reads their
letters at the moved places of the target of the whole (`Record.entSim_idPorts_bodyInsAt_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {U : ℕ × ℕ → Prop}
  {Δr : Disc Letter (Section14Composite.Piece P)}
  {ps : List (ℕ × Bool)} {o oD iD vD : ℕ} {dimE : ℕ → ℕ} {σ : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐅" δ:arg => flatten Cat r.program ((δ).term 𝐊)
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext extMap T 𝐢 𝐨 P.X U Δr

/-- **Identities of ports at a construction read inside the construction followed by the rest of its segment.** -/
theorem Record.entSim_idPorts_bodyInsAt_append
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {b Bimg Bpost : Body Letter (Section14Composite.Piece P)} (hi : BodyInsAt 𝐊 b Bimg σ)
    (hpiece : PieceHyps Cat r.program dimE) (hv : (Bimg.append Bpost).Valid 𝐊)
    (hd : PartsDen Cat r.program ((Bimg.append Bpost).term 𝐊)) {lD : H}
    (hp : PosAtL 𝐨 1 𝐜𝐃 (𝐅 (Bimg.append Bpost)) oD iD vD lD) (hw : Cat.pws r.program ps = b.front 𝐊)
    (hm : ∀ (x : ℕ × ℕ) j, o ≤ x.1 → identsLetter (portLens 𝐖 ps) (x.1 - o) x.2 = some j → U x →
      ((runTgt 𝐖 (𝐅 (Bimg.append Bpost)) oD)[σ j]?).map Prod.fst = some (𝐌 x)) :
    𝐄𝐒 (Cat.idPorts r.program ps) o (permLift (𝐨 (𝐅 Bpost)) lD) := by
  refine Record.entSim_idPorts_of_entry fun x j h1 h2 hx a ha => ?_
  rw [hw] at ha
  have hj : j < (b.front 𝐊).length := by
    simpa only [LiftedLetters.length_word, List.length_map] using (List.getElem?_eq_some_iff.mp ha).1
  have hs := BodyInsAt.typed_slot T P.X.letterOf hσ hi (permLift (𝐨 (𝐅 Bpost)) lD) hj
  have hsl := (hi.slot hj).1
  obtain ⟨ht, -, hf⟩ := Body.term_typed 𝐊 _ hv
  have ho := (flatten_letters hpiece ht hd).2
  rw [hf, Body.front_append] at ho
  have hvB := Body.valid_append_right_leaf Bimg Bpost hv
  have hdB := partsDen_append_right Bimg Bpost hd
  obtain ⟨htB, -, hfB⟩ := Body.term_typed 𝐊 Bpost hvB
  have hoB := (flatten_letters hpiece htB hdB).2
  rw [hfB] at hoB
  have hout : 𝐨 (𝐅 Bpost) = wordPerm T.σ ((Bpost.front 𝐊).map P.X.letterOf) := by
    unfold outPC; rw [hoB]
  apply posAtL_typed_target hp ho (hm x j h1 h2 hx)
  have hlen : σ j < (T.word ((Bimg.front 𝐊).map P.X.letterOf)
      (leftLift T.σ ((Bimg.front 𝐊).map P.X.letterOf) (permLift (𝐨 (𝐅 Bpost)) lD))).length := by
    simpa only [LiftedLetters.length_word, List.length_map] using hsl
  have hll : leftLift T.σ ((Bimg.front 𝐊 ++ Bpost.front 𝐊).map P.X.letterOf) lD =
      leftLift T.σ ((Bimg.front 𝐊).map P.X.letterOf) (permLift (𝐨 (𝐅 Bpost)) lD) := by
    rw [hout]
    simp only [leftLift, permLift, List.map_append, wordPerm_append, mul_inv_rev, mul_assoc]
  rw [hll, List.map_append, LiftedLetters.word_append, List.getElem?_append_left hlen]
  exact hs.trans ha

end SymPlGH.Paper.Section14Record
