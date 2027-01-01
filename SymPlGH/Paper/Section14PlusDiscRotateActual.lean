module

public import SymPlGH.Paper.Section14PlusDiscRotateSimS
public import SymPlGH.Paper.Section14PlusDiscFamilySyncWrap
public import SymPlGH.Paper.Section14PlusDiscFamilyFrontRun
public import SymPlGH.Paper.Section14PlusDiscFamilyInsSeq
public import SymPlGH.Paper.Section14CompositeNodesValid

/-!
# The wraps of a rotation after the cups placed later (Section 14.10, Lemma 14.47)

After the cups placed later, the wraps of a rotation are the image `Gf` of the wraps under a history of cups placed past
the paired parts (`DiscAfterE`): every wrap stays a wrap with cups placed in the disc it wraps, and cups may stand
beside the discs on their right (`FrontSync`). The cup letters and left identities keep their places, the right
identities move to the places the history gives (`DiscAfterE.wrapAt`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

section Seg

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat ws
local notation "𝔻" => Disc Letter (Section14Composite.Piece P)
local notation "𝐗" it:arg => WordNode.dualWord (discLetters Cat ws [it])

/-- **The wrap number `k` from the outside** of the wraps of `Δ` by `c` starts at the letter `(ls.take k).sum` of the
front, `ls` the letter counts of the wraps. -/
theorem frontSeg_wrapItems_at (Δ : 𝔻) : ∀ (c : List Item) (k : ℕ), k < c.length → ∃ it, c.reverse[k]? = some it ∧
    FrontSeg 𝐊 (wrapItems Cat ws Δ c) (p36WrapSteps k)
      (.wrap [] (𝐗 it) (.ident (𝐗 it)) (wrapItems Cat ws Δ (c.take (c.length - 1 - k))))
      ((rotateLens Cat ws c).take k).sum := by
  intro c
  induction c using List.reverseRecOn with
  | nil => intro k hk; simp at hk
  | append_singleton l it ih =>
    intro k hk
    rw [wrapItems_snoc]
    cases k with
    | zero =>
      refine ⟨it, by simp, ?_⟩
      simpa [p36WrapSteps, List.take_append_of_le_length (le_refl _)] using FrontSeg.self (K := 𝐊)
        (Disc.wrap [] (𝐗 it) (.ident (𝐗 it)) (wrapItems Cat ws Δ l))
    | succ k =>
      simp only [List.length_append, List.length_singleton] at hk
      obtain ⟨it', hit', h⟩ := ih k (by omega)
      refine ⟨it', by simpa using hit', ?_⟩
      have h1 : l.length + 1 - 1 - (k + 1) = l.length - 1 - k := by omega
      have h2 := FrontSeg.wrap (K := 𝐊) [] (𝐗 it) (.ident (𝐗 it)) h
      rw [rotateLens_snoc, List.take_succ_cons, List.sum_cons, ← length_itemX]
      simpa only [p36WrapSteps, List.length_append, List.length_singleton, h1, List.cons_append, List.nil_append,
        List.take_append_of_le_length (show l.length - 1 - k ≤ l.length by omega)] using h2

theorem front_wrapItems_length (Δ : 𝔻) (c : List Item) :
    ((wrapItems Cat ws Δ c).front 𝐊).length = 2 * (rotateLens Cat ws c).sum + (Δ.front 𝐊).length := by
  rw [wrapItems_front]
  have := length_take_wrapLetters Cat ws c c.length
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp [rotateLens_length])] at this
  have hw : (wrapWord Cat ws c).length = (rotateLens Cat ws c).sum := this
  rw [wrapWord_eq_dual] at hw
  simp only [List.length_append]
  have : (discLetters Cat ws c).length = (WordNode.dualWord (discLetters Cat ws c)).length := by
    simp [WordNode.dualWord]
  omega

end Seg

section Arms

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {cD : CExpr P.R.signature} {yT yD : List (Fin d)}
  {oD iD vb vbD u : ℕ} {l : H} {J : CExpr P.R.signature} {c₁ : List Item}
  {da Gf : Disc Letter (Section14Composite.Piece P)} {E0 E : List LetterEntry} {σM : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐫" => rotTop code act 𝐢 𝐨
local notation "𝐦" => armMove T code act 𝐢 𝐨 P.X 𝐖
local notation "𝐰'" => WireMove T code act 𝐢 𝐨 P.X 𝐖 passes 1 cD yD
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐗" it:arg => WordNode.dualWord (discLetters Cat ws [it])
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐩𝐬" => Cat.ports ws c₁
local notation "𝐐" => Cat.idPorts ws (dualPorts 𝐩𝐬)
local notation "𝐏" => Cat.idPorts ws 𝐩𝐬
local notation "𝐥𝐬" => rotateLens Cat ws c₁
local notation "𝐅𝐜" => flatten Cat ws (Disc.term 𝐊 (wrapItems Cat ws da c₁))

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)

include hσ in
/-- **The arm of a letter of the dual ports at the wraps after the cups placed later**: with `Gf` the image of the
wraps under the history `σM`, the cup letter of the wrap of the letter `j` reaches its left identity with the move of
the arm in the expansion, the left identity stands at the place `j` of the target of `Gf`, and the right identity of
the letter `|Y| - 1 - j` at the place `σM` gives to its old place, reached from the cup letter with move `1`. -/
theorem rotate_arm_actual (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hW : Cat.WordsListed ws)
    (hD : DiscAfterE 𝐊 isDiscL splitAtL cutAtL u (wrapItems Cat ws da c₁) E0 Gf E σM)
    (hv : (wrapItems Cat ws da c₁).Valid 𝐊) (hu : 𝐥𝐬.sum ≤ u)
    (hvG : Gf.Valid 𝐊) (hdG : PartsDen Cat ws (Gf.term 𝐊))
    (hpG : PosAtL 𝐨 1 cD (𝐅 Gf) oD iD vbD l)
    (hda : inLen 𝐖 (𝐅 da) = 0) (hJo : 𝐨 (𝐅 da) = 𝐨 J)
    (htop : 𝐫 J yT (vb + nVars 𝐐) (permLift (𝐨 𝐏) l) = 𝐫 (𝐅 da) yD vbD (permLift (𝐨 𝐏) l))
    (j : ℕ) (hj : j < 𝐥𝐬.sum) :
    𝐰' (rotateKey 𝐅𝐜 𝐥𝐬 oD j) (rotateLeft 𝐅𝐜 𝐥𝐬 oD j) (𝐦 𝐐 (.tensor J 𝐏) l yT vb j) ∧
    ((runTgt 𝐖 (𝐅 Gf) oD).map Prod.fst)[j]? = some (rotateLeft 𝐅𝐜 𝐥𝐬 oD j) ∧
    ∃ z, ((runTgt 𝐖 (𝐅 Gf) oD).map Prod.fst)[σM (𝐥𝐬.sum + (da.front 𝐊).length + (𝐥𝐬.sum - 1 - j))]? = some z ∧
      𝐰' (rotateKey 𝐅𝐜 𝐥𝐬 oD j) z 1 := by
  obtain ⟨hk, hlo, hhi, hu'⟩ := lensSplit_active hj
  rw [rotateLens_length] at hk
  obtain ⟨it, hit, hseg⟩ := frontSeg_wrapItems_at Cat ws da c₁ _ hk
  obtain ⟨it2, hit2, hsub⟩ := wrapItems_sub Cat ws da c₁ _ hk
  rw [hit] at hit2; cases hit2
  have hX := itemX_listed Cat ws hW it
  have hlk := rotateLens_getD Cat ws hit
  have huX : (lensSplit 𝐥𝐬 j).2 < (𝐗 it).length := by rw [length_itemX, ← hlk]; omega
  have hik : (𝐥𝐬.take (lensSplit 𝐥𝐬 j).1).sum ≤ u := by omega
  obtain ⟨Pw, b, υ, hsync, hb, hedges, -⟩ := hD.wrapAt hv hseg hik
  obtain ⟨t', hw⟩ := hsync.posAtL code hact hone hσ hdG hpG
  rw [wrapItems_base da c₁ _ hk.le, wrapItems_lift hσ hW da c₁ _ hk.le] at hw
  have hfb : FamDiscAt Gf (Pw ++ [Step.compR, Step.compR, Step.tens_r, Step.tens_l]) b :=
    FamDiscAt.trans' hsync.seg.fam (FamDiscAt.wrap FamDiscAt.self)
  have hdb := hfb.partsDen hdG
  have hbl := BendsListed.of_targets Cat (t := b.term 𝐊) (fun x hx => (hdb.1 x hx).2.2)
  have hag := DiscIns.agree (code := code) (d := d) hact hone hσ hb.forget hbl
  have hb0 : inLen 𝐖 (𝐅 b) = 0 := by
    rw [← length_inLettersC P.X, ← hag.input, length_inLettersC, wrapItems_inLen Cat ws da hda]
  obtain ⟨h1, h2⟩ := plainWrap_wirePoints (T := T) (code := code) (inProgram := 𝐢) (X := P.X) (passes := passes)
    (y := yD) hact hX hw hb0 huX
  have hkey : rotateKey 𝐅𝐜 𝐥𝐬 oD j = (compressedBase 𝐅𝐜 (p36WrapSteps (lensSplit 𝐥𝐬 j).1) oD +
      leafCount (𝐈 []) + 2 * (lensSplit 𝐥𝐬 j).2, 0) := by
    rw [rotateKey, compressedBase_append_of _ _ _ _ _ hsub, compressedBase_plainWrap_cup]
  have hleft : rotateLeft 𝐅𝐜 𝐥𝐬 oD j = (compressedBase 𝐅𝐜 (p36WrapSteps (lensSplit 𝐥𝐬 j).1) oD +
      leafCount (CExpr.tensor (𝐈 []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (𝐗 it)))) +
      leafCount (CExpr.tensor (𝐈 (𝐗 it)) (𝐈 (dualStr 𝐊 (𝐗 it)))) + (lensSplit 𝐥𝐬 j).2, 0) := by
    rw [rotateLeft, compressedBase_append_of _ _ _ _ _ hsub, compressedBase_plainWrap_left]
  have hbase : compressedBase (𝐅 Gf) Pw oD = compressedBase 𝐅𝐜 (p36WrapSteps (lensSplit 𝐥𝐬 j).1) oD :=
    hsync.base oD
  have hvw := hsync.seg.fam.valid hvG
  have hdw := hsync.seg.fam.partsDen hdG
  have hflen : ∀ o', (runTgt 𝐖 (𝐅 b) o').length = (b.front 𝐊).length := fun o' => hfb.front_length hvG hdG o'
  refine ⟨?_, ?_, ?_⟩
  · -- the arm move
    have hs : Cat.pws ws (dualPorts 𝐩𝐬) = (c₁.reverse.take (lensSplit 𝐥𝐬 j).1).flatMap (fun it => 𝐗 it) ++ 𝐗 it ++
        (c₁.reverse.drop ((lensSplit 𝐥𝐬 j).1 + 1)).flatMap (fun it => 𝐗 it) := by
      rw [pws_dualPorts_wrapWord, wrapWord_split Cat ws hit]
    obtain ⟨hQ, hP⟩ := rotArm_port_words Cat ws T hσ 𝐩𝐬 hs
    have hB : 𝐨 (𝐅 b) =
        (wordPerm T.σ (((c₁.reverse.drop ((lensSplit 𝐥𝐬 j).1 + 1)).flatMap (fun it => 𝐗 it)).map P.X.letterOf))⁻¹ *
          𝐨 J * wordPerm T.σ (((c₁.reverse.drop ((lensSplit 𝐥𝐬 j).1 + 1)).flatMap (fun it => 𝐗 it)).map P.X.letterOf) := by
      rw [← hag.output, wrapItems_out hσ hW da, wrapWord_take Cat ws c₁ _ hk, hJo]
    have hjU : j = (((c₁.reverse.take (lensSplit 𝐥𝐬 j).1).flatMap (fun it => 𝐗 it)).map P.X.letterOf).length +
        (lensSplit 𝐥𝐬 j).2 := by
      rw [List.length_map, length_take_wrapLetters]; omega
    have htop' : topCL code act 𝐢 𝐨 J ((yT.drop (vb + nVars 𝐐)).take (nVars J)) (permLift (𝐨 𝐏) l) =
        topCL code act 𝐢 𝐨 (𝐅 b)
          ((yD.drop (vbD + nVars (CExpr.tensor (𝐈 []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (𝐗 it)))) +
            nVars (CExpr.tensor (𝐈 (𝐗 it)) (𝐈 (dualStr 𝐊 (𝐗 it)))) + nVars (𝐈 (𝐗 it)))).take (nVars (𝐅 b)))
          (permLift (𝐨 (𝐈 (dualStr 𝐊 (𝐗 it))))
            (permLift (wordPerm T.σ (((c₁.reverse.take (lensSplit 𝐥𝐬 j).1).flatMap (fun it => 𝐗 it)).map
              P.X.letterOf))⁻¹ l)) := by
      rw [← hag.top]
      change 𝐫 J yT (vb + nVars 𝐐) (permLift (𝐨 𝐏) l) = 𝐫 _ yD _ _
      rw [wrapItems_top hσ code act hact hone hW da yD, wrapWord_take Cat ws c₁ _ hk, htop,
        rotOut_D T P.X hσ hX, hP]
      have hv' : vbD + nVars (CExpr.tensor (𝐈 []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (𝐗 it)))) +
          nVars (CExpr.tensor (𝐈 (𝐗 it)) (𝐈 (dualStr 𝐊 (𝐗 it)))) + nVars (𝐈 (𝐗 it)) = vbD := by
        simp [nVars, CExpr.varKinds]
      rw [hv']
      congr 1
      simp [permLift, mul_assoc]
    have he := rotArm_eq T code act P.X 𝐖 hact hQ (bandIds_in Cat ws P.X _ hX) hP (rotOut_D T P.X hσ hX) hB rfl
      (Occless.occFree (occless_idPorts Cat ws _)) (Occless.occFree (occless_idPorts Cat ws _))
      (by rw [List.length_map]; exact huX) htop'
    have he' := (congrArg (𝐦 𝐐 (.tensor J 𝐏) l yT vb) hjU).trans he
    rw [he', hkey, hleft]
    exact h1
  · -- the left identity at its place
    have hget := hsync.seg.get hvG hdG oD (lensSplit 𝐥𝐬 j).2 (by simp [Disc.front]; omega)
    rw [hbase, show (𝐥𝐬.take (lensSplit 𝐥𝐬 j).1).sum + (lensSplit 𝐥𝐬 j).2 = j by omega] at hget
    rw [hleft, List.getElem?_map, hget,
      runTgt_plainWrap, List.getElem?_append_left (by rw [bandIds_tgt Cat ws _ hX]; exact huX),
      ← List.getElem?_map, idLeaf_tgt_at hX _ huX]
  · -- the right identity at the place the history gives
    have hXd : Cat.Listed (dualStr 𝐊 (𝐗 it)) := by rw [dualStr_eq, PlusCatalogue.listed_dual]; exact hX
    have hdl : (dualStr 𝐊 (𝐗 it)).length = (𝐗 it).length := by rw [dualStr_eq]; simp [WordNode.dualWord]
    obtain ⟨-, hR⟩ := hedges ((𝐗 it).length - 1 - (lensSplit 𝐥𝐬 j).2) (by omega)
    have hrl : rotateLens Cat ws (c₁.take (c₁.length - 1 - (lensSplit 𝐥𝐬 j).1)) =
        𝐥𝐬.drop ((lensSplit 𝐥𝐬 j).1 + 1) := by
      set t := (lensSplit 𝐥𝐬 j).1 with ht
      have hN : c₁.length - (c₁.length - 1 - t) = t + 1 := by omega
      simp only [rotateLens, List.map_take, List.reverse_take, List.length_map, hN]
    have ha := front_wrapItems_length Cat ws da (c₁.take (c₁.length - 1 - (lensSplit 𝐥𝐬 j).1))
    rw [hrl] at ha
    have hsplit := List.sum_take_add_sum_drop 𝐥𝐬 (lensSplit 𝐥𝐬 j).1
    have hdrop : (𝐥𝐬.drop (lensSplit 𝐥𝐬 j).1).sum = 𝐥𝐬.getD (lensSplit 𝐥𝐬 j).1 0 +
        (𝐥𝐬.drop ((lensSplit 𝐥𝐬 j).1 + 1)).sum := by
      have hk' : (lensSplit 𝐥𝐬 j).1 < 𝐥𝐬.length := by rw [rotateLens_length]; exact hk
      rw [List.drop_eq_getElem_cons hk', List.sum_cons, List.getD_eq_getElem _ _ hk']
    rw [length_itemX] at huX
    have hidx : 𝐥𝐬.sum + (da.front 𝐊).length + (𝐥𝐬.sum - 1 - j) =
        (𝐥𝐬.take (lensSplit 𝐥𝐬 j).1).sum + ((𝐗 it).length +
          ((wrapItems Cat ws da (c₁.take (c₁.length - 1 - (lensSplit 𝐥𝐬 j).1))).front 𝐊).length +
          ((𝐗 it).length - 1 - (lensSplit 𝐥𝐬 j).2)) := by
      rw [ha, length_itemX]; omega
    rw [hidx, hR]
    have hget := hsync.seg.get hvG hdG oD ((𝐗 it).length + (b.front 𝐊).length + ((𝐗 it).length - 1 - (lensSplit 𝐥𝐬 j).2))
      (by simp [Disc.front, length_itemX] at *; omega)
    rw [hbase] at hget
    refine ⟨_, ?_, by rw [hkey]; exact h2⟩
    rw [List.getElem?_map, hget, runTgt_plainWrap,
      List.getElem?_append_right (by rw [bandIds_tgt Cat ws _ hX]; omega), bandIds_tgt Cat ws _ hX,
      List.getElem?_append_right (by rw [hflen]; omega), hflen, ← List.getElem?_map,
      show (𝐗 it).length + (b.front 𝐊).length + ((𝐗 it).length - 1 - (lensSplit 𝐥𝐬 j).2) - (𝐗 it).length -
        (b.front 𝐊).length = (𝐗 it).length - 1 - (lensSplit 𝐥𝐬 j).2 by omega,
      idLeaf_tgt_at hXd _ (by rw [hdl]; rw [length_itemX]; omega)]

end Arms

section Assembly

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}
  {o i vb oD iD vbD u : ℕ} {l : H} {J : CExpr P.R.signature} {c₁ c₂ : List Item}
  {da Gf FJ : Disc Letter (Section14Composite.Piece P)} {E0 E : List LetterEntry} {pJ : List Step}
  {rs : List (ℕ × Bool)} {σ τa : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐫" => rotTop code act 𝐢 𝐨
local notation "𝐰'" => WireMove T code act 𝐢 𝐨 P.X 𝐖 passes 1 cD yD
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐰" w:arg => wordPerm T.σ (List.map P.X.letterOf w)
local notation "𝐩𝐬" => Cat.ports ws c₁
local notation "𝐫𝐬" => Cat.ports ws c₂
local notation "𝐔" => Cat.cupPorts ws (dualPorts 𝐩𝐬)
local notation "𝐐" => Cat.idPorts ws (dualPorts 𝐩𝐬)
local notation "𝐏" => Cat.idPorts ws 𝐩𝐬
local notation "𝐋" => CExpr.tensor 𝐐 (.tensor J 𝐏)
local notation "𝐙" => CExpr.tensor (Cat.capPorts ws 𝐩𝐬) (Cat.idPorts ws (𝐫𝐬 ++ 𝐩𝐬))
local notation "𝐄" => CExpr.comp 𝐔 (.comp 𝐋 𝐙)
local notation "𝐥𝐬" => rotateLens Cat ws c₁
local notation "𝐅𝐜" => flatten Cat ws (Disc.term 𝐊 (wrapItems Cat ws da c₁))
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat ws (Cat.pws ws 𝐩𝐬)
local notation "𝐙'" => CExpr.tensor (Cat.idPorts ws []) (.tensor (Cat.capPorts ws 𝐪𝐬) (Cat.idPorts ws rs))
local notation "𝐃" => CExpr.comp (𝐅 Gf) 𝐙'
local notation "𝐨𝐌" => o + leafCount 𝐔
local notation "𝐯𝐌" => vb + nVars 𝐔
local notation "𝐧" => (portLens 𝐖 𝐩𝐬).sum
local notation "𝐦" => (runTgt 𝐖 J (𝐨𝐌 + leafCount 𝐐)).length
local notation "𝐨'" => oD + leafCount (𝐅 Gf) + 1
local notation "𝐒𝐌" => tensorσ (2 * 𝐧) (2 * 𝐧) id σ

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)

include hσ in
/-- **A rotation simulated by its disc after the cups placed later.** The written-out disc is the pairing
`F ; (1 ⊗ cap ⊗ 1_rs)` with `F` the image `Gf` of the wraps under the history `tensorσ (2n) (2n) id σ` of cups placed
past the paired parts; the disc of the node after its cups, `FJ`, stands in `Gf` at the letter `n` with the places
`τa` agreeing with the history; the node is simulated by it. The cup and left images are those of the wraps before the
cups (`rotateKey`, `rotateLeft` at the same leaf). -/
theorem nodeSimS_rotateA
    (ht : PosAt cT 𝐄 o i vb) (hp : PosAtL 𝐨 1 cD 𝐃 oD iD vbD l)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hW : Cat.WordsListed ws)
    (hD : DiscAfterE 𝐊 isDiscL splitAtL cutAtL u (wrapItems Cat ws da c₁) E0 Gf E 𝐒𝐌)
    (hv : (wrapItems Cat ws da c₁).Valid 𝐊) (hu : 𝐥𝐬.sum ≤ u)
    (hvG : Gf.Valid 𝐊) (hdG : PartsDen Cat ws (Gf.term 𝐊))
    (hseg : FrontSeg 𝐊 Gf pJ FJ 𝐧) (hiJ : DiscInsAt 𝐊 da FJ τa)
    (heq : ∀ j < (da.front 𝐊).length, 𝐒𝐌 (𝐧 + j) = 𝐧 + τa j)
    (hJ : NodeSimS T code act 𝐢 𝐨 P.X 𝐖 passes lm U cT cD yT yD τa J (𝐅 FJ) (𝐨𝐌 + leafCount 𝐐)
      (compressedBase (𝐅 Gf) pJ oD) (𝐯𝐌 + nVars 𝐐) vbD (permLift (𝐨 𝐏) l) (permLift (𝐨 𝐏) l))
    (hJin : inLen 𝐖 J = 0) (hda : inLen 𝐖 (𝐅 da) = 0)
    (hJo : 𝐨 (𝐅 da) = 𝐨 J) (hj : 𝐨 J = 𝐰 (Cat.pws ws 𝐩𝐬 ++ Cat.pws ws 𝐫𝐬))
    (hmT : 𝐦 = (da.front 𝐊).length)
    (hoR : 𝐨 (Cat.idPorts ws rs) = 𝐰 (Cat.pws ws 𝐫𝐬 ++ Cat.pws ws 𝐩𝐬))
    (hr2 : ∀ r ∈ rs, (portWordAt 𝐖 r).length = 1)
    (hσr : ∀ j < (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)).sum, σ j < rs.length)
    (hcup : ∀ x j, cupGroupIndex (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) o x = some j → U x →
      lm x = rotateKey 𝐅𝐜 𝐥𝐬 oD j)
    (hQ : ∀ (x : ℕ × ℕ) (j : ℕ), 𝐨𝐌 ≤ x.1 →
      identsLetter (portLens 𝐖 (dualPorts 𝐩𝐬)) (x.1 - 𝐨𝐌) x.2 = some j → U x → lm x = rotateLeft 𝐅𝐜 𝐥𝐬 oD j)
    (hP : ∀ (x : ℕ × ℕ) (i : ℕ), 𝐨𝐌 + leafCount 𝐐 + leafCount J ≤ x.1 →
      identsLetter (portLens 𝐖 𝐩𝐬) (x.1 - (𝐨𝐌 + leafCount 𝐐 + leafCount J)) x.2 = some i →
      U x → lm x = rotateKey 𝐅𝐜 𝐥𝐬 oD (𝐧 - 1 - i))
    (hc : ∀ x j, capGroupIndex (portLens 𝐖 𝐩𝐬) (𝐨𝐌 + leafCount 𝐋) x = some j → U x →
      lm x = (𝐨' + capSlotBase Cat ws 𝐪𝐬 j, 0))
    (hid : ∀ (x : ℕ × ℕ) j, 𝐨𝐌 + leafCount 𝐋 + leafCount (Cat.capPorts ws 𝐩𝐬) ≤ x.1 →
      identsLetter (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)) (x.1 - (𝐨𝐌 + leafCount 𝐋 + leafCount (Cat.capPorts ws 𝐩𝐬))) x.2 = some j →
      U x → ((runTgt 𝐖 𝐃 oD)[σ j]?).map Prod.fst = some (lm x)) :
    NodeSimS T code act 𝐢 𝐨 P.X 𝐖 passes lm U cT cD yT yD σ 𝐄 𝐃 o oD vb vbD l l := by
  have hls : 𝐧 = 𝐥𝐬.sum := portLens_sum_rotateLens
  have hF : PosAtL 𝐨 1 cD (𝐅 Gf) oD (iD + 1) vbD l := hp.compL
  -- the disc of the node after its cups agrees with its disc
  have hdJ := hseg.fam.partsDen hdG
  have hbJ := BendsListed.of_targets Cat (t := FJ.term 𝐊) (fun x hx => (hdJ.1 x hx).2.2)
  have hagJ := DiscIns.agree (code := code) (d := d) hact hone hσ hiJ.forget hbJ
  have htopJ : 𝐫 J yT (𝐯𝐌 + nVars 𝐐) (permLift (𝐨 𝐏) l) = 𝐫 (𝐅 da) yD vbD (permLift (𝐨 𝐏) l) :=
    hJ.top.trans (hagJ.top (yD.drop vbD) _).symm
  have harm := rotate_arm_actual (passes := passes) (cD := cD) (yT := yT) hσ hact hone hW hD hv hu hvG hdG hF hda
    hJo htopJ
  have hw : ∀ j < 𝐧, 𝐰' (rotateKey 𝐅𝐜 𝐥𝐬 oD j) (rotateLeft 𝐅𝐜 𝐥𝐬 oD j)
      (armMove T code act 𝐢 𝐨 P.X 𝐖 𝐐 (.tensor J 𝐏) l yT 𝐯𝐌 j) := fun j hj => (harm j (hls ▸ hj)).1
  have hleft : ∀ j < 𝐧, ((runTgt 𝐖 (𝐅 Gf) oD).map Prod.fst)[j]? = some (rotateLeft 𝐅𝐜 𝐥𝐬 oD j) :=
    fun j hj => (harm j (hls ▸ hj)).2.1
  have hmid : ∀ j < 𝐦, ∀ z, ((runTgt 𝐖 (𝐅 FJ) (compressedBase (𝐅 Gf) pJ oD))[τa j]?).map Prod.fst = some z →
      ((runTgt 𝐖 (𝐅 Gf) oD).map Prod.fst)[𝐒𝐌 (𝐧 + j)]? = some z := by
    intro j hj z hz
    rw [hmT] at hj
    exact FrontSeg.get_fst_on hseg hvG hdG oD (m := 𝐦) (fun j' hj' => heq j' (by omega)) j (by omega) z hz
  have hright : ∀ j < 𝐧, ∃ z, ((runTgt 𝐖 (𝐅 Gf) oD).map Prod.fst)[𝐒𝐌 (𝐧 + 𝐦 + j)]? = some z ∧
      𝐰' (rotateKey 𝐅𝐜 𝐥𝐬 oD (𝐧 - 1 - j)) z 1 := by
    intro j hj
    obtain ⟨z, hz, hwz⟩ := (harm (𝐥𝐬.sum - 1 - j) (by omega)).2.2
    refine ⟨z, ?_, by rw [hls]; exact hwz⟩
    rw [hmT]
    rw [show 𝐥𝐬.sum - 1 - (𝐥𝐬.sum - 1 - j) = j by omega, ← hls] at hz
    exact hz
  have hin := rotThird_inputS (o := 𝐨𝐌) hJ (rotateKey 𝐅𝐜 𝐥𝐬 oD) (rotateLeft 𝐅𝐜 𝐥𝐬 oD) hQ hP hleft hmid hright
  have hpair := hp.wireBands (T := T) (code := code) (act := act) (inProgram := 𝐢) (X := P.X) (ws := 𝐖)
    (passes := passes) (y := yD)
  have hr1 := portWordAt_leafPorts_length Cat ws (pws_listedW Cat ws hW 𝐩𝐬)
  have hn : 𝐪𝐬.length = 𝐧 := length_leafPorts_pws Cat ws 𝐩𝐬
  have hb3 := rotPorts_band3_groupedS (yT := yT) (vbT := 𝐯𝐌) (lT := l) hpair hact hr1 hr2 hn hσr hc hid hin
  have hb1 := rotate_band1 (l := l) (c₂ := c₂) hact hJin (rotateKey 𝐅𝐜 𝐥𝐬 oD) (rotateLeft 𝐅𝐜 𝐥𝐬 oD) hcup hQ hP hw
  have hU := TSideSim.wireCups (lm := lm) (U := U) (cD := cD) (yT := yT) (yD := yD) (l := l) (passes := passes)
    (code := code) (act := act) (inProgram := 𝐢) (outP := 𝐨) (X := P.X) (T := T) ht.compL hact
    (rotateKey 𝐅𝐜 𝐥𝐬 oD) hcup
  have hZt := TSideSim.wireCapTensor (lm := lm) (U := U) (cD := cD) (yT := yT) (yD := yD) (l := l)
    (passes := passes) (code := code) (act := act) (inProgram := 𝐢) (outP := 𝐨) (X := P.X) (T := T)
    ht.compR.compR hact (fun j => (𝐨' + capSlotBase Cat ws 𝐪𝐬 j, 0)) hc
  have hJT : TSideSim T code act 𝐢 𝐨 P.X 𝐖 passes lm U cT cD yT yD J (𝐨𝐌 + leafCount 𝐐) (𝐯𝐌 + nVars 𝐐)
      (permLift (𝐨 𝐏) l) := ⟨hJ.bands, hJ.leaves⟩
  have hL := TSideSim.tensor (TSideSim.wireIds ht.compR.compL.tens_l)
    (TSideSim.tensor hJT (TSideSim.wireIds ht.compR.compL.tens_r.tens_r))
  refine NodeSimS.ofTSide (TSideSim.comp hU (TSideSim.comp hL hZt hb3) hb1) ?_ ?_ ?_
  · intro j x hx _
    rw [show runSrc 𝐖 𝐄 o = runSrc 𝐖 𝐔 o from rfl, runSrc_cupPorts] at hx
    simp at hx
  · intro k x hx hu
    simp only [runTgt, runTgt_capPorts Cat ws, List.nil_append] at hx
    exact rotThird_tgtS hid k x hx hu
  · change 𝐫 𝐄 yT vb l = 𝐫 𝐃 yD vbD l
    have hZ : Occless 𝐙 := ⟨occless_capPorts Cat ws _, occless_idPorts Cat ws _⟩
    have hZ' : Occless 𝐙' := ⟨occless_idPorts Cat ws _, occless_capPorts Cat ws _, occless_idPorts Cat ws _⟩
    have hoP : (𝐰 (wrapWord Cat ws c₁))⁻¹ = 𝐨 𝐏 := by
      rw [wrapWord_eq_dual, rotOut_dual T P.X hσ, inv_inv, outPC_idPorts]; rfl
    have hbG := BendsListed.of_targets Cat (t := Gf.term 𝐊) (fun x hx => (hdG.1 x hx).2.2)
    have hag := DiscIns.agree (code := code) (d := d) hact hone hσ hD.toInner.toE.toAt.forget hbG
    have hout : 𝐨 (𝐅 Gf) = 𝐨 𝐙' := hag.output.symm.trans (rotate_pair_outS (rs := rs) hσ hW hJo hj hoR)
    rw [rotTop_free hact (occless_cupPorts Cat ws _).occFree,
      rotTop_post hact hone hZ.occFree (rotTops_text_out Cat ws T hσ J 𝐩𝐬 𝐫𝐬 hj),
      rotTop_tensR hact hone (occless_idPorts Cat ws _).occFree (rotArm_idPorts_eq Cat ws T _),
      rotTop_tensL hact (occless_idPorts Cat ws _).occFree,
      rotTop_post hact hone hZ'.occFree hout]
    change _ = topCL code act 𝐢 𝐨 (𝐅 Gf) ((yD.drop vbD).take (nVars (𝐅 Gf))) l
    rw [← hag.top (yD.drop vbD) l]
    change _ = 𝐫 𝐅𝐜 yD vbD l
    rw [wrapItems_top hσ code act hact hone hW da yD vbD c₁ l, hoP]
    exact htopJ

end Assembly

end SymPlGH.Paper.Section14Record
