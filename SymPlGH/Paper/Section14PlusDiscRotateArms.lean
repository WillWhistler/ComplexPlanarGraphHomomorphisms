module

public import SymPlGH.Paper.Section14PlusDiscRotateLifts
public import SymPlGH.Paper.Section14PlusDiscFamilyRotArm

/-!
# The arms of the wraps of a rotation (Section 14.10, Lemma 14.47)

For the letter number `j` of the dual ports of a rotation, in the wrap `k` at the letter `u` (the place of `j` in the
letter counts of the wraps): the cup letter of the wrap reaches the letter `u` of its left identity with the move of the
arm of the letter `j` in the expansion (`rotate_hw`), and the letter `|X_k| - 1 - u` of its right identity with move `1`
(`rotate_hright`). The letters of the dual ports are the letters of the wraps (`pws_dualPorts_wrapWord`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

section Words

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem rotate_discLetters_cons (it : Item) (l : List Item) :
    discLetters Cat ws (it :: l) = discLetters Cat ws [it] ++ discLetters Cat ws l := by
  simp [discLetters, PlusCatalogue.ports, PlusCatalogue.pws]

/-- **The letters of the dual ports of the items are the letters of the wraps.** -/
theorem pws_dualPorts_wrapWord (c : List Item) :
    Cat.pws ws (dualPorts (Cat.ports ws c)) = wrapWord Cat ws c := by
  rw [pws_dualPorts]
  induction c with
  | nil => rfl
  | cons it l ih =>
    change WordNode.dualWord (discLetters Cat ws (it :: l)) = _
    rw [rotate_discLetters_cons, dualWord_append_t]
    rw [show WordNode.dualWord (discLetters Cat ws l) = wrapWord Cat ws l from ih]
    simp [wrapWord]

theorem wrapWord_eq_dual (c : List Item) :
    wrapWord Cat ws c = WordNode.dualWord (discLetters Cat ws c) := by
  rw [← pws_dualPorts_wrapWord, pws_dualPorts]; rfl

theorem rotateLens_getD {c : List Item} {k : ℕ} {it : Item} (h : c.reverse[k]? = some it) :
    (rotateLens Cat ws c).getD k 0 = (discLetters Cat ws [it]).length := by
  rw [rotateLens, ← List.map_reverse, List.getD_eq_getElem?_getD, List.getElem?_map, h]
  rfl

theorem length_take_wrapLetters (c : List Item) (k : ℕ) :
    ((c.reverse.take k).flatMap fun it => WordNode.dualWord (discLetters Cat ws [it])).length =
      ((rotateLens Cat ws c).take k).sum := by
  simp only [rotateLens, List.length_flatMap, WordNode.dualWord, List.length_map, List.length_reverse]
  rw [← List.map_reverse, ← List.map_take]

theorem wrapWord_split {c : List Item} {k : ℕ} {it : Item} (h : c.reverse[k]? = some it) :
    wrapWord Cat ws c = (c.reverse.take k).flatMap (fun it => WordNode.dualWord (discLetters Cat ws [it])) ++
      WordNode.dualWord (discLetters Cat ws [it]) ++
        (c.reverse.drop (k + 1)).flatMap fun it => WordNode.dualWord (discLetters Cat ws [it]) := by
  obtain ⟨hk, hit⟩ := List.getElem?_eq_some_iff.mp h
  have hr : c.reverse = c.reverse.take k ++ it :: c.reverse.drop (k + 1) := by
    subst hit
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  unfold wrapWord
  conv_lhs => rw [hr]
  simp [List.flatMap_append, List.append_assoc]

theorem wrapWord_take (c : List Item) (k : ℕ) (hk : k < c.length) :
    wrapWord Cat ws (c.take (c.length - 1 - k)) =
      (c.reverse.drop (k + 1)).flatMap fun it => WordNode.dualWord (discLetters Cat ws [it]) := by
  unfold wrapWord
  rw [List.reverse_take, show c.length - (c.length - 1 - k) = k + 1 by omega]

end Words

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {cD : CExpr P.R.signature} {yT yD : List (Fin d)}
  {oD iF vb vbD : ℕ} {l : H} {J : CExpr P.R.signature} {c₁ : List Item} {da : Disc Letter (Section14Composite.Piece P)}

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
local notation "𝐰" w:arg => wordPerm T.σ (List.map P.X.letterOf w)
local notation "𝐩𝐬" => Cat.ports ws c₁
local notation "𝐐" => Cat.idPorts ws (dualPorts 𝐩𝐬)
local notation "𝐏" => Cat.idPorts ws 𝐩𝐬
local notation "𝐥𝐬" => rotateLens Cat ws c₁
local notation "𝐅𝐜" => flatten Cat ws (Disc.term 𝐊 (wrapItems Cat ws da c₁))

/-- **The cup letter of the letter number `j` of the dual ports** in the written-out wraps standing at the leaf `oD`. -/
def rotateKey (F : CExpr P.R.signature) (ls : List ℕ) (oD j : ℕ) : ℕ × ℕ :=
  (compressedBase F (p36WrapSteps (lensSplit ls j).1 ++ [Step.compL, Step.tens_r]) oD + 2 * (lensSplit ls j).2, 0)

/-- **The letter of the left identity of the wrap** of the letter number `j` of the dual ports. -/
def rotateLeft (F : CExpr P.R.signature) (ls : List ℕ) (oD j : ℕ) : ℕ × ℕ :=
  (compressedBase F (p36WrapSteps (lensSplit ls j).1 ++ [Step.compR, Step.compR, Step.tens_l]) oD + (lensSplit ls j).2, 0)

variable (Cat ws) in
/-- The written-out wraps have no source letters when the disc inside has none. -/
theorem wrapItems_inLen (Δ : Disc Letter (Section14Composite.Piece P)) (hΔ : inLen (Cat.plusProgram ws) (𝐅 Δ) = 0) :
    ∀ c : List Item, inLen (Cat.plusProgram ws) (𝐅 (wrapItems Cat ws Δ c)) = 0 := by
  intro c
  induction c using List.reverseRecOn with
  | nil => simpa [wrapItems] using hΔ
  | append_singleton l it _ =>
    rw [wrapItems_snoc, ← length_runSrc _ _ 0]
    have hcup : ((plusKinds Cat ws).cup (𝐗 it)).expr = Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (𝐗 it)) :=
      rfl
    simp only [flatten, Disc.term, runSrc, hcup, runSrc_cupPorts, List.append_nil]
    simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, runSrc, lettersAt, portWordAt, Cat.word_emptyAddr ws]

theorem compressedBase_plainWrap_cup (X : Word) (δ : Disc Letter (Section14Composite.Piece P)) (o : ℕ) :
    compressedBase (𝐅 (Disc.wrap [] X (.ident X) δ)) [Step.compL, Step.tens_r] o = o + leafCount (𝐈 []) := by
  simp only [flatten, Disc.term, compressedBase]

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)

include hσ in
/-- **The arm of a letter of the dual ports at its wrap**: the cup letter reaches the left identity with the move of the
arm of the letter in the expansion `1_{Y^∨} ⊗ (x ⊗ 1_Y)`. -/
theorem rotate_hw (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hW : Cat.WordsListed ws)
    (hp : PosAtL 𝐨 1 cD 𝐅𝐜 oD iF vbD l) (hda : inLen 𝐖 (𝐅 da) = 0) (hJo : 𝐨 (𝐅 da) = 𝐨 J)
    (htop : 𝐫 J yT (vb + nVars 𝐐) (permLift (𝐨 𝐏) l) = 𝐫 (𝐅 da) yD vbD (permLift (𝐨 𝐏) l)) :
    ∀ j < 𝐥𝐬.sum, 𝐰' (rotateKey 𝐅𝐜 𝐥𝐬 oD j) (rotateLeft 𝐅𝐜 𝐥𝐬 oD j) (𝐦 𝐐 (.tensor J 𝐏) l yT vb j) := by
  intro j hj
  obtain ⟨hk, hlo, hhi, hu⟩ := lensSplit_active hj
  rw [rotateLens_length] at hk
  obtain ⟨it, hit, hsub⟩ := wrapItems_sub Cat ws da c₁ _ hk
  have hX := itemX_listed Cat ws hW it
  have hlk := rotateLens_getD Cat ws hit
  have huX : (lensSplit 𝐥𝐬 j).2 < (𝐗 it).length := by rw [length_itemX, ← hlk]; omega
  obtain ⟨i', hpos⟩ := PosAtL.subAt _ hp hsub
  rw [wrapItems_base da c₁ _ hk.le, wrapItems_lift hσ hW da c₁ _ hk.le] at hpos
  have hb := wrapItems_inLen Cat ws da hda (c₁.take (c₁.length - 1 - (lensSplit 𝐥𝐬 j).1))
  obtain ⟨h1, -⟩ := plainWrap_wirePoints (T := T) (code := code) (inProgram := 𝐢) (X := P.X) (passes := passes)
    (y := yD) hact hX hpos hb huX
  have hkey : rotateKey 𝐅𝐜 𝐥𝐬 oD j = (compressedBase 𝐅𝐜 (p36WrapSteps (lensSplit 𝐥𝐬 j).1) oD +
      leafCount (𝐈 []) + 2 * (lensSplit 𝐥𝐬 j).2, 0) := by
    rw [rotateKey, compressedBase_append_of _ _ _ _ _ hsub, compressedBase_plainWrap_cup]
  have hleft : rotateLeft 𝐅𝐜 𝐥𝐬 oD j = (compressedBase 𝐅𝐜 (p36WrapSteps (lensSplit 𝐥𝐬 j).1) oD +
      leafCount (CExpr.tensor (𝐈 []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (𝐗 it)))) +
      leafCount (CExpr.tensor (𝐈 (𝐗 it)) (𝐈 (dualStr 𝐊 (𝐗 it)))) + (lensSplit 𝐥𝐬 j).2, 0) := by
    rw [rotateLeft, compressedBase_append_of _ _ _ _ _ hsub, compressedBase_plainWrap_left]
  rw [hkey, hleft]
  have hs : Cat.pws ws (dualPorts 𝐩𝐬) = (c₁.reverse.take (lensSplit 𝐥𝐬 j).1).flatMap (fun it => 𝐗 it) ++ 𝐗 it ++
      (c₁.reverse.drop ((lensSplit 𝐥𝐬 j).1 + 1)).flatMap (fun it => 𝐗 it) := by
    rw [pws_dualPorts_wrapWord, wrapWord_split Cat ws hit]
  obtain ⟨hQ, hP⟩ := rotArm_port_words Cat ws T hσ 𝐩𝐬 hs
  have hB : 𝐨 (𝐅 (wrapItems Cat ws da (c₁.take (c₁.length - 1 - (lensSplit 𝐥𝐬 j).1)))) =
      (wordPerm T.σ (((c₁.reverse.drop ((lensSplit 𝐥𝐬 j).1 + 1)).flatMap (fun it => 𝐗 it)).map P.X.letterOf))⁻¹ *
        𝐨 J * wordPerm T.σ (((c₁.reverse.drop ((lensSplit 𝐥𝐬 j).1 + 1)).flatMap (fun it => 𝐗 it)).map P.X.letterOf) := by
    rw [wrapItems_out hσ hW da, wrapWord_take Cat ws c₁ _ hk, hJo]
  have hjU : j = (((c₁.reverse.take (lensSplit 𝐥𝐬 j).1).flatMap (fun it => 𝐗 it)).map P.X.letterOf).length +
      (lensSplit 𝐥𝐬 j).2 := by
    rw [List.length_map, length_take_wrapLetters]; omega
  have h0 : CExpr.varKinds ((𝐊).cup (𝐗 it)).expr = [] := varKinds_cupPorts Cat ws _
  have htop' : topCL code act 𝐢 𝐨 J ((yT.drop (vb + nVars 𝐐)).take (nVars J)) (permLift (𝐨 𝐏) l) =
      topCL code act 𝐢 𝐨 (𝐅 (wrapItems Cat ws da (c₁.take (c₁.length - 1 - (lensSplit 𝐥𝐬 j).1))))
        ((yD.drop (vbD + nVars (CExpr.tensor (𝐈 []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (𝐗 it)))) +
          nVars (CExpr.tensor (𝐈 (𝐗 it)) (𝐈 (dualStr 𝐊 (𝐗 it)))) + nVars (𝐈 (𝐗 it)))).take
          (nVars (𝐅 (wrapItems Cat ws da (c₁.take (c₁.length - 1 - (lensSplit 𝐥𝐬 j).1))))))
        (permLift (𝐨 (𝐈 (dualStr 𝐊 (𝐗 it))))
          (permLift (wordPerm T.σ (((c₁.reverse.take (lensSplit 𝐥𝐬 j).1).flatMap (fun it => 𝐗 it)).map
            P.X.letterOf))⁻¹ l)) := by
    change 𝐫 J yT (vb + nVars 𝐐) (permLift (𝐨 𝐏) l) = 𝐫 _ yD _ _
    rw [wrapItems_top hσ code act hact hone hW da yD, wrapWord_take Cat ws c₁ _ hk, htop,
      rotOut_D T P.X hσ hX, hP]
    have hv : vbD + nVars (CExpr.tensor (𝐈 []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (𝐗 it)))) +
        nVars (CExpr.tensor (𝐈 (𝐗 it)) (𝐈 (dualStr 𝐊 (𝐗 it)))) + nVars (𝐈 (𝐗 it)) = vbD := by
      simp [nVars, CExpr.varKinds]
    rw [hv]
    congr 1
    simp [permLift, mul_assoc]
  have he := rotArm_eq T code act P.X 𝐖 hact hQ (bandIds_in Cat ws P.X _ hX) hP (rotOut_D T P.X hσ hX) hB rfl
    (Occless.occFree (occless_idPorts Cat ws _)) (Occless.occFree (occless_idPorts Cat ws _))
    (by rw [List.length_map]; exact huX) htop'
  have he' := (congrArg (𝐦 𝐐 (.tensor J 𝐏) l yT vb) hjU).trans he
  rw [he']
  exact h1

include hσ in
/-- **The right identity of the wrap** of the letter `|Y| - 1 - j` of the dual ports: reached from its cup letter with
move `1`, at the letter `|Y| + m + j` of the target of the written-out wraps (`m` the target letters of the disc
inside). -/
theorem rotate_hright (hact : ∀ t, act t 1 = 1) (hW : Cat.WordsListed ws)
    (hp : PosAtL 𝐨 1 cD 𝐅𝐜 oD iF vbD l) (hda : inLen 𝐖 (𝐅 da) = 0) :
    ∀ j < 𝐥𝐬.sum, ∃ z, ((runTgt 𝐖 𝐅𝐜 oD).map Prod.fst)[𝐥𝐬.sum + (runTgt 𝐖 (𝐅 da) 0).length + j]? = some z ∧
      𝐰' (rotateKey 𝐅𝐜 𝐥𝐬 oD (𝐥𝐬.sum - 1 - j)) z 1 := by
  intro j hj
  have hj' : 𝐥𝐬.sum - 1 - j < 𝐥𝐬.sum := by omega
  obtain ⟨hk, hlo, hhi, hu⟩ := lensSplit_active hj'
  rw [rotateLens_length] at hk
  obtain ⟨it, hit, hsub⟩ := wrapItems_sub Cat ws da c₁ _ hk
  have hX := itemX_listed Cat ws hW it
  have hlk := rotateLens_getD Cat ws hit
  have huX : (lensSplit 𝐥𝐬 (𝐥𝐬.sum - 1 - j)).2 < (𝐗 it).length := by rw [length_itemX, ← hlk]; omega
  obtain ⟨i', hpos⟩ := PosAtL.subAt _ hp hsub
  rw [wrapItems_base da c₁ _ hk.le, wrapItems_lift hσ hW da c₁ _ hk.le] at hpos
  have hb := wrapItems_inLen Cat ws da hda (c₁.take (c₁.length - 1 - (lensSplit 𝐥𝐬 (𝐥𝐬.sum - 1 - j)).1))
  obtain ⟨-, h2⟩ := plainWrap_wirePoints (T := T) (code := code) (inProgram := 𝐢) (X := P.X) (passes := passes)
    (y := yD) hact hX hpos hb huX
  refine ⟨_, wrapItems_tgt_right hW da c₁ oD j hj, ?_⟩
  rw [rotateKey, compressedBase_append_of _ _ _ _ _ hsub, compressedBase_plainWrap_cup,
    compressedBase_append_of _ _ _ _ _ hsub, compressedBase_plainWrap_right, hlk, ← length_itemX]
  exact h2

end SymPlGH.Paper.Section14Record
