module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntCrossRight

/-! # Typed entries of a crossing in a detached tree -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
variable {s : Bool} {q : ℕ × Bool} {cj : CExpr P.R.signature}
variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {o u : ℕ} {x : ℕ × ℕ} {l : H} {a : Bool} {b : Fin RT.letters}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐘d" => ((q.1, !q.2) : ℕ × Bool)
local notation "𝐂₁" => CExpr.tensor (S := P.R.signature) (.identity (Cat.colourPort ws s false)) (.cup q)
local notation "𝐂₂" => CExpr.tensor (S := P.R.signature) (Cat.crossRight ws s false [q]) (.identity 𝐘d)
local notation "𝐂₃" => CExpr.tensor (S := P.R.signature) (.identity q) (.tensor cj (.identity 𝐘d))
local notation "𝐭𝐦" => CExpr.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)
local notation "𝐘" => (portWordAt 𝐖 q).map P.X.letterOf
local notation "𝐧" => (portWordAt 𝐖 q).length
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖
local notation "𝐮" => permLift (𝐨 (.tensor cj (.identity 𝐘d))) l

variable (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
    (hdualL : ∀ (m : H) (y : Letter),
      T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)

private theorem entDet_comp {f g : CExpr P.R.signature} (he : 𝐄 l (.comp f g) o x b) :
    𝐄 l f o x b ∨ 𝐄 l g (o + leafCount f) x b := by
  obtain ⟨e, he, k, hk⟩ := he
  rw [leafInfo, List.mem_append] at he
  exact he.imp (fun h => ⟨e, h, k, hk⟩) (fun h => ⟨e, h, k, hk⟩)

private theorem entDet_tensor {f g : CExpr P.R.signature} (he : 𝐄 l (.tensor f g) o x b) :
    𝐄 (permLift (𝐨 g) l) f o x b ∨ 𝐄 l g (o + leafCount f) x b := by
  obtain ⟨e, he, k, hk⟩ := he
  rw [leafInfo, List.mem_append] at he
  exact he.imp (fun h => ⟨e, h, k, hk⟩) (fun h => ⟨e, h, k, hk⟩)

include hσ hdualL hds in
private theorem entDet_dual (he : 𝐄 l (.identity 𝐘d) o x b) :
    x.1 = o ∧ x.2 < 𝐧 ∧ ∃ b', (T.word 𝐘 l)[𝐧 - 1 - x.2]? = some b' ∧
      RT.letterSort b' = RT.letterSort b := by
  obtain ⟨j,hx,ha⟩ := idPorts_entry Cat ws (ps := [𝐘d]) he
  change ((lettersAt o (portWordAt 𝐖 𝐘d).length false)[j]?).map Prod.fst = some x at hx
  obtain ⟨hj, rfl⟩ := lettersAt_place hx
  rw [portWordAt_flip, length_dualWord] at hj
  refine ⟨rfl, hj, ?_⟩
  simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ha
  rw [portWordAt_flip, leftLift, rotOut_dual T P.X hσ, inv_inv,
    LiftedLetters.word_dualWord T P.X.letterOf (fun y => by rw [hσ, inv_mul_cancel]) hdualL] at ha
  rw [RecordDatum.revDual, List.getElem?_reverse (by rw [List.length_map, T.length_word, List.length_map]; omega),
    List.length_map, T.length_word, List.length_map, List.getElem?_map] at ha
  obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp ha
  exact ⟨b', hb, (hds b').symm⟩

include hσ hdualL hds hσc in
/-- A crossing strand has the sort of the original port at the lift on the indicated arm. -/
theorem entDetStrand (hq : q.1 < Cat.n1 ws)
    (hs : detCrossStrand 𝐧 o (leafCount cj) x = some (a, u))
    (he : 𝐄 l 𝐭𝐦 o x b) :
    ∃ b', (if a then (T.word 𝐘 (leftLift T.σ 𝐘 𝐮))[u]? else (T.word 𝐘 l)[u]?) = some b' ∧
      RT.letterSort b' = RT.letterSort b := by
  rcases entDet_comp he with h₁ | h₂₃
  · rcases entDet_tensor h₁ with hcol | hcup
    · obtain ⟨lo, hi, -⟩ := entMark_isLetter hcol
      simp only [leafCount] at hi
      unfold detCrossStrand at hs
      split_ifs at hs <;> omega
    · obtain ⟨j, b', hj, hw, ht⟩ := cupPorts_entry Cat ws hσ hdualL hds (ps := [q]) hcup
      simp only [cupGroupLens, List.map_singleton, cupGroupIndex, leafCount] at hj
      split at hj
      · rename_i h
        obtain rfl := Option.some.inj hj
        rw [detCrossStrand, ite_eq_left h.1, ite_eq_left h.2] at hs
        cases hs
        refine ⟨b', ?_, ht⟩
        simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hw
        exact hw
      · contradiction
  rcases entDet_comp h₂₃ with h₂ | h₃
  · rcases entDet_tensor h₂ with hR | hd
    · obtain ⟨lo, hi, -⟩ := entMark_isLetter hR
      simp only [leafCount, leafCount_crossRight1] at lo hi
      rw [detCrossStrand, ite_eq_right (by omega), ite_eq_left (by omega)] at hs
      obtain ⟨j, hg, heq⟩ := Option.map_eq_some_iff.mp hs
      cases heq
      exact entCrossRight_entry hσ hdualL hds hσc hq hR hg
    · obtain ⟨ho, hx, hw⟩ := entDet_dual (q := q) hσ hdualL hds hd
      simp only [leafCount, leafCount_crossRight1] at ho
      rw [detCrossStrand, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hx] at hs
      cases hs
      exact hw
  simp only [leafCount, leafCount_crossRight1] at h₃
  rcases entDet_tensor h₃ with hL | hJ
  · obtain ⟨j, hx, ha⟩ := idPorts_entry Cat ws (ps := [q]) hL
    change ((lettersAt (o+15) 𝐧 false)[j]?).map Prod.fst = some x at hx
    obtain ⟨hj, rfl⟩ := lettersAt_place hx
    rw [detCrossStrand, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, ite_eq_left hj] at hs
    cases hs
    refine ⟨b, ?_, rfl⟩
    simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ha
    exact ha
  rcases entDet_tensor hJ with hc | hd
  · obtain ⟨lo, hi, -⟩ := entMark_isLetter hc
    simp only [leafCount] at lo hi
    unfold detCrossStrand at hs
    split_ifs at hs <;> omega
  · obtain ⟨ho, hx, hw⟩ := entDet_dual (q := q) hσ hdualL hds hd
    simp only [leafCount] at ho
    rw [detCrossStrand, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hx] at hs
    cases hs
    exact hw


end SymPlGH.Paper.Section14Record
