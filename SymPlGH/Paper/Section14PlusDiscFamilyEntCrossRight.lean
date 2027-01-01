module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntCrossTab
public import SymPlGH.Paper.Section14PlusDetachedSimCrossing
public import SymPlGH.Paper.Section14PlusDiscFamilyEntCup
public import SymPlGH.Paper.Section14PlusDiscFamilyEntCap
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKinds

/-! # Typed letters along the inverse crossing of a single port -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {q : ℕ × Bool} {s : Bool} {l : H} {o j : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖
local notation "𝐘" => portWordAt 𝐖 q
local notation "𝐮" => (𝐘).map P.X.letterOf
local notation "𝐧" => (𝐘).length
local notation "𝐩" => wordPerm T.σ 𝐮
local notation "𝐋" => (𝐩 * l)
local notation "𝐝" => ((q.1, !q.2) : ℕ × Bool)
local notation "𝐂" => Cat.colourPort ws s false
local notation "𝐙" => (Cat.emptyAddr ws, false)
local notation "𝐭" => Cat.crossProgram ws s false 𝐝
local notation "𝐑" => Cat.crossRight ws s false [q]
local notation "𝐆" => ∃ b, (T.word 𝐮 l)[j]? = some b ∧ RT.letterSort b = RT.letterSort a

variable (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
    (hdualL : ∀ (m : H) (y : Letter),
      T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)

/- The only letters read at a reversed position occur at the crossing table.
The table and the cup use the original lift. -/
include hσ hσc in
private theorem entCR_leaves (hq : q.1 < Cat.n1 ws) (s : Bool) (o : ℕ) (l : H) :
    leafInfo (outP := 𝐨) (permLift (𝐨 (.identity 𝐝)) l) 𝐑 o =
      [(o, .cup q, l), (o+1, .identity 𝐂, l), (o+2, .identity q, 𝐋),
       (o+3, .identity q, 𝐋), (o+4, 𝐭, l), (o+5, .identity q, 𝐋),
       (o+6, .identity q, 𝐋), (o+7, .identity 𝐂, 𝐋), (o+8, .cap q, 𝐋),
       (o+9, .identity 𝐙, 𝐋), (o+10, .identity q, 𝐋), (o+11, .identity 𝐂, 𝐋)] := by
  have ht : 𝐨 𝐭 = 𝐩⁻¹ := by
    rw [entOut_crossTab hσc (q := 𝐝) hq, portWordAt_flip, rotOut_dual T P.X hσ]
  have hc : 𝐨 (.identity 𝐂) = 1 := by
    rw [outPC, outLettersC, word_colourPort]
    simp [hσc]
  have hz : 𝐨 (.identity 𝐙) = 1 := by
    rw [outPC, outLettersC, word_emptyPort]
    rfl
  have hd : 𝐨 (.identity 𝐝) = 𝐩⁻¹ := by
    rw [outPC, outLettersC, portWordAt_flip, rotOut_dual T P.X hσ]
  have h1 : 𝐨 (.identity q) = 𝐩 := rfl
  have h2 : 𝐨 (.cap q) = 1 := rfl
  have h3 : ∀ (m : H) (b : ℕ), leafInfo (outP := 𝐨) m 𝐭 b = [(b, 𝐭, m)] := fun _ _ => rfl
  have h4 : leafCount 𝐭 = 1 := rfl
  simp only [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
    PlusCatalogue.idPorts, leafInfo, leafCount, h3, h4, outPC_tensor, ht, hc, hz, hd, h1, h2,
    mul_one, one_mul, permLift, inv_one, mul_inv_cancel, inv_inv, inv_mul_cancel_left]
  rfl

include hσ hdualL hds hσc in
private theorem entCR_table (hq : q.1 < Cat.n1 ws)
    (he : 𝐄 l 𝐭 (o+4) x a) (hg : crossRightStrand 𝐧 o x = some j) : 𝐆 := by
  obtain ⟨ho, hw⟩ := entCrossTab (q := 𝐝) hσc hq he
  simp only [portWordAt_flip, length_dualWord] at hw
  simp [crossRightStrand, ho] at hg
  have hk : ∃ k, (if x.2 < 𝐧 then some x.2 else
      if 𝐧+2 ≤ x.2 ∧ x.2 < 2*𝐧+2 then some (x.2-(𝐧+2)) else none) = some k ∧
      k < 𝐧 ∧ j = 𝐧 - 1 - k := by
    split_ifs at hg ⊢ <;> simp only [Option.some.injEq] at hg <;>
      exact ⟨_,rfl,by omega,by omega⟩
  obtain ⟨k, hk, hlt, rfl⟩ := hk
  have ha := hw k hk
  rw [leftLift, rotOut_dual T P.X hσ, inv_inv, LiftedLetters.word_dualWord T P.X.letterOf
    (fun y => by rw [hσ, inv_mul_cancel]) hdualL] at ha
  rw [RecordDatum.revDual, List.getElem?_reverse (by rw [List.length_map, T.length_word, List.length_map]; omega),
    List.length_map, T.length_word, List.length_map, List.getElem?_map] at ha
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
  exact ⟨b,hb,(hds b).symm⟩

private theorem entCR_id (he : 𝐄 𝐋 (.identity q) o x a) (hj : x.2 = j) : 𝐆 := by
  obtain ⟨k, hx, ha⟩ := idPorts_entry Cat ws (ps := [q]) he
  change ((lettersAt o 𝐧 false)[k]?).map Prod.fst = some x at hx
  obtain ⟨-, rfl⟩ := lettersAt_place hx
  subst j
  refine ⟨a, ?_, rfl⟩
  simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    leftLift, inv_mul_cancel_left] using ha

include hσ hdualL hds in
private theorem entCR_cap (he : 𝐄 𝐋 (.cap q) o x a) (hj : x.2 = j) : 𝐆 := by
  obtain ⟨k,b,hk,hb,hs⟩ := capPorts_entry Cat ws hσ hdualL hds (ps := [q]) he
  simp only [portLens, List.map_singleton, capGroupIndex] at hk
  split at hk
  · obtain rfl := Option.some.inj hk
    subst j
    refine ⟨b, ?_, hs⟩
    simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      leftLift, inv_mul_cancel_left] using hb
  · contradiction

include hσ hdualL hds in
private theorem entCR_cup (he : 𝐄 l (.cup q) o x a) (hj : x.2 = j) : 𝐆 := by
  obtain ⟨k,b,hk,hb,hs⟩ := cupPorts_entry Cat ws hσ hdualL hds (ps := [q]) he
  simp only [cupGroupLens, List.map_singleton, cupGroupIndex] at hk
  split at hk
  · obtain rfl := Option.some.inj hk
    subst j
    refine ⟨b, ?_, hs⟩
    simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hb
  · contradiction

private theorem entCR_offset {n k : ℕ} (hx : x.1 = k)
    (hg : crossRightStrand n o x = some j) :
    k = o + 4 ∨ ((k = o ∨ k = o+2 ∨ k = o+3 ∨ k = o+5 ∨ k = o+6 ∨ k = o+8 ∨ k = o+10) ∧
      x.2 = j) := by
  simp only [crossRightStrand, hx] at hg
  split_ifs at hg <;> (obtain rfl := Option.some.inj hg; omega)

include hσ hdualL hds hσc in
/-- Every non-colour strand of the twelve leaves has the sort of its position in the original port. -/
theorem entCrossRight_entry (hq : q.1 < Cat.n1 ws)
    (he : 𝐄 (permLift (𝐨 (.identity 𝐝)) l) 𝐑 o x a)
    (hg : crossRightStrand 𝐧 o x = some j) : 𝐆 := by
  obtain ⟨e, he, k, hk⟩ := he
  have hx := leafEntry_offset (RT := RT) (a := a) (outP := 𝐨) 𝐖 he (hk.imp And.left And.left)
  have hb := entCR_offset hx hg
  rw [entCR_leaves hσ hσc hq] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hb
  · exact entCR_cup hσ hdualL hds (o := o) ⟨_, List.mem_singleton_self _, k, hk⟩ hb
  · exact entCR_id (o := o+2) ⟨_, List.mem_singleton_self _, k, hk⟩ hb
  · exact entCR_id (o := o+3) ⟨_, List.mem_singleton_self _, k, hk⟩ hb
  · exact entCR_table hσ hdualL hds hσc (s := s) hq ⟨_, List.mem_singleton_self _, k, hk⟩ hg
  · exact entCR_id (o := o+5) ⟨_, List.mem_singleton_self _, k, hk⟩ hb
  · exact entCR_id (o := o+6) ⟨_, List.mem_singleton_self _, k, hk⟩ hb
  · exact entCR_cap hσ hdualL hds (o := o+8) ⟨_, List.mem_singleton_self _, k, hk⟩ hb
  · exact entCR_id (o := o+10) ⟨_, List.mem_singleton_self _, k, hk⟩ hb


end SymPlGH.Paper.Section14Record
