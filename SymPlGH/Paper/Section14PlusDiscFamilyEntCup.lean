module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntId
public import SymPlGH.Paper.Section14PlusDiscFamilyInsPlain
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupBounds
public import SymPlGH.Paper.Section14RecordPlusEntryValuesSorts

/-!
# Reading any leaf of a nested cup in the first leg of the cup

The two identities at a nesting level carry the word of the first port and
its reversed dual. After identifying their sorts, the recursive cup starts
at the lift obtained by traversing that first port.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {p : ℕ × Bool} {l : H} {o : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐂" => Cat.cupPorts ws
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐄" => LeafEntry T (inPC T P.X 𝐖) 𝐎 P.X 𝐖
local notation "𝐯" w:arg => List.map P.X.letterOf w
local notation "𝐩" q:arg => portWordAt 𝐖 q
local notation "𝐏" w:arg => wordPerm T.σ (𝐯 w)

private theorem entCup_id (h : 𝐄 l (.identity p) o x a) :
    x.1 = o ∧ x.2 < (𝐩 p).length ∧ (T.word (𝐯 (𝐩 p)) (leftLift T.σ (𝐯 (𝐩 p)) l))[x.2]? = some a := by
  obtain ⟨j, hx, ha⟩ := idPorts_entry Cat ws (ps := [p]) h
  change ((lettersAt o (𝐩 p).length false)[j]?).map Prod.fst = some x at hx
  obtain ⟨hj, rfl⟩ := lettersAt_place hx
  refine ⟨rfl, hj, ?_⟩
  simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil] using ha

private theorem entCup_dual_port (p : ℕ × Bool) :
    𝐩 (p.1,!p.2) = WordNode.dualWord (𝐩 p) := by
  cases p with | mk i b => cases b <;> simp [portWordAt, SymPlGH.Record.Direct.dualWord_dualWord]

variable (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
    (hdualL : ∀ (m : H) (y : Letter),
      T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)

include hσ in
private theorem entCup_flip (p : ℕ × Bool) (l : H) :
    permLift (𝐎 (.identity (p.1,!p.2))) l = 𝐏 (𝐩 p) * l := by
  rw [outPC, outLettersC, entCup_dual_port, rotOut_dual T P.X hσ, permLift, inv_inv]

include hσ hdualL hds

private theorem entCup_one (h : 𝐄 l (.cup p) o x a) :
    x.1 = o ∧ x.2 < (𝐩 p).length ∧
    ∃ b, (T.word (𝐯 (𝐩 p)) l)[x.2]? = some b ∧ RT.letterSort b = RT.letterSort a := by
  obtain ⟨e, he, k, hk⟩ := h
  simp only [leafInfo, List.mem_singleton] at he
  subst e
  rcases hk with ⟨hx,-⟩ | ⟨hx,ha⟩
  · simp [runSrc] at hx
  change ((lettersAt o (𝐩 p).length false ++ (lettersAt o (𝐩 p).length true).reverse)[k]?).map Prod.fst =
    some x at hx
  obtain ⟨hkn, hxe⟩ := cupAt_place hx
  have hlt : x.2 < (𝐩 p).length := by rw [hxe]; simp only; split <;> omega
  have hw := LiftedLetters.length_word T (𝐯 (𝐩 p)) l
  rw [List.length_map] at hw
  have hb : ∃ b, (T.word (𝐯 (𝐩 p)) l)[x.2]? = some b :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨b, hb⟩ := hb
  refine ⟨by rw [hxe], hlt, b, hb, ?_⟩
  have hb' : (T.word (𝐯 (𝐩 p ++ WordNode.dualWord (𝐩 p))) l)[x.2]? = some b := by
    rw [List.map_append, T.word_append, List.getElem?_append_left (by omega)]
    exact hb
  change (T.word (𝐯 (𝐩 p ++ WordNode.dualWord (𝐩 p))) (permLift (𝐎 (.cup p)) l))[k]? = some a at ha
  have ho : 𝐎 (.cup p) = 1 := wordPerm_append_dualWord T.σ P.X.letterOf hσ _
  rw [ho, permLift, inv_one, one_mul] at ha
  by_cases hk : k < (𝐩 p).length
  · have hj : x.2 = k := by rw [hxe, ite_eq_left hk]
    rw [hj, ha] at hb'
    exact congrArg RT.letterSort (Option.some.inj hb').symm
  · have hd := word_cup_dual (T := T) (X := P.X) (fun y => by rw [hσ, inv_mul_cancel])
      hdualL (𝐩 p) l hlt hb'
    have hj : (𝐩 p).length + ((𝐩 p).length - 1 - x.2) = k := by
      rw [hxe, ite_eq_right hk]
      simp only
      omega
    rw [hj, ha] at hd
    rw [Option.some.inj hd, hds]

private theorem entCup_right (h : 𝐄 l (.identity (p.1,!p.2)) o x a) :
    x.1 = o ∧ x.2 < (𝐩 p).length ∧
    ∃ b, (T.word (𝐯 (𝐩 p)) l)[(𝐩 p).length - 1 - x.2]? = some b ∧ RT.letterSort b = RT.letterSort a := by
  obtain ⟨ho, hx, ha⟩ := entCup_id Cat ws h
  rw [entCup_dual_port, SymPlGH.Record.Direct.length_dualWord] at hx
  refine ⟨ho,hx,?_⟩
  change (T.word (𝐯 (𝐩 (p.1,!p.2))) (permLift (𝐎 (.identity (p.1,!p.2))) l))[x.2]? = some a at ha
  rw [entCup_flip Cat ws hσ p l, entCup_dual_port,
    LiftedLetters.word_dualWord T P.X.letterOf (fun y => by rw [hσ, inv_mul_cancel]) hdualL] at ha
  have hw := LiftedLetters.length_word T (𝐯 (𝐩 p)) l
  rw [List.length_map] at hw
  rw [RecordDatum.revDual, List.getElem?_reverse (by rw [List.length_map, hw]; omega),
    List.length_map, hw, List.getElem?_map] at ha
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
  exact ⟨b,hb,(hds b).symm⟩

/-- A leaf of the nested cup determines a position and the sort of the typed
letter there. The index is measured in the word before dualization. -/
theorem cupPorts_entry : ∀ {ps : List (ℕ × Bool)} {l : H} {o : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters},
    𝐄 l (𝐂 ps) o x a →
    ∃ (j : ℕ) (b : Fin RT.letters), cupGroupIndex (cupGroupLens 𝐖 ps) o x = some j ∧
      (T.word (𝐯 (Cat.pws ws ps)) l)[j]? = some b ∧ RT.letterSort b = RT.letterSort a
  | [], l, o, x, a, h => by
    obtain ⟨j, -, hj⟩ := idPorts_entry Cat ws (ps := []) h
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp [LiftedLetters.length_word, PlusCatalogue.pws] at this
  | [p], l, o, x, a, h => by
    obtain ⟨ho, hx, b, hb, hs⟩ := entCup_one Cat ws hσ hdualL hds (p := p) h
    refine ⟨x.2, b, by simp [cupGroupLens, cupGroupIndex, ho, hx], ?_, hs⟩
    simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hb
  | p :: q :: qs, l, o, x, a, h => by
    have he1 : permLift (𝐎 (.tensor (𝐂 (q::qs)) (.identity (p.1,!p.2)))) l = 𝐏 (𝐩 p) * l := by
      rw [outPC_tensor, (ins_cupPorts_plain Cat ws T hσ (q::qs)).2.1, mul_one, entCup_flip Cat ws hσ]
    have hr : o+1+1+leafCount (𝐂 (q::qs)) = o + 3 * (q::qs).length := by
      rw [cupGroup_count, List.length_cons]
      omega
    have hw := LiftedLetters.length_word T (𝐯 (𝐩 p)) l
    rw [List.length_map] at hw
    rw [pws_cons, List.map_append, T.word_append]
    obtain ⟨e, he, k, hk⟩ := h
    simp only [PlusCatalogue.cupPorts, leafInfo, List.mem_append, List.mem_singleton, leafCount, he1,
      entCup_flip Cat ws hσ p l, hr, Nat.add_assoc, Nat.reduceAdd] at he
    rcases he with rfl | rfl | he | rfl
    · have h0 : 𝐄 l (.cup p) o x a := ⟨_, List.mem_singleton_self _, k, hk⟩
      obtain ⟨ho, hx, b, hb, hs⟩ := entCup_one Cat ws hσ hdualL hds h0
      refine ⟨x.2,b,by simp [cupGroupLens, cupGroupIndex, ho, hx],?_,hs⟩
      rw [List.getElem?_append_left (by omega)]
      exact hb
    · have h0 : 𝐄 (𝐏 (𝐩 p) * l) (.identity p) (o+1) x a := ⟨_, List.mem_singleton_self _, k, hk⟩
      obtain ⟨ho, hx, ha⟩ := entCup_id Cat ws h0
      refine ⟨x.2,a,by simp [cupGroupLens, cupGroupIndex, ho, hx],?_,rfl⟩
      rw [List.getElem?_append_left (by omega)]
      simpa only [leftLift, inv_mul_cancel_left] using ha
    · have h0 : 𝐄 (𝐏 (𝐩 p) * l) (𝐂 (q::qs)) (o+2) x a := ⟨_, he, k, hk⟩
      obtain ⟨j,b,hg,hb,hs⟩ := cupPorts_entry h0
      obtain ⟨hlo,hhi,-⟩ := cupGroupIndex_bounds hg
      have hhi' : x.1 < o + 2 + leafCount (𝐂 (q::qs)) := by
        rw [cupGroup_count]
        simp only [cupGroupLens, List.length_map, List.length_cons] at hhi
        omega
      refine ⟨(𝐩 p).length + j, b, ?_, ?_, hs⟩
      · rw [cupGroup_inner Cat ws 𝐖 p q qs o x hlo hhi', hg]
        rfl
      · rw [List.getElem?_append_right (by omega), hw, Nat.add_sub_cancel_left]
        exact hb
    · have h0 : 𝐄 l (.identity (p.1,!p.2)) (o + 3 * (q::qs).length) x a :=
        ⟨_, List.mem_singleton_self _, k, hk⟩
      obtain ⟨ho,hx,b,hb,hs⟩ := entCup_right Cat ws hσ hdualL hds (p := p) h0
      refine ⟨(𝐩 p).length - 1 - x.2,b,?_,?_,hs⟩
      · simp only [cupGroupLens, List.map_cons, cupGroupIndex, List.length_cons, List.length_map] at *
        rw [ite_eq_right (by omega), ite_eq_left ho, ite_eq_left hx]
      · rw [List.getElem?_append_left (by omega)]
        exact hb


end SymPlGH.Paper.Section14Record
