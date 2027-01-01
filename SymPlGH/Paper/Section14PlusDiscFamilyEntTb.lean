module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntMarks
public import SymPlGH.Paper.Section14PlusDiscRotSidesWords

/-! # Typed entries of the transport across one port -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)
    {α : Type} (R : α → Fin RT.letters → Prop)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐯" w:arg => List.map P.X.letterOf w
local notation "𝐩" q:arg => portWordAt 𝐖 q
local notation "𝐩𝐞" ps:arg => wordPerm T.σ (𝐯 (Cat.pws ws ps))
local notation "𝐋" l:arg ps:arg => permLift (𝐩𝐞 ps) l
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖

variable {Cat ws T R} {pI : ℕ → ℕ → α} {sI : ℕ → α} {D : List (ℕ × Bool)}
    {o t M N : ℕ} {l : H}
local notation "𝐦" => EntMarks Cat ws T R
variable {q : ℕ × Bool}

private theorem entTb_table {a b : ℕ × Bool}
    (h : EntBankLaws Cat T) (hM : Cat.bank M) (hN : Cat.bank N)
    (ha : 𝐩 a = 𝐩 q ++ [(M, false)]) (hb : 𝐩 b = (N, false) :: 𝐩 q)
    (hp : ∀ (j : ℕ) a, (T.word (𝐯 (𝐩 q)) (leftLift T.σ (𝐯 (𝐩 q)) l))[j]? = some a → R (pI t j) a)
    (hs : R (sI t) (T.lo (leftLift T.σ (𝐯 (𝐩 q)) l) (P.X.letterOf (N,false))))
    (hs' : R (sI (t+1)) (T.lo l (P.X.letterOf (M,false)))) :
    𝐦 (sideTbImg (𝐩 q).length pI sI t o) (.table Cat.transLabel a b) o l := by
  rintro x u ⟨e, he, j, hj⟩
  simp only [leafInfo, List.mem_singleton] at he
  subst e
  have hw : (T.word (𝐯 (𝐩 q)) (leftLift T.σ (𝐯 (𝐩 q)) l)).length = (𝐩 q).length := by
    rw [LiftedLetters.length_word, List.length_map]
  rcases hj with ⟨hx, hu⟩ | ⟨hx,hu⟩
  · simp only [runSrc, ha, List.length_append, List.length_singleton] at hx
    obtain ⟨hj, rfl⟩ := lettersAt_place hx
    simp only [inPC, inLettersC, ha, List.map_append, List.map_cons, List.map_nil,
      wordPerm_append, wordPerm_cons, wordPerm_nil, h.sigma _ hM, one_mul, permLift_wordPerm,
      LiftedLetters.word_append] at hu
    by_cases hj' : j < (𝐩 q).length
    · rw [List.getElem?_append_left (by omega)] at hu
      simpa only [sideTbImg, ite_true, hj'] using hp j u hu
    · have heq : j = (𝐩 q).length := by omega
      subst j
      rw [List.getElem?_append_right hw.le, hw, Nat.sub_self] at hu
      simp only [LiftedLetters.word, leftLift, mul_inv_cancel_left, List.getElem?_cons_zero,
        Option.some.injEq] at hu
      subst u
      simpa [sideTbImg] using hs'
  · simp only [runTgt, ha, hb, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hx
    obtain ⟨hj, rfl⟩ := rangeAt_place hx
    simp only [outPC, outLettersC, hb, List.map_cons, wordPerm_cons, h.sigma _ hN,
      mul_one, permLift_wordPerm, LiftedLetters.word, one_mul] at hu
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst u
      simpa [sideTbImg] using hs
    | succ j =>
      rw [List.getElem?_cons_succ] at hu
      have ht : sideTbImg (𝐩 q).length pI sI t o (o, (𝐩 q).length + 1 + (j + 1)) = pI t j := by
        simp only [sideTbImg, ite_true]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1
        omega
      rw [ht]
      exact hp j u hu

private theorem entTb_reader (h : EntBankLaws Cat T) (hN : Cat.bank N)
    (hs : R (sI t) (T.lo (leftLift T.σ (𝐯 (𝐩 q)) l) (P.X.letterOf (N,false)))) :
    𝐦 (sideTbImg (𝐩 q).length pI sI t o) (.read (P.X.letterOf (N,false))) (o+1)
      (permLift (𝐨 (.identity q)) l) := by
  intro x u hu
  obtain ⟨hx,hy,-⟩ := entMark_isLetter hu
  have heqx : x.1 = o+1 := by simp only [leafCount] at hy; omega
  have hi : sideTbImg (𝐩 q).length pI sI t o x = sI t := by simp [sideTbImg, heqx]
  rw [hi]
  obtain ⟨e,he,j,hj⟩ := hu
  simp only [leafInfo, List.mem_singleton] at he
  subst e
  rcases hj with ⟨-,hu⟩ | ⟨-,hu⟩ <;>
    simp only [inPC, inLettersC, outPC, outLettersC, wordPerm_cons, wordPerm_nil, h.sigma _ hN,
      one_mul, permLift, inv_one, LiftedLetters.word] at hu <;>
    cases j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.some.injEq, reduceCtorEq] at hu
  all_goals subst u; exact hs

private theorem entTb_identity
    (hp : ∀ (j : ℕ) a, (T.word (𝐯 (𝐩 q)) (leftLift T.σ (𝐯 (𝐩 q)) l))[j]? = some a → R (pI t j) a) :
    𝐦 (sideTbImg (𝐩 q).length pI sI t o) (.identity q) (o+2) l := by
  intro x a h
  obtain ⟨j,hx,ha⟩ := idPorts_entry Cat ws (ps := [q]) h
  change ((lettersAt (o+2) (𝐩 q).length false)[j]?).map Prod.fst = some x at hx
  obtain ⟨-,rfl⟩ := lettersAt_place hx
  simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ha
  simpa [sideTbImg] using hp j a ha

/-- Transport has the same output permutation as the port itself since the
new current has trivial permutation. -/
theorem entOut_transB (h : EntBankLaws Cat T) (_hq : q.1 < Cat.n1 ws) (hM : Cat.bank M) :
    𝐨 (Cat.transB ws q M) = 𝐩𝐞 [q] := by
  rw [PlusCatalogue.transB, outPC_comp, outPC_tensor]
  simp only [outPC, outLettersC, wordPerm_cons, wordPerm_nil, h.sigma _ (h.closed _ _ hM),
    mul_one, PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- All three leaves of one transport carry the indicated port and current marks. -/
theorem entMarks_transB (h : EntBankLaws Cat T) (hq : q.1 < Cat.n1 ws) (hM : Cat.bank M)
    (hp : ∀ (j : ℕ) a, (T.word (𝐯 (𝐩 q)) (leftLift T.σ (𝐯 (𝐩 q)) l))[j]? = some a → R (pI t j) a)
    (hs : R (sI t) (T.lo (𝐋 l [q]) (P.X.letterOf (Cat.trW (𝐩 q) M, false))))
    (hs' : R (sI (t+1)) (T.lo l (P.X.letterOf (M,false)))) :
    𝐦 (sideTbImg (𝐩 q).length pI sI t o) (Cat.transB ws q M) o l := by
  have hN := h.closed (𝐩 q) M hM
  simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil, permLift_wordPerm] at hs
  unfold PlusCatalogue.transB
  refine EntMarks.comp (entTb_table h hM hN ?_ ?_ hp hs hs') ?_
  · change (𝐖).word _ = _
    rw [Cat.word_transAddr ws q.1 hq q.2 _ (h.bank _ hM) true, ite_eq_left rfl, word_portNode hq]
  · change (𝐖).word _ = _
    rw [Cat.word_transAddr ws q.1 hq q.2 _ (h.bank _ hN) false, ite_eq_right (by decide), word_portNode hq]
  · exact EntMarks.tensor (entTb_reader h hN hs) (entTb_identity hp)


end SymPlGH.Paper.Section14Record
