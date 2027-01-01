module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.OddShapes
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RolesLine

/-!
# The transitions of the exchanges on supports of index tuples

See Lemma 17.27. The exchange of two lines is configuration-free: crossings, then
letters keeping the transitions of their strands. A nonzero kernel entry therefore carries the transitions of the input
strands to the output strands with the two lines exchanged (`swapMoves_trList`); the crossings of a line past an `X`
move the transitions of the line behind those of the `X` (`afterAll_exchCrosses`). On supports of index tuples, the
transition conditions of `gradedAtomFramesOn` for an atom exchanging two letters reduce to conditions on index tuples
(`swapTrOut_on`, `swapTrIn_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section Shapes

variable {G : Type} [CommGroup G] [DecidableEq G] {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K] (par : Fin sd → ZMod 2)

/-- The transitions after the swap crossings on four legs. -/
theorem afterAll_swapCrosses (L : List (Option G)) (hL : L.length = 4) :
    afterAll (swapCrosses (G := G) (K := K) (sd := sd)) L = L.drop 2 ++ L.take 2 := by
  rcases L with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, rest⟩⟩⟩⟩⟩ <;> simp at hL
  simp [swapCrosses, afterAll, TMove.after, swapAt]

end Shapes

section Supports

variable {G : Type} [CommGroup G] [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} (s : Fin n → ℕ)
  (sp : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin k) → Prop)

end Supports

/-! ## The cups of a block -/

section Cups

variable {K : Type} [Field K] {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2) {β : Type}
  (Kc : β → Matrix (Fin sd) (Fin sd) K)

/-- The words beginning with one pair of strand coordinates per line of a list, each a nonzero entry of the cup of
its line, and ending in a word of `S`. -/
def LineCupPairs : List β → List (Fin sd) → (List (Fin sd) → Prop) → Prop
  | [], w, S => S w
  | b :: bs, u :: v :: w, S => Kc b v u ≠ 0 ∧ LineCupPairs bs w S
  | _ :: _, _, _ => False

/-- **The cups of a list of lines, the first line outermost, put one nonzero cup entry per line in front.** -/
theorem suppIn_lineCups {ψ : List (Fin sd) → K} {S : List (Fin sd) → Prop} (hψ : SuppIn ψ S) :
    ∀ bs : List β, SuppIn (run par (bs.reverse.map fun b => Move.cup 0 (Kc b)) ψ)
      (fun w => LineCupPairs Kc bs w S)
  | [] => hψ
  | b :: bs => by
    rw [List.reverse_cons, List.map_append, run_append]
    have h := suppIn_cup par (suppIn_lineCups hψ bs) 0 (Kc b)
    intro w hw
    obtain ⟨hlen, hK, hS⟩ := h w hw
    rcases w with _ | ⟨u, _ | ⟨v, w⟩⟩
    · simp at hlen
    · simp at hlen
    · exact ⟨by simpa [at'] using hK, by simpa [eraseTwo] using hS⟩

/-- **A nonzero kernel entry of letters followed by the cups of a list of lines** begins with one nonzero cup entry per
line, followed by a nonzero kernel entry of the letters. -/
theorem lineCupPairs_of_kern (P : List (Move K sd)) (bs : List β) (xs ys : List (Fin sd))
    (hk : kern par (P ++ bs.reverse.map fun b => Move.cup 0 (Kc b)) ys xs ≠ 0) :
    LineCupPairs Kc bs ys (fun w => kern par P w xs ≠ 0) := by
  rw [kern, run_append] at hk
  exact suppIn_lineCups par Kc (fun w hw => hw) bs ys hk

/-- **Cups with entries only at one coordinate of each line** put exactly these coordinates in front. -/
theorem eq_flatMap_of_lineCupPairs (cs : β → List (Fin sd)) (hcup : ∀ b y x, Kc b y x ≠ 0 → [x, y] = cs b) :
    ∀ (bs : List β) (ys : List (Fin sd)) (S : List (Fin sd) → Prop), LineCupPairs Kc bs ys S →
      ∃ w, ys = bs.flatMap cs ++ w ∧ S w
  | [], ys, _, h => ⟨ys, by simp, h⟩
  | b :: bs, u :: v :: ys, S, h => by
    obtain ⟨w, e, hS⟩ := eq_flatMap_of_lineCupPairs cs hcup bs ys S h.2
    refine ⟨w, ?_, hS⟩
    rw [List.flatMap_cons, ← hcup b v u h.1, e]
    simp
  | _ :: _, [], _, h => h.elim
  | _ :: _, [_], _, h => h.elim

end Cups

/-! ## The transitions of a block on supports -/

section BlockSupports

end BlockSupports

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
