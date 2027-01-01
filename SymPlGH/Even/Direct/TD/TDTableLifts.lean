module

public import SymPlGH.Even.Direct.TD.TDReaders
public import SymPlGH.Even.Direct.Table.TableFlowCore
public import SymPlGH.Even.Direct.LiftSelTyped

/-!
# The readers and the lifts of the tables at the typed datum

Lemmas 14.24 and 14.34 (273: the dual of a lifted letter is the lifted
dual at the lift after it), Lemmas 14.34 and 14.37 at the typed datum. The table rule through
a reading of the members asks, at every kind of table, for the reading of its oracle value by the reader of its word
node and for identities between the lifts of its source and its target.

* The reader of a table other than a leaf reads its value from the lift of its target (`tdReader_table`), and the
  reader of a leaf reads its value, the decorated words of its target segments read four times, at the lifts of the
  letters of its source (`tdReader_leafTableVal`, through `MemberReading.leafDen_leafTableVal`).
* When every word of the word program is the typed word of its decorated word at its lift and typed letters remember
  their lifts, the lifts of the words of a table follow from the typed words: at a transport the source is read after
  the new current (`tdLift_transport`), at a leaf the target is read after the first letter of the source
  (`tdLift_leaf`), at a read gate the source is read after the far segments (`tdLift_readGate`), and a source of summed
  letters, whose permutations are one, returns to its lift (`tdRet_readGate`).
* At the route the typed word program carries the typed words of the decorated words at the lifts of its addresses
  (`word_typedProgram_addr`, `word_typedProgram_eraseDecorated`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The walk of a leaf -/

section LeafWalk

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} (P : DecoProgram)

namespace MemberReading

variable (rd : MemberReading R₀ RT)

variable (PW : ℕ → DecoWord) (Λ : ℕ → rd.Lift) (isLeaf : ℕ → Bool)

end MemberReading

end LeafWalk

/-! ## The readers of the tables at the typed datum -/

section TDTables

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (DT : DecoReading RT)
  {act : H → RT.Perms → RT.Perms} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  (pv : ℕ → RT.Perms ⋊[actHom hact hmul] H) (P : DecoProgram) (PW : ℕ → DecoWord) (Λ : ℕ → H)
  (isLeaf : ℕ → Bool)

end TDTables

/-! ## The lifts of the words of the tables at the typed datum -/

section Lifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (DT : DecoReading RT)
  {act : H → RT.Perms → RT.Perms} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  (pv : ℕ → RT.Perms ⋊[actHom hact hmul] H) (P : DecoProgram) (ws : WordProgram) (PW : ℕ → DecoWord)
  (X : CompressedExpansion RT.signature) (Λ : ℕ → H) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
/-- The permutation of a word of letters with trivial lifts is trivial. -/
theorem wordPerm_eq_one {w : List (Fin R₀.letters)} (h : ∀ c ∈ w, T.σ c = 1) : wordPerm T.σ w = 1 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
      rw [wordPerm_cons, h c List.mem_cons_self, mul_one]
      exact ih fun c' hc' => h c' (List.mem_cons_of_mem c hc')


end Lifts

/-! ## The typed words and letters of the route -/

section Route

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R n H} {lo : Letter → Fin n} {tl : Letter → H → Letter}

variable (H) in
/-- **The decorated word of an address of the typed word program**: the word of the node it copies, the empty word at
the empty node. -/
def addrWord (P : DecoProgram) (a : ℕ) : DecoWord := if a = 0 then [] else P.word ((a - 1) / Fintype.card H)

end Route

end SymPlGH.Record.Direct
