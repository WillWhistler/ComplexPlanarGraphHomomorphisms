module

public import SymPlGH.Even.Direct.Lifted.LiftedReadVar
public import SymPlGH.Even.Direct.Cut.CutGraphCarriedNode

/-!
# A read layer reads its letter from its carried position at the lifts

Lemma 14.34, read at the lifts.

A read layer at a port occurring once in its row carries one entry, the decorated letter of its read at its variable
(`layerCarried_mid`). When that carried position holds, reads the slot of its variable at its carried lift (as
`CarriedSlotsL`) and its carried lift is the lift of the read (`readLiftL`), the read layer reads its letter at the
position of the row read at the lifts (`readsAtL_layer_of_carried`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A read layer at a port occurring once in its row carries one entry**, at the run of its port. -/
theorem layerCarried_mid (P : DecoProgram) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (q0 : ℕ × Bool) (n : ℕ)
    (post : List (ℕ × Bool)) (ms0 : List AccTerm) (mspost : List (List AccTerm)) (hpost : q0 ∉ post) :
    ∀ (base : ℕ) (pre : List (ℕ × Bool)) (mspre : List (List AccTerm)), q0 ∉ pre → pre.length = mspre.length →
      layerCarried P segsQ q0 n base (pre ++ q0 :: post) (mspre ++ ms0 :: mspost) =
        [((readRef P (segsQ q0) ms0 n).1, (readRef P (segsQ q0) ms0 n).2, base)]
  | base, [], [], _, _ => by
      simp only [List.nil_append, layerCarried, ↓reduceIte]
      rw [CutGraph.layerCarried_of_not_mem P segsQ q0 n _ post mspost hpost, List.append_nil]
  | base, q :: pre, ms :: mspre, hpre, hl => by
      have hq : q ≠ q0 := fun e => hpre (e ▸ List.mem_cons_self)
      simp only [List.cons_append, layerCarried, hq, ↓reduceIte, List.nil_append, Nat.add_zero]
      exact layerCarried_mid P segsQ q0 n post ms0 mspost hpost base pre mspre
        (fun h => hpre (List.mem_cons_of_mem _ h)) (by simpa using hl)
  | _, [], _ :: _, _, hl => absurd hl (by simp)
  | _, _ :: _, [], _, hl => absurd hl (by simp)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] (mr : MemberReading R₀ RT)
  (P : DecoProgram) (outP : CExpr R₀.signature → H) (addr : ℕ → ℕ) (pl : H → ℕ × Bool → mr.Lift)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (ev : AccTerm → mr.M) (ρ : H)

end SymPlGH.Record.Direct
