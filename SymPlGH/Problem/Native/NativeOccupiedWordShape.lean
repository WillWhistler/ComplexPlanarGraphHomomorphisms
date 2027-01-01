module

public import SymPlGH.Problem.Native.NativeOccupiedCutCategory
public import SymPlGH.Problem.Native.NativeWhiteBigonPaidPassage

/-!
# Place a signed native packet on its original ordered word

A cut shape only changes the parentheses of the same ordered
physical flags. Transport into that shape retains all currents,
occupied coordinates, passage operators and field factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOccupiedCut

open SymPlGH

/-- An ordered cut with the exact shore vector in its numbered
physical order. -/
structure OrderedWord {n : ℕ} (shores : Fin n → Bool) where
  word : MixedMatrixWord
  marks : MarkedOwnerCut word
  size : marks.length = n
  order : ∀ i, marks.shores i = shores (Fin.cast size i)

/-- Choose the left-associated marked word on the printed
shore vector, from first physical port to last. -/
def OrderedWord.fromShoreVector : {n : ℕ} → (shores : Fin n → Bool) → OrderedWord shores
  | 0, shores => ⟨.empty,.empty,rfl,fun i => i.elim0⟩
  | n+1, shores => by
    let prior := fromShoreVector (shores ∘ Fin.castSucc)
    let marks := prior.marks.pair (.site (shores (Fin.last n)))
    have size : marks.length = n+1 := congrArg (· + 1) prior.size
    refine ⟨_,marks,size,?_⟩
    intro i
    change Fin.append prior.marks.shores (fun _ : Fin 1 => shores (Fin.last n)) i = shores (Fin.cast size i)
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left,prior.order]
      apply congrArg shores
      exact Fin.ext rfl
    · intro j
      rw [Fin.append_right]
      apply congrArg shores
      apply Fin.ext
      have zero : j.val = 0 := Nat.lt_one_iff.mp j.isLt
      change n = prior.marks.length + j.val
      rw [prior.size,zero,Nat.add_zero]

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X S : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r} {sources : S → PlacedCheckerboardSource R false true lc rc embed} {before after : S}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

/-- Align the same native packet with its physical marked word.
Only the index type of its signed port row is transported. -/
def OrderedWord.packet (W : OrderedWord u) (A : NativeMarkedSourcePacket sources before after u p X) :
    NativeMarkedSourcePacket sources before after W.marks.shores (p ∘ Fin.cast W.size) X := by
  rcases W with ⟨word,marks,size,order⟩
  cases size
  have equal : marks.shores = u := funext order
  subst u
  exact A

/-- Retyping the original current vector does not change either
unitary or its compact paid field scale. -/
theorem OrderedWord.packet_reads (W : OrderedWord u) (A : NativeMarkedSourcePacket sources before after u p X)
    (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed) :
    (W.packet A).left.operator = A.left.operator ∧ (W.packet A).right.operator = A.right.operator ∧
      ((W.packet A).paidWhiteBigonHostPassage L Q).scale = (A.paidWhiteBigonHostPassage L Q).scale := by
  rcases W with ⟨word,marks,size,order⟩
  cases size
  have equal : marks.shores = u := funext order
  subst u
  exact ⟨rfl,rfl,rfl⟩

end SymPlGH.TwoSorted.NativeOccupiedCut
