module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteBody

/-!
# Wires of the recursive native site body

An output triple belongs to one arm. A carried work pair is
present before each arm, and a separate feed pair is present
at every split. The tail retains all three roles when its
stage indices advance by one.
-/

@[expose] public section

namespace SymPlGH.Record

open SymPlGH.TwoSorted.MarkedRectangularOperator

/-- Output slots, carried work slots, and the feed slots of the splits. -/
abbrev CheckerboardBodyWire (n : ℕ) :=
  (Fin (n+1) × Fin 3) ⊕ ((Fin (n+1) × Fin 2) ⊕ (Fin n × Fin 2))

namespace CheckerboardBodyWire

variable {n : ℕ}

/-- The output wire `(i, j)`. -/
def output (i : Fin (n+1)) (j : Fin 3) : CheckerboardBodyWire n := .inl (i,j)
/-- The work wire `(i, j)`. -/
def work (i : Fin (n+1)) (j : Fin 2) : CheckerboardBodyWire n := .inr (.inl (i,j))
/-- The feed wire `(i, j)`. -/
def feed (i : Fin n) (j : Fin 2) : CheckerboardBodyWire n := .inr (.inr (i,j))

/-- Preserve the slot within each pair or triple when shifting the tail. -/
def advance : CheckerboardBodyWire n → CheckerboardBodyWire (n+1)
  | .inl (i,j) => output i.succ j
  | .inr (.inl (i,j)) => work i.succ j
  | .inr (.inr (i,j)) => feed i.succ j

/-- Advancing an output wire moves it to the next level. -/
@[simp] theorem advance_output (i : Fin (n+1)) (j : Fin 3) :
    advance (output i j) = output i.succ j := rfl

/-- Advancing a work wire moves it to the next level. -/
@[simp] theorem advance_work (i : Fin (n+1)) (j : Fin 2) :
    advance (work i j) = work i.succ j := rfl

/-- Advancing a feed wire moves it to the next level. -/
@[simp] theorem advance_feed (i : Fin n) (j : Fin 2) :
    advance (feed i j) = feed i.succ j := rfl

/-- The three named exterior roles retain their original shores. -/
def shore (side : Bool) : CheckerboardBodyWire n → Bool
  | .inl (_,j) => checkerboardAtomShore side false j
  | .inr _ => side

/-- Advancing a checkerboard wire preserves its shore. -/
@[simp] theorem advance_shore (side : Bool) (w : CheckerboardBodyWire n) :
    shore side (advance w) = shore side w := by
  rcases w with ⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j⟩) <;> rfl

/-- The wires of the head. -/
abbrev HeadWire := Fin 3 ⊕ Fin 2
/-- The wires of the right part: head wires and body wires. -/
abbrev RightWire (n : ℕ) := HeadWire ⊕ CheckerboardBodyWire n

/-- The leading work pair, the first head, and the shifted tail
partition all shared wire names in the larger body. -/
def successor (n : ℕ) : Fin 2 ⊕ RightWire n ≃ CheckerboardBodyWire (n+1) where
  toFun
    | .inl j => work 0 j
    | .inr (.inl (.inl j)) => output 0 j
    | .inr (.inl (.inr j)) => feed 0 j
    | .inr (.inr w) => advance w
  invFun
    | .inl (i,j) => Fin.cases (.inr (.inl (.inl j))) (fun k => .inr (.inr (output k j))) i
    | .inr (.inl (i,j)) => Fin.cases (.inl j) (fun k => .inr (.inr (work k j))) i
    | .inr (.inr (i,j)) => Fin.cases (.inr (.inl (.inr j))) (fun k => .inr (.inr (feed k j))) i
  left_inv := by
    rintro (j | ((j | j) | (⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j⟩))))
    · rfl
    · rfl
    · rfl
    · simp only [advance,output,Fin.cases_succ]
    · simp only [advance,work,Fin.cases_succ]
    · simp only [advance,feed,Fin.cases_succ]
  right_inv := by
    rintro (⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j⟩))
    · refine Fin.cases ?_ (fun k => ?_) i
      · rfl
      · simp only [Fin.cases_succ,advance,output]
    · refine Fin.cases ?_ (fun k => ?_) i
      · rfl
      · simp only [Fin.cases_succ,advance,work]
    · refine Fin.cases ?_ (fun k => ?_) i
      · rfl
      · simp only [Fin.cases_succ,advance,feed]

/-- The first two shared slots feed the head. The other two are
the initial work pair of the recursive tail. -/
def shared (n : ℕ) (j : Fin 4) : RightWire n :=
  Fin.addCases (fun k : Fin 2 => .inl (.inr k)) (fun k : Fin 2 => .inr (work 0 k)) j

/-- The shared wire map is injective. -/
theorem shared_injective (n : ℕ) : Function.Injective (shared n) := by
  intro i j
  refine Fin.addCases (m := 2) (n := 2) (fun L => ?_) (fun L => ?_) i <;>
    refine Fin.addCases (m := 2) (n := 2) (fun R => ?_) (fun R => ?_) j <;>
    simp only [shared,work,Fin.addCases_left,Fin.addCases_right,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq,true_and]
  · exact congrArg (Fin.castAdd 2)
  · exact False.elim
  · exact False.elim
  · exact congrArg (Fin.natAdd 2)

/-- Position of a retained or shared split port in the larger circuit.
The first pair is in reverse input contour order. -/
def firstSplit (n : ℕ) (x : Fin 2 ⊕ Fin 4) : CheckerboardBodyWire (n+1) :=
  successor n (x.map Fin.rev (shared n))

/-- The first split wire map is injective. -/
theorem firstSplit_injective (n : ℕ) : Function.Injective (firstSplit n) :=
  (successor n).injective.comp (Fin.rev_injective.sumMap (shared_injective n))

/-- A first split wire equals the successor of a right wire exactly when it is the shared input `j`
    and the right wire is the shared wire `j`. -/
theorem firstSplit_right_iff (n : ℕ) (x : Fin 2 ⊕ Fin 4) (y : RightWire n) :
    firstSplit n x = successor n (.inr y) ↔ ∃ j : Fin 4, x = .inr j ∧ y = shared n j := by
  rw [firstSplit,(successor n).injective.eq_iff]
  cases x <;> simp [eq_comm]

/-- There are no unused shared names in the first split and its
right operator. Their only coincidences are the four sewn slots. -/
theorem firstSplit_right_cover (n : ℕ) (w : CheckerboardBodyWire (n+1)) :
    (∃ x, firstSplit n x = w) ∨ (∃ y : RightWire n, successor n (.inr y) = w) := by
  obtain ⟨x,rfl⟩ := (successor n).surjective w
  rcases x with i | y
  · exact Or.inl ⟨.inl i.rev,by simp [firstSplit]⟩
  · exact Or.inr ⟨y,rfl⟩

/-- The exterior outputs follow the original arm blocks. -/
def outputs (n : ℕ) : Fin (checkerboardSiteArity n) → CheckerboardBodyWire n :=
  checkerboardSitePins n output

/-- The first three outputs at size `n+1` are the outputs of the current head. -/
theorem outputs_currentHead (n : ℕ) (j : Fin 3) :
    outputs (n+1) (Fin.castAdd (checkerboardSiteArity n) j) = output 0 j :=
  Fin.append_left _ _ _

private theorem sitePins_map {U V : Type} (f : U → V) (n : ℕ)
    (row : Fin (n+1) → Fin 3 → U) (i : Fin (checkerboardSiteArity n)) :
    f (checkerboardSitePins n row i) = checkerboardSitePins n (fun k j => f (row k j)) i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [checkerboardSitePins,Fin.append_left]
    · simp only [checkerboardSitePins,Fin.append_right]
      exact ih (row ∘ Fin.succ) k

/-- The outputs at size `n+1` after the head are the advanced outputs at size `n`. -/
theorem outputs_advance (n : ℕ) (j : Fin (checkerboardSiteArity n)) :
    outputs (n+1) (Fin.natAdd 3 j) = advance (outputs n j) := by
  have suffix : outputs (n+1) (Fin.natAdd 3 j) =
      checkerboardSitePins n (output ∘ Fin.succ) j := Fin.append_right _ _ _
  exact suffix.trans (sitePins_map advance n output j).symm

end CheckerboardBodyWire
end SymPlGH.Record
