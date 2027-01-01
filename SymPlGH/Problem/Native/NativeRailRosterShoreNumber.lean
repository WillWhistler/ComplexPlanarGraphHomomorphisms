module

public import SymPlGH.Problem.Native.NativeRailRosterExact

/-!
# The written shared and private vertex numbers of one shore

The shared vertices occupy the initial interval. Each private
vertex is named by its literal coupon position and local vertex.
The allocator's exact ranges give a bijection onto the full shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

variable {l r : ℕ} (P : Presentation l r)
    (initial : ℕ × ℕ) (entries : List (TemplateOccurrence P)) (right : Bool)

/-- The number of shared vertices on a shore. -/
abbrev rosterSharedSize : ℕ := if right then initial.2 else initial.1

/-- The number of vertices on a shore. -/
abbrev rosterShoreSize : ℕ :=
  rosterPrivateStart P right (rosterSharedSize initial right) entries entries.length

/-- The private vertices of the roster entries. -/
abbrev RosterPrivateVertex :=
  (i : Fin entries.length) ×
    {v : Fin ((entries.get i).capacity right) // (right,v.val) ∉ (entries.get i).2.1}

local notation "Shared" => rosterSharedSize initial right
local notation "Total" => rosterShoreSize P initial entries right
local notation "Private" => RosterPrivateVertex P entries right

def NativeRailRosterShoreNumber.privateNumber (p : Private) : ℕ :=
  ((entries.get p.1).request (rosterStarts P initial entries p.1.val)).privateAddress
    right ((entries.get p.1).capacity right) p.2.val.val
open NativeRailRosterShoreNumber

theorem privateNumber_written (p : Private) :
    writtenTemplateAddress ((templateRosterProgram P).run (initial,entries)) p.1.val right p.2.val.val =
      some (privateNumber P initial entries right p) :=
  templateRosterProgram_privateAddress P entries right initial p.1 p.2.val p.2.property

private theorem privateNumber_in_range (p : Private) :
    privateNumber P initial entries right p ∈ rosterPrivateRange P entries right (Shared) p.1 :=
  (templateRosterProgram_privateNames P entries right initial p.1 _).mp
    ⟨p.2.val,p.2.property,privateNumber_written P initial entries right p⟩

theorem privateNumber_injective :
    Function.Injective (privateNumber P initial entries right) := by
  rintro ⟨i,v⟩ ⟨j,w⟩ same
  have samePiece : i = j := by
    by_contra different
    have inI := privateNumber_in_range P initial entries right ⟨i,v⟩
    have inJ := privateNumber_in_range P initial entries right ⟨j,w⟩
    rw [same] at inI
    exact (Set.disjoint_left.mp (rosterPrivateRange_disjoint P entries right (Shared) different)) inI inJ
  subst j
  have equal : v.val = w.val :=
    templateRosterProgram_privateNames_injective P entries right initial i v.property w.property
      ((privateNumber_written P initial entries right ⟨i,v⟩).trans
        ((congrArg some same).trans (privateNumber_written P initial entries right ⟨i,w⟩).symm))
  exact congrArg (Sigma.mk i) (Subtype.ext equal)

theorem privateNumber_bounds (p : Private) :
    (Shared) ≤ privateNumber P initial entries right p ∧ privateNumber P initial entries right p < Total := by
  have privatePart := Set.mem_iUnion.mpr ⟨p.1,privateNumber_in_range P initial entries right p⟩
  rw [rosterPrivateRanges_cover] at privatePart
  exact privatePart

theorem shared_le_total : (Shared) ≤ Total := by
  simpa only [rosterPrivateStart_zero] using
    (rosterPrivateStart_mono P entries right (Shared) (Nat.zero_le entries.length))

def shoreIndex : Fin (Shared) ⊕ Private → Fin Total
  | .inl i => ⟨i.val,i.isLt.trans_le (shared_le_total P initial entries right)⟩
  | .inr p => ⟨privateNumber P initial entries right p,(privateNumber_bounds P initial entries right p).2⟩

/-- The deterministic program's two address ranges exhaust the
vertices of this shore. -/
def rosterShoreNumbering : (Fin (Shared) ⊕ Private) ≃ Fin Total := by
  refine Equiv.ofBijective (shoreIndex P initial entries right) ⟨?_,?_⟩
  · intro x y same
    have number := congrArg (fun p : Fin Total => p.val) same
    obtain a|a := x <;> obtain b|b := y <;> simp only [shoreIndex] at number
    · exact congrArg Sum.inl (Fin.ext number)
    · have bBound := (privateNumber_bounds P initial entries right b).1
      exact False.elim ((Nat.not_lt_of_ge (bBound.trans_eq number.symm)) a.isLt)
    · have aBound := (privateNumber_bounds P initial entries right a).1
      exact False.elim ((Nat.not_lt_of_ge (aBound.trans_eq number)) b.isLt)
    · exact congrArg Sum.inr (privateNumber_injective P initial entries right number)
  · intro v
    by_cases atShared : v.val < Shared
    · exact ⟨.inl ⟨v.val,atShared⟩,Fin.ext rfl⟩
    · have inPrivate : v.val ∈ Set.Ico (Shared) Total := ⟨Nat.le_of_not_gt atShared,v.isLt⟩
      rw [← rosterPrivateRanges_cover P entries right (Shared),Set.mem_iUnion] at inPrivate
      obtain ⟨i,inRange⟩ := inPrivate
      obtain ⟨old,off,written⟩ := (templateRosterProgram_privateNames P entries right initial i v.val).mpr inRange
      let p : Private := ⟨i,⟨old,off⟩⟩
      exact ⟨.inr p,Fin.ext (Option.some.inj ((privateNumber_written P initial entries right p).symm.trans written))⟩

/-- The roster shore numbering keeps the number of a shared vertex. -/
@[simp] theorem rosterShoreNumbering_shared (v : Fin (Shared)) :
    (rosterShoreNumbering P initial entries right (.inl v)).val = v.val := rfl

/-- The roster shore numbering of a private vertex is its written template address. -/
theorem rosterShoreNumbering_private_written (p : Private) :
    writtenTemplateAddress ((templateRosterProgram P).run (initial,entries)) p.1.val right p.2.val.val =
      some (rosterShoreNumbering P initial entries right (.inr p)).val :=
  privateNumber_written P initial entries right p

end SymPlGH.TwoSorted.NativeRailPiece
