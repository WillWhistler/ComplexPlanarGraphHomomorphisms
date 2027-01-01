module

public import SymPlGH.Paper.Section14RecordProgramVisitVertex

/-!
# The cups of the visit by machines (proof of Theorem 14.10, `The diagram`)

A visit is coded by a shore and two numbers (`Visit.code`); the visits in host order (`visitTaggedC`), the cups of a
run of visits in closed form (`tagCups_eq`) and the cups of a face (`faceCupsP`) are computed by machines, as are
the two sides of `κQ` read off the first and last visits (`unrenameP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run memP memP_run flatMapWithProgram flatMapWithProgram_run filterWithProgram filterWithProgram_run zipP zipP_run
  dropP dropP_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  notP notP_run isNatProgram isNatProgram_run)

/-! ## Visits as codes -/

/-- The code of a visit: `(false, x, 0)` for the corner at `x`, `(true, e, j)` for the `j`-th hanging tree on `e`. -/
def Visit.code : Visit → Bool × ℕ × ℕ
  | .corner x => (false, x, 0)
  | .fringe e j => (true, e, j)

abbrev visitBits : BitEncoding (Bool × ℕ × ℕ) := prodBitEncoding BB (prodBitEncoding NB NB)
abbrev tagBits : BitEncoding (ℕ × (Bool × ℕ × ℕ)) := prodBitEncoding NB visitBits

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- The entering side of a coded visit. -/
def enterC (v : Bool × ℕ × ℕ) : RItem := if v.1 then ⟨V.fringeKey r v.2.1 v.2.2, some false, V.PQ⟩ else V.enterItem r v.2.1
/-- The leaving side of a coded visit. -/
def leaveC (v : Bool × ℕ × ℕ) : RItem := if v.1 then ⟨V.fringeKey r v.2.1 v.2.2, some true, V.PQ⟩ else V.leaveItem r v.2.1

theorem enterOf_eq (z : Visit) : V.enterOf r z = V.enterC r z.code := by cases z <;> rfl
theorem leaveOf_eq (z : Visit) : V.leaveOf r z = V.leaveC r z.code := by cases z <;> rfl

/-- **The coded visits in host order, each with its edge.** -/
def visitTaggedC : List (ℕ × (Bool × ℕ × ℕ)) :=
  (V.host r).flatMap fun e =>
    ((List.range (stretch r e).length).map (fun k => (true, e, k)) ++
      (if V.visited r (r.graph.R e) then [(false, r.graph.R e, 0)] else [])).map (e, ·)

theorem visitTagged_code : (V.visitTagged r).map (fun p => (p.1, p.2.code)) = V.visitTaggedC r := by
  unfold visitTagged visitTaggedC fringeVisits
  rw [List.map_flatMap]
  congr 1
  funext e
  split_ifs <;> simp [Visit.code, List.map_append, Function.comp_def]

/-- The cups of a run of tagged coded visits, in closed form. -/
def tagCupsC (l : List (ℕ × (Bool × ℕ × ℕ))) : List (ℕ × (RItem × RItem)) :=
  (l.zip l.tail).map fun ab => (ab.2.1, (V.leaveC r ab.1.2, V.enterC r ab.2.2))

theorem tagCups_eq : ∀ l : List (ℕ × Visit),
    V.tagCups r l = V.tagCupsC r (l.map fun p => (p.1, p.2.code))
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    rw [tagCups, tagCups_eq (b :: l)]
    simp [tagCupsC, leaveOf_eq, enterOf_eq]

/-- **The cups of a face**, from the coded visits. -/
theorem faceCups_eq (f : List ℕ × List (List RItem) × ℕ) :
    V.faceCups r f = ((V.tagCupsC r (V.visitTaggedC r)).filter fun c => f.1.any fun w => r.graph.R w == c.1).map
      Prod.snd := by
  unfold faceCups
  rw [tagCups_eq, visitTagged_code]

/-- The first and last visits read through their coded forms. -/
theorem visitList_head (r : Record) (V : WBVisitKeys) :
    ((V.visitList r).head?.map fun z => (V.enterOf r z).ks) =
      ((V.visitTaggedC r).head?.map fun p => (V.enterC r p.2).ks) := by
  unfold visitList
  rw [← visitTagged_code]
  rcases V.visitTagged r with _ | ⟨a, l⟩
  · rfl
  · simp [enterOf_eq]

theorem visitList_last (r : Record) (V : WBVisitKeys) :
    ((V.visitList r).getLast?.map fun z => (V.leaveOf r z).ks) =
      ((V.visitTaggedC r).getLast?.map fun p => (V.leaveC r p.2).ks) := by
  unfold visitList
  rw [← visitTagged_code, List.getLast?_map, List.getLast?_map, Option.map_map, Option.map_map]
  congr 1
  funext p
  simp [leaveOf_eq]

end WBVisitKeys

end SymPlGH.Paper.Section14Record
