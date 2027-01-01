module

public import SymPlGH.Problem.DoubleDiamondNumberedCode
public import SymPlGH.Problem.DynamicTwoPortAttachment
public import SymPlGH.Problem.Marked.MarkedTemplateTyping

/-!
# Shore and mark typing of numbered diamonds

The two former boundary sites acquire their original shore tags.
All shifted private vertices retain their original ordered marks.
The four arms cross between those old tags and the new terminals.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open PlanarHom.TypedBipartiteContext (crossPolicy)
open scoped Classical

/-- The outside ports lie on the opposite shore. The old colour
of every vertex is read at its shifted number. -/
def numberedOppositeDiamondTag (tag : ℕ → Fin 2) (oldTag : Fin 2) (v : ℕ) : Fin 2 :=
  if v < 2 then Fin.rev oldTag else tag (v-2)

/-- Shifted old vertices keep their tags. -/
@[simp] theorem numberedOppositeDiamondTag_shift (tag : ℕ → Fin 2) (oldTag : Fin 2) (v : ℕ) :
    numberedOppositeDiamondTag tag oldTag (v+2) = tag v := by
  simp [numberedOppositeDiamondTag]

/-- The two-port template of a code with at least two vertices has that code. -/
theorem twoPortTemplate_code_of_ports (g : MixedCode) (ports : 2 ≤ g.vertices) :
    (twoPortTemplate g).code = g := by
  rcases g with ⟨v,edges,unaries⟩
  change 2 ≤ v at ports
  change MixedCode.mk (2+(v-2)) edges unaries = MixedCode.mk v edges unaries
  exact congrArg (fun n => MixedCode.mk n edges unaries) (by omega)

/-- The numeric half-step creates a correctly tagged template with
all old marks private and the exact same typed label set. -/
theorem numberedOppositeDiamond_typing_palette {m b : ℕ} (B : Fin (b+1) → Fin 2 → Fin 2 → Prop)
    (T : Fin m → Fin 2 → Prop) (primitive : B 0 = crossPolicy)
    (period : ℕ) (t : Template) (boundary : t.boundary = 2)
    (tag : ℕ → Fin 2) (oldTag : Fin 2) (left : tag 0 = oldTag) (right : tag 1 = oldTag)
    (typed : MarkedTemplateTyping B T t tag) :
    MarkedTemplateTyping B T
      (twoPortTemplate (numberedOppositeDiamond period m oldTag t.code))
      (numberedOppositeDiamondTag tag oldTag) := by
  let g := numberedOppositeDiamond period m oldTag t.code
  let u := twoPortTemplate g
  let newTag := numberedOppositeDiamondTag tag oldTag
  have oldPorts : 2 ≤ t.code.vertices := by unfold Template.code; simp [boundary]
  have newPorts : 2 ≤ g.vertices := by change 2 ≤ t.code.vertices+2; omega
  have roundTrip : u.code = g := twoPortTemplate_code_of_ports g newPorts
  have count : u.privateCount = t.privateCount+2 := by
    change t.code.vertices+2-2 = _
    simp [Template.code,boundary,Nat.add_comm]
  refine ⟨roundTrip.symm ▸ numberedOppositeDiamond_valid_palette period m oldTag t.code oldPorts typed.valid,?_,?_,?_⟩
  · have original :=
      typed.reserved
    change t.unaries.filter (fun row => !(decide (row.2 < m))) =
      (List.range t.privateCount).map (fun j => (t.boundary+j,m+(tag (t.boundary+j)).val)) at original
    have oldTags :
        ((t.unaries.map shiftDiamondMark).filter (fun row => !(decide (row.2 < m)))) =
          ((List.range t.privateCount).map (fun j => (t.boundary+j,m+(tag (t.boundary+j)).val))).map shiftDiamondMark := by
      rw [List.filter_map]
      change (t.unaries.filter (fun row => !(decide (row.2 < m)))).map _ = _
      rw [original]
    let marks := [(2,m+oldTag.val),(3,m+oldTag.val)]
    let reserved (j : ℕ) := (2+j,m+(newTag (2+j)).val)
    have keep : marks.filter (fun row => !(decide (row.2 < m))) = marks := by
      simp [marks,show ¬ m+oldTag.val < m from by omega]
    change (marks ++ t.unaries.map shiftDiamondMark).filter (fun row => !(decide (row.2 < m))) =
      (List.range u.privateCount).map reserved
    rw [List.filter_append,keep,oldTags,count]
    have first : reserved 0 = (2,m+oldTag.val) := by
      change (2,m+(numberedOppositeDiamondTag tag oldTag (0+2)).val) = _
      rw [numberedOppositeDiamondTag_shift,left]
    have second : reserved 1 = (3,m+oldTag.val) := by
      change (3,m+(numberedOppositeDiamondTag tag oldTag (1+2)).val) = _
      rw [numberedOppositeDiamondTag_shift,right]
    have retained (j : ℕ) : reserved (j+1+1) = shiftDiamondMark (t.boundary+j,m+(tag (t.boundary+j)).val) := by
      unfold reserved shiftDiamondMark
      rw [boundary,show 2+(j+1+1) = (2+j)+2 from by omega]
      simp only [newTag,numberedOppositeDiamondTag_shift]
    simp only [marks,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.succ_eq_add_one,
      first,second,List.cons_append,List.nil_append]
    apply congrArg (fun xs => (2,m+oldTag.val) :: (3,m+oldTag.val) :: xs)
    apply List.map_congr_left
    intro j _
    exact (retained j).symm
  · intro e member
    change e ∈ numberedDiamondArms period ++ t.edges.map shiftDiamondEdge at member
    rcases List.mem_append.mp member with arm | old
    · have different : oldTag ≠ Fin.rev oldTag := by fin_cases oldTag <;> decide
      simp only [numberedDiamondArms,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_replicate] at arm
      rcases arm with ((rfl | ⟨_,rfl⟩) | ⟨_,rfl⟩) | rfl
      all_goals
        change B 0 (newTag _) (newTag _)
        rw [primitive]
        simpa [crossPolicy,newTag,numberedOppositeDiamondTag,left,right] using different
    · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp old
      change B ⟨a.2.2,_⟩ (newTag (a.1+2)) (newTag (a.2.1+2))
      simpa only [newTag,numberedOppositeDiamondTag_shift] using typed.edges a mem
  · intro row member ordinary
    change row ∈ [(2,m+oldTag.val),(3,m+oldTag.val)] ++ t.unaries.map shiftDiamondMark at member
    rcases List.mem_append.mp member with label | old
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at label
      rcases label with rfl | rfl <;> omega
    · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp old
      have earlier := (typed.marks a mem ordinary).2
      exact ⟨by change 2 ≤ a.1+2; omega,by simpa only [shiftDiamondMark,newTag,
        numberedOppositeDiamondTag_shift] using earlier⟩

end SymPlGH.TwoSorted
