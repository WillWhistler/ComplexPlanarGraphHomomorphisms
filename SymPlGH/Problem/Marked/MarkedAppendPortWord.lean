module

public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedPins
public import SymPlGH.Problem.TwoSorted.TwoSortedEffectiveProduct

/-!
# Add a literal mark interval at one exposed vertex

There is no change to the graph or to the numbered ports.
Only the chosen mark row is extended. Its original boundary
colour accounts for every added factor and for its charge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool} (G : ResidueBoundaryGadget R word) (i : Fin n)

def addRows
    (lword : List (Fin P.leftFields.length)) (rword : List (Fin P.rightFields.length)) :
    ResidueBoundaryGadget R word where
  input := {
    graph := G.input.graph
    leftMarks := fun v => G.input.leftMarks v ++ if .inl v = G.ports i then lword else []
    rightMarks := fun v => G.input.rightMarks v ++ if .inr v = G.ports i then rword else [] }
  ports := G.ports
  typed := G.typed
  ordered := G.ordered
  legal := by
    constructor
    · intro v off
      have outside : Sum.inl v ≠ G.ports i := fun eq => off ⟨i,eq.symm⟩
      simpa only [ite_eq_right outside,List.append_nil] using G.legal.1 v off
    · intro v off
      have outside : Sum.inr v ≠ G.ports i := fun eq => off ⟨i,eq.symm⟩
      simpa only [ite_eq_right outside,List.append_nil] using G.legal.2 v off

def changeMarkShore {side other : Bool} (h : side = other)
    (extra : List (ShoreMark P side)) : List (ShoreMark P other) :=
  h ▸ extra

private theorem wordValue_change_left {side : Bool} (h : side = false)
    (extra : List (ShoreMark P side)) (x : Fin l)
    (value : Fin l ⊕ Fin r) (atValue : value = .inl x) (typed : shoreSide value = side) :
    ((changeMarkShore h extra).map (fun m => P.leftFields.get m x)).prod =
      shoreWordValue P side extra ⟨value,typed⟩ := by
  subst side
  subst value
  rfl

private theorem wordValue_change_right {side : Bool} (h : side = true)
    (extra : List (ShoreMark P side)) (x : Fin r)
    (value : Fin l ⊕ Fin r) (atValue : value = .inr x) (typed : shoreSide value = side) :
    ((changeMarkShore h extra).map (fun m => P.rightFields.get m x)).prod =
      shoreWordValue P side extra ⟨value,typed⟩ := by
  subst side
  subst value
  rfl

/-- Keep the original vertex and append the indicated part of the
mark word. The graph and every physical boundary address are literal. -/
def appendPortWord (extra : List (ShoreMark P (word i))) : ResidueBoundaryGadget R word :=
  match on : word i with
  | false => G.addRows i (changeMarkShore on extra) []
  | true => G.addRows i [] (changeMarkShore on extra)

/-- The mark contribution in the two current components. Only
the component belonging to the marked site changes. -/
def markWordCharge (R : ResiduePalette P) (side : Bool) (extra : List (ShoreMark P side)) :
    R.PortCurrent :=
  match side with
  | false => (((extra.map R.left_grade).sum : ZMod R.leftOrder),0)
  | true => (0,((extra.map R.right_grade).sum : ZMod R.rightOrder))

set_option backward.isDefEq.respectTransparency false in
/-- Appending marks to a port lowers its current by the mark-word charge of the appended marks. -/
theorem appendPortWord_current (extra : List (ShoreMark P (word i))) :
    (G.appendPortWord i extra).portCurrent i = G.portCurrent i - markWordCharge R (word i) extra := by
  have onShore := G.typed i
  unfold appendPortWord
  split
  next on =>
    rcases root : G.ports i with u | u
    · have charge : markWordCharge R (word i) extra =
          ((((changeMarkShore on extra).map R.left_grade).sum : ZMod R.leftOrder),0) := by
        have eval (s : Bool) (marks : List (ShoreMark P s)) (fit : s = false) :
            markWordCharge R s marks =
              ((((changeMarkShore fit marks).map R.left_grade).sum : ZMod R.leftOrder),0) := by
          subst s
          rfl
        exact eval (word i) extra on
      rw [charge]
      change R.vertexCurrent (G.addRows i (changeMarkShore on extra) []).input (G.ports i) =
        R.vertexCurrent G.input (G.ports i) - _
      rw [root]
      ext <;> simp [ResiduePalette.vertexCurrent,ResiduePalette.currentAt,addRows,
        root,sub_sub]
    · rw [root,on] at onShore
      cases onShore
  next on =>
    rcases root : G.ports i with u | u
    · rw [root,on] at onShore
      cases onShore
    · have charge : markWordCharge R (word i) extra =
          (0,(((changeMarkShore on extra).map R.right_grade).sum : ZMod R.rightOrder)) := by
        have eval (s : Bool) (marks : List (ShoreMark P s)) (fit : s = true) :
            markWordCharge R s marks =
              (0,(((changeMarkShore fit marks).map R.right_grade).sum : ZMod R.rightOrder)) := by
          subst s
          rfl
        exact eval (word i) extra on
      rw [charge]
      change R.vertexCurrent (G.addRows i [] (changeMarkShore on extra)).input (G.ports i) =
        R.vertexCurrent G.input (G.ports i) - _
      rw [root]
      ext <;> simp [ResiduePalette.vertexCurrent,ResiduePalette.currentAt,addRows,
        root,sub_sub]

private def wordOnPin {X M K : Type} [CommSemiring K]
    (read : M → X → K) (word : List M) (pin : Option X) : K :=
  pin.elim 1 (fun x => (word.map (fun m => read m x)).prod)

private theorem pinnedWord_append {X M K : Type} [DecidableEq X] [CommSemiring K]
    (read : M → X → K) (old extra : List M) (pin : Option X) (p : X)
    (empty : pin = none → extra = []) :
    pinnedMarkWeight read (old ++ extra) pin p =
      pinnedMarkWeight read old pin p * wordOnPin read extra pin := by
  cases pin with
  | none => simp [empty,wordOnPin]
  | some x =>
    by_cases same : p = x
    · subst p
      simp [pinnedMarkWeight,wordOnPin,List.map_append]
    · simp [pinnedMarkWeight,wordOnPin,same]

private theorem addRows_tensor
    (lword : List (Fin P.leftFields.length)) (rword : List (Fin P.rightFields.length))
    (pins : Fin n → Fin l ⊕ Fin r)
    (good : ∀ j, shoreSide (pins j) = word j) :
    let leftPin (v : Fin G.input.graph.val.leftVertices) := (portState G.ports pins (.inl v)).bind leftState
    let rightPin (v : Fin G.input.graph.val.rightVertices) := (portState G.ports pins (.inr v)).bind rightState
    (G.addRows i lword rword).tensor pins = G.tensor pins *
      ((∏ v, wordOnPin P.leftFields.get (if Sum.inl v = G.ports i then lword else []) (leftPin v)) *
      (∏ v, wordOnPin P.rightFields.get (if Sum.inr v = G.ports i then rword else []) (rightPin v))) := by
  intro leftPin rightPin
  have left (v : Fin G.input.graph.val.leftVertices) :
      leftPin v = none → (if Sum.inl v = G.ports i then lword else []) = [] := by
    intro no
    apply ite_eq_right
    intro hit
    have shore := good i
    rw [← G.typed i,← hit] at shore
    have read : portState G.ports pins (.inl v) = some (pins i) :=
      hit ▸ portState_atPort G.ports pins i
    change (portState G.ports pins (.inl v)).bind leftState = none at no
    rw [read] at no
    rcases h : pins i with a | b
    · rw [h] at no
      cases no
    · rw [h] at shore
      cases shore
  have right (v : Fin G.input.graph.val.rightVertices) :
      rightPin v = none → (if Sum.inr v = G.ports i then rword else []) = [] := by
    intro no
    apply ite_eq_right
    intro hit
    have shore := good i
    rw [← G.typed i,← hit] at shore
    have read : portState G.ports pins (.inr v) = some (pins i) :=
      hit ▸ portState_atPort G.ports pins i
    change (portState G.ports pins (.inr v)).bind rightState = none at no
    rw [read] at no
    rcases h : pins i with a | b
    · rw [h] at shore
      cases shore
    · rw [h] at no
      cases no
  rw [tensor,tensor,ite_eq_left good,ite_eq_left good]
  change (G.addRows i lword rword).input.pinnedValue leftPin rightPin = _
  unfold FieldedInput.pinnedValue weightedEdgeTableValue
  simp only [addRows]
  simp_rw [pinnedWord_append P.leftFields.get _ _ _ _ (left _),
    pinnedWord_append P.rightFields.get _ _ _ _ (right _),
    Finset.prod_mul_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  dsimp only [leftPin,rightPin]
  ac_rfl

private theorem wordOnPin_empty {X M K : Type} [CommSemiring K]
    (read : M → X → K) (pin : Option X) :
    wordOnPin read [] pin = 1 := by cases pin <;> rfl

private theorem left_pin_witness (v : Fin l ⊕ Fin r) (typed : shoreSide v = false) :
    ∃ x : Fin l, v = .inl x := by
  cases v with
  | inl x => exact ⟨x,rfl⟩
  | inr y => cases typed

private theorem right_pin_witness (v : Fin l ⊕ Fin r) (typed : shoreSide v = true) :
    ∃ x : Fin r, v = .inr x := by
  cases v with
  | inl x => cases typed
  | inr y => exact ⟨y,rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Appending fields at the chosen site multiplies the pinned
tensor by their literal product at the old port colour. -/
theorem appendPortWord_tensor (extra : List (ShoreMark P (word i))) (pins : Fin n → Fin l ⊕ Fin r)
    (atSite : shoreSide (pins i) = word i) :
    (G.appendPortWord i extra).tensor pins = G.tensor pins * shoreWordValue P (word i) extra ⟨pins i,atSite⟩ := by
  classical
  by_cases good : ∀ j, shoreSide (pins j) = word j
  · unfold appendPortWord
    split
    next on =>
      rcases root : G.ports i with v | v
      · obtain ⟨x,pin⟩ := left_pin_witness (pins i) (atSite.trans on)
        have read : (portState G.ports pins (.inl v)).bind leftState = some x := by
          rw [← root,portState_atPort,pin]
          rfl
        have rootRows := G.addRows_tensor i (changeMarkShore on extra) [] pins good
        rw [root] at rootRows
        simp only [Sum.inl.injEq,Sum.inr_ne_inl,ite_false,wordOnPin_empty,Finset.prod_const_one,mul_one] at rootRows
        have factor (j : Fin G.input.graph.val.leftVertices) :
            wordOnPin P.leftFields.get (if j = v then changeMarkShore on extra else [])
              ((portState G.ports pins (.inl j)).bind leftState) =
            if j = v then ((changeMarkShore on extra).map (fun m => P.leftFields.get m x)).prod else 1 := by
          by_cases same : j = v
          · subst j
            simp [read,wordOnPin]
          · rw [ite_eq_right same, ite_eq_right same, wordOnPin_empty]
        simp_rw [factor] at rootRows
        simp only [Finset.prod_ite_eq',Finset.mem_univ,ite_true] at rootRows
        rw [rootRows]
        exact congrArg (G.tensor pins * ·) (wordValue_change_left on extra x (pins i) pin atSite)
      · have typed := G.typed i
        rw [root,on] at typed
        cases typed
    next on =>
      rcases root : G.ports i with v | v
      · have typed := G.typed i
        rw [root,on] at typed
        cases typed
      · obtain ⟨y,pin⟩ := right_pin_witness (pins i) (atSite.trans on)
        have read : (portState G.ports pins (.inr v)).bind rightState = some y := by
          rw [← root,portState_atPort,pin]
          rfl
        have rootRows := G.addRows_tensor i [] (changeMarkShore on extra) pins good
        rw [root] at rootRows
        simp only [Sum.inr.injEq,Sum.inl_ne_inr,ite_false,wordOnPin_empty,Finset.prod_const_one,one_mul] at rootRows
        have factor (j : Fin G.input.graph.val.rightVertices) :
            wordOnPin P.rightFields.get (if j = v then changeMarkShore on extra else [])
              ((portState G.ports pins (.inr j)).bind rightState) =
            if j = v then ((changeMarkShore on extra).map (fun m => P.rightFields.get m y)).prod else 1 := by
          by_cases same : j = v
          · subst j
            simp [read,wordOnPin]
          · rw [ite_eq_right same, ite_eq_right same, wordOnPin_empty]
        simp_rw [factor] at rootRows
        simp only [Finset.prod_ite_eq',Finset.mem_univ,ite_true] at rootRows
        rw [rootRows]
        exact congrArg (G.tensor pins * ·) (wordValue_change_right on extra y (pins i) pin atSite)
  · simp only [tensor,ite_eq_right good,zero_mul]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
