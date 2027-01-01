module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinParabolicChords
public import Mathlib.Data.Finset.Sort
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Order.RelIso.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Increasing boundary points with isolated pairwise crossings

When a new rightmost port is added to the parabola, its new chords
only meet one another at that port. For a particular old crossing and
an old port, a single value of the new coordinate could put the new
chord through that crossing. Choosing the new coordinate beyond the
finite set of those values gives general position.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open ParabolicChord

noncomputable section

def ParabolicChord.EndpointsIn (ports : Finset ℝ) (chord : ParabolicChord) : Prop :=
  chord.left ∈ ports ∧ chord.right ∈ ports

def GeneralPosition (ports : Finset ℝ) : Prop :=
  ∀ first second third : ParabolicChord,
    first.EndpointsIn ports → second.EndpointsIn ports → third.EndpointsIn ports →
    first ≠ second → first ≠ third → second ≠ third →
    ∀ x, first.Meets second x → ¬ first.Meets third x

def BooleanCSPCaiGorensteinParabolicBoundary.crossingAbscissa {K : Type*} [Field K] (a b c d : K) : K :=
  (a * b - c * d) / (a + b - c - d)
open BooleanCSPCaiGorensteinParabolicBoundary

def forbiddenPort {K : Type*} [Field K] (a b c d old : K) : K :=
  let x := crossingAbscissa a b c d
  x + (x - a) * (b - x) / (x - old)

private def forbiddenPorts (ports : Finset ℝ) : Finset ℝ :=
  (ports ×ˢ (ports ×ˢ (ports ×ˢ (ports ×ˢ ports)))).image
    (fun p => forbiddenPort p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

private theorem crossingAbscissa_eq {first second : ParabolicChord} {x : ℝ}
    (different : first ≠ second) (meet : first.Meets second x) :
    crossingAbscissa first.left first.right second.left second.right = x := by
  have slopes : first.left + first.right - second.left - second.right ≠ 0 := by
    rcases alternating_of_meets different meet with ⟨first, _, last⟩ | ⟨first, _, last⟩ <;> linarith
  symm
  apply (eq_div_iff slopes).mpr
  have equation := meet.2.2
  unfold ParabolicChord.height at equation
  nlinarith

private theorem no_meet_shared_right {first second : ParabolicChord} {x : ℝ}
    (different : first ≠ second) (meet : first.Meets second x) : first.right ≠ second.right := by
  rcases alternating_of_meets different meet with ⟨_, _, order⟩ | ⟨_, _, order⟩
  · exact ne_of_lt order
  · exact ne_of_gt order

private theorem freshChord_forbidden
    {ports : Finset ℝ} {newPort x : ℝ} (newLargest : ∀ p ∈ ports, p < newPort)
    {first second third : ParabolicChord}
    (firstPorts : first.EndpointsIn (insert newPort ports))
    (secondPorts : second.EndpointsIn (insert newPort ports))
    (thirdPorts : third.EndpointsIn (insert newPort ports))
    (firstSecond : first ≠ second) (firstThird : first ≠ third) (secondThird : second ≠ third)
    (oldMeet : first.Meets second x) (newMeet : first.Meets third x) (fresh : third.right = newPort) :
    newPort ∈ forbiddenPorts ports := by
  have oldLeft (chord : ParabolicChord) (ends : chord.EndpointsIn (insert newPort ports)) :
      chord.left ∈ ports := by
    rcases Finset.mem_insert.mp ends.1 with left | present
    · have rightLe : chord.right ≤ newPort := by
        rcases Finset.mem_insert.mp ends.2 with right | present
        · exact right.le
        · exact (newLargest _ present).le
      exact False.elim ((not_lt_of_ge rightLe) (left ▸ chord.ordered))
    · exact present
  have otherMeet : second.Meets third x :=
    ⟨oldMeet.2.1, newMeet.2.1, oldMeet.2.2.symm.trans newMeet.2.2⟩
  have firstRight : first.right ∈ ports :=
    (Finset.mem_insert.mp firstPorts.2).resolve_left (fresh ▸ no_meet_shared_right firstThird newMeet)
  have secondRight : second.right ∈ ports :=
    (Finset.mem_insert.mp secondPorts.2).resolve_left (fresh ▸ no_meet_shared_right secondThird otherMeet)
  have newHeight := newMeet.2.2
  have newRead : newPort = x + first.height x / (x - third.left) := by
    have den : x - third.left ≠ 0 := (sub_pos.mpr newMeet.2.1.1).ne'
    have equation : newPort - x = first.height x / (x - third.left) := by
      apply (eq_div_iff den).mpr
      change first.height x = (x - third.left) * (third.right - x) at newHeight
      rw [fresh] at newHeight
      linarith [newHeight, mul_comm (newPort - x) (x - third.left)]
    linarith
  refine Finset.mem_image.mpr ⟨(first.left, first.right, second.left, second.right, third.left), ?_, ?_⟩
  · simp [oldLeft first firstPorts, firstRight, oldLeft second secondPorts, secondRight, oldLeft third thirdPorts]
  · change forbiddenPort first.left first.right second.left second.right third.left = newPort
    unfold forbiddenPort
    rw [crossingAbscissa_eq firstSecond oldMeet]
    exact newRead.symm

private theorem generalPosition_insert {ports : Finset ℝ} {newPort : ℝ}
    (old : GeneralPosition ports) (largest : ∀ p ∈ ports, p < newPort) (avoid : newPort ∉ forbiddenPorts ports) :
    GeneralPosition (insert newPort ports) := by
  intro first second third hasFirst hasSecond hasThird firstSecond firstThird secondThird x firstMeet thirdMeet
  have secondMeet : second.Meets third x :=
    ⟨firstMeet.2.1, thirdMeet.2.1, firstMeet.2.2.symm.trans thirdMeet.2.2⟩
  by_cases newThird : third.right = newPort
  · exact avoid (freshChord_forbidden largest hasFirst hasSecond hasThird firstSecond firstThird secondThird
      firstMeet thirdMeet newThird)
  by_cases newSecond : second.right = newPort
  · exact avoid (freshChord_forbidden largest hasFirst hasThird hasSecond firstThird firstSecond secondThird.symm
      thirdMeet firstMeet newSecond)
  by_cases newFirst : first.right = newPort
  · exact avoid (freshChord_forbidden largest hasSecond hasThird hasFirst secondThird firstSecond.symm firstThird.symm
      secondMeet firstMeet.symm newFirst)
  have older (chord : ParabolicChord) (ends : chord.EndpointsIn (insert newPort ports))
      (right : chord.right ≠ newPort) : chord.EndpointsIn ports := by
    have oldRight := (Finset.mem_insert.mp ends.2).resolve_left right
    have leftNe : chord.left ≠ newPort :=
      ne_of_lt (chord.ordered.trans (largest _ oldRight))
    exact ⟨(Finset.mem_insert.mp ends.1).resolve_left leftNe, oldRight⟩
  exact old first second third (older first hasFirst newFirst) (older second hasSecond newSecond)
    (older third hasThird newThird) firstSecond firstThird secondThird x firstMeet thirdMeet

private theorem exists_generalPosition (n : ℕ) :
    ∃ ports : Finset ℝ, ports.card = n ∧ GeneralPosition ports := by
  induction n with
  | zero =>
      refine ⟨∅, rfl, ?_⟩
      intro first second third endpoints
      exact False.elim ((Finset.notMem_empty _) endpoints.1)
  | succ n ih =>
      obtain ⟨ports, count, good⟩ := ih
      let excluded := ports ∪ forbiddenPorts ports
      obtain ⟨bound, upper⟩ : BddAbove (excluded : Set ℝ) := excluded.finite_toSet.bddAbove
      let newPort := bound + 1
      have beyond (p : ℝ) (member : p ∈ excluded) : p < newPort := by
        have le : p ≤ bound := upper member
        dsimp [newPort]
        linarith
      have largest (p : ℝ) (member : p ∈ ports) : p < newPort := beyond p (Finset.mem_union_left _ member)
      have fresh : newPort ∉ ports := fun member => (lt_irrefl _) (largest _ member)
      have avoid : newPort ∉ forbiddenPorts ports := fun member =>
        (lt_irrefl _) (beyond _ (Finset.mem_union_right _ member))
      exact ⟨insert newPort ports, by simp [fresh, count], generalPosition_insert good largest avoid⟩

/-- Increasing coordinates for the boundary vertices of a complete
chord arrangement. No three distinct open chords pass through the
same point. -/
structure ParabolicBoundary (n : ℕ) where
  position : Fin n ↪o ℝ
  noTriple : ∀ first second third : ParabolicChord,
    first.left ∈ Set.range position → first.right ∈ Set.range position →
    second.left ∈ Set.range position → second.right ∈ Set.range position →
    third.left ∈ Set.range position → third.right ∈ Set.range position →
    first ≠ second → first ≠ third → second ≠ third →
    ∀ x, first.Meets second x → ¬ first.Meets third x

/-- A complete parabolic chord arrangement exists at every arity. -/
theorem parabolicBoundary_nonempty (n : ℕ) : Nonempty (ParabolicBoundary n) := by
  obtain ⟨ports, count, position⟩ := exists_generalPosition n
  let coordinates := ports.orderEmbOfFin count
  refine ⟨⟨coordinates, ?_⟩⟩
  intro first second third firstLeft firstRight secondLeft secondRight thirdLeft thirdRight
  have within {x : ℝ} (member : x ∈ Set.range coordinates) : x ∈ ports := by
    obtain ⟨i, rfl⟩ := member
    exact ports.orderEmbOfFin_mem count i
  exact position first second third ⟨within firstLeft, within firstRight⟩
    ⟨within secondLeft, within secondRight⟩ ⟨within thirdLeft, within thirdRight⟩


/-- Compute the abscissa from the four integer endpoints of two chords. -/
def parabolicCrossingValue (a b c d : ℕ) : ℚ := crossingAbscissa (a : ℚ) b c d

theorem cast_parabolicCrossingValue_eq_of_meets {a b c d : ℕ}
    {first second : ParabolicChord} {x : ℝ}
    (aEq : first.left = a) (bEq : first.right = b)
    (cEq : second.left = c) (dEq : second.right = d)
    (different : first ≠ second) (meet : first.Meets second x) :
    (parabolicCrossingValue a b c d : ℝ) = x := by
  have geometry := crossingAbscissa_eq different meet
  rw [aEq, bEq, cEq, dEq] at geometry
  unfold parabolicCrossingValue crossingAbscissa at *
  push_cast
  exact geometry

/-- The rational crossing exclusion computed from the five old coordinates. -/
def parabolicForbiddenValue (a b c d p : ℕ) : ℚ := forbiddenPort (a : ℚ) b c d p

/-- The rational positions at which a fresh rightmost port could
introduce a triple crossing. The list has one value per ordered
quintuple of old ports. -/
def forbiddenParabolicPorts (ports : List ℕ) : List ℚ :=
  ports.flatMap fun a => ports.flatMap fun b => ports.flatMap fun c =>
    ports.flatMap fun d => ports.map fun p => parabolicForbiddenValue a b c d p

private theorem forbiddenParabolicPorts_length (ports : List ℕ) :
    (forbiddenParabolicPorts ports).length = ports.length ^ 5 := by
  simp [forbiddenParabolicPorts, List.length_flatMap, List.map_const',
    pow_succ, mul_assoc]

private theorem cast_forbiddenPort (a b c d p : ℕ) :
    ((forbiddenPort (a : ℚ) b c d p : ℚ) : ℝ) =
      forbiddenPort (a : ℝ) b c d p := by
  push_cast [forbiddenPort, crossingAbscissa]
  rfl

private theorem mem_forbiddenParabolicPorts {ports : List ℕ} {p : ℕ}
    (bad : (p : ℝ) ∈ forbiddenPorts (ports.toFinset.image fun a : ℕ => (a : ℝ))) :
    (p : ℚ) ∈ forbiddenParabolicPorts ports := by
  obtain ⟨⟨a, b, c, d, e⟩, fields, h⟩ := Finset.mem_image.mp bad
  simp only [Finset.mem_product] at fields
  obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩, ⟨e, he, rfl⟩⟩ :=
    And.intro (Finset.mem_image.mp fields.1) <|
      And.intro (Finset.mem_image.mp fields.2.1) <|
      And.intro (Finset.mem_image.mp fields.2.2.1) <|
      And.intro (Finset.mem_image.mp fields.2.2.2.1) (Finset.mem_image.mp fields.2.2.2.2)
  simp only [List.mem_toFinset] at ha hb hc hd he
  have eq : parabolicForbiddenValue a b c d e = (p : ℚ) :=
    Rat.cast_injective (α := ℝ) (by simpa only [parabolicForbiddenValue, cast_forbiddenPort, Rat.cast_natCast] using h)
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb,
    List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr ⟨d, hd,
      List.mem_map.mpr ⟨e, he, eq⟩⟩⟩⟩⟩

/-- The next candidates occupy a window of one more slot than there
are ordered quintuples of old ports. -/
def parabolicPortCandidates (ports : List ℕ) : List ℕ :=
  (List.range (ports.length ^ 5 + 1)).map (fun index => ports.headD 0 + index + 1)

private theorem parabolicPortCandidates_card (ports : List ℕ) :
    (parabolicPortCandidates ports).toFinset.card = ports.length ^ 5 + 1 := by
  unfold parabolicPortCandidates
  rw [List.toFinset_card_of_nodup]
  · simp
  · apply List.Nodup.map _ List.nodup_range
    intro a b h
    change ports.headD 0 + a + 1 = ports.headD 0 + b + 1 at h
    omega

/-- The first admissible integer above the head of the descending
boundary list. The fallback is unreachable on all lists. -/
def nextParabolicPort (ports : List ℕ) : ℕ :=
  ((parabolicPortCandidates ports).find?
    (fun p : ℕ => decide ((p : ℚ) ∉ forbiddenParabolicPorts ports))).getD 0

theorem nextParabolicPort_bounds (ports : List ℕ) :
    ports.headD 0 < nextParabolicPort ports ∧
      nextParabolicPort ports ≤ ports.headD 0 + ports.length ^ 5 + 1 ∧
      (nextParabolicPort ports : ℚ) ∉ forbiddenParabolicPorts ports := by
  let candidates := parabolicPortCandidates ports
  let bad := forbiddenParabolicPorts ports
  let admissible (p : ℕ) := decide ((p : ℚ) ∉ bad)
  have enough : candidates.toFinset.card = ports.length ^ 5 + 1 :=
    parabolicPortCandidates_card ports
  have bound := List.toFinset_card_le bad
  rw [forbiddenParabolicPorts_length ports] at bound
  cases found : candidates.find? admissible with
  | none =>
    have covered : (candidates.toFinset.image fun p : ℕ => (p : ℚ)) ⊆ bad.toFinset := by
      intro val mem
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp mem
      have fail := (List.find?_eq_none.mp found) p (List.mem_toFinset.mp hp)
      exact List.mem_toFinset.mpr (by simpa [admissible] using fail)
    have hcard := Finset.card_le_card covered
    rw [Finset.card_image_of_injective _ (Nat.cast_injective (R := ℚ)), enough] at hcard
    omega
  | some p =>
    have eq : nextParabolicPort ports = p := by
      unfold nextParabolicPort
      change (candidates.find? admissible).getD 0 = p
      rw [found]
      rfl
    rw [eq]
    have valid : admissible p := List.find?_some found
    have member := List.mem_of_find?_eq_some found
    obtain ⟨index, range, rfl⟩ := List.mem_map.mp member
    have lt := List.mem_range.mp range
    exact ⟨by omega, by omega, of_decide_eq_true valid⟩

/-- A descending list of integer coordinates with no triple open
chord intersection. -/
def IsParabolicPortList (ports : List ℕ) : Prop :=
  ports.Pairwise (· > ·) ∧
    GeneralPosition (ports.toFinset.image fun a : ℕ => (a : ℝ))

theorem isParabolicPortList_nil : IsParabolicPortList [] := by
  refine ⟨List.Pairwise.nil, ?_⟩
  intro first second third ends
  simpa using ends.1

theorem isParabolicPortList_cons_next (ports : List ℕ) (good : IsParabolicPortList ports) :
    IsParabolicPortList (nextParabolicPort ports :: ports) := by
  have spec := nextParabolicPort_bounds ports
  have above (p : ℕ) (member : p ∈ ports) : p < nextParabolicPort ports := by
    cases ports with
    | nil => cases member
    | cons first rest =>
      have below : p ≤ first := by
        rcases List.mem_cons.mp member with eq | restMem
        · exact eq.le
        · exact ((List.pairwise_cons.mp good.1).1 _ restMem).le
      exact below.trans_lt spec.1
  refine ⟨List.pairwise_cons.mpr ⟨fun p hp => above p hp, good.1⟩, ?_⟩
  simp only [List.toFinset_cons, Finset.image_insert]
  apply generalPosition_insert good.2
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact_mod_cast above p (List.mem_toFinset.mp hp)
  · intro bad
    exact spec.2.2 (mem_forbiddenParabolicPorts bad)

end

end SymPlGH.Bridge.CaiGorenstein
