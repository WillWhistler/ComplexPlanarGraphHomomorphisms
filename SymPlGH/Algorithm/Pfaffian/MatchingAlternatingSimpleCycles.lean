module

public import SymPlGH.Algorithm.Pfaffian.MatchingAlternatingCycleFactors

/-!
# Edge-simple alternating cycles

The two traversals of a labelled difference edge lie in opposite cycles
of the tagged alternating-step permutation. Consequently, the labelled
edges along each tagged factor are pairwise distinct. This remains true
for a two-edge parallel cycle; neither statement uses a simple-graph
quotient that could identify the two labels.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

/-- Flipping the tag of an alternating state is an involution. -/
theorem alternatingTagFlip_involutive
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second) :
    Function.Involutive
      (alternatingTagFlip edges first second hfirst hsecond) := by
  intro state
  obtain ⟨⟨vertex, tag⟩, hdiff⟩ := state
  cases tag <;> rfl

/-- Reversing an alternating step keeps the tag. -/
@[simp] theorem alternatingEdgeReverse_tag
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    (alternatingEdgeReverse edges first second hfirst hsecond state).val.2 =
      state.val.2 := by
  obtain ⟨⟨vertex, tag⟩, hdiff⟩ := state
  cases tag <;> rfl

/-- An alternating difference step flips the selection tag. -/
@[simp] theorem alternatingDifferenceStep_tag
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    (alternatingDifferenceStep edges first second hfirst hsecond state).val.2 =
      !state.val.2 := by
  exact alternatingStep_tag edges first second hfirst hsecond state.val

/-- After an even number of alternating difference steps the tag of a state is its original tag. -/
theorem alternatingDifferenceStep_even_tag
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (count : ℕ) :
    (((alternatingDifferenceStep edges first second hfirst hsecond) ^
      (2 * count)) state).val.2 = state.val.2 := by
  have hval :
      (((alternatingDifferenceStep edges first second hfirst hsecond) ^
        (2 * count)) state).val =
      ((alternatingStep edges first second hfirst hsecond) ^
        (2 * count)) state.val := by
    simp only [alternatingDifferenceStep, Equiv.Perm.subtypePerm_pow,
      Equiv.Perm.subtypePerm_apply]
  rw [congrArg Prod.snd hval]
  exact alternatingStep_even_tag edges first second hfirst hsecond
    state.val count

/-- After an odd number of alternating difference steps the tag of a state is the negation of its
    original tag. -/
theorem alternatingDifferenceStep_odd_tag
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (count : ℕ) :
    (((alternatingDifferenceStep edges first second hfirst hsecond) ^
      (2 * count + 1)) state).val.2 = !state.val.2 := by
  rw [show 2 * count + 1 = 1 + 2 * count by omega,
    pow_add, Equiv.Perm.mul_apply, pow_one,
    alternatingDifferenceStep_tag,
    alternatingDifferenceStep_even_tag]

/-- Edge reversal conjugates the alternating step to its inverse.
This is the dihedral relation between two fixed-point-free
involutions: flip the tag at a vertex and reverse a labelled edge. -/
theorem alternatingEdgeReverse_conjugates_step
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second) :
    let reverse := alternatingEdgeReverse edges first second hfirst hsecond
    let step := alternatingDifferenceStep edges first second hfirst hsecond
    reverse * step * reverse = step⁻¹ := by
  let reverse := alternatingEdgeReverse edges first second hfirst hsecond
  let step := alternatingDifferenceStep edges first second hfirst hsecond
  let flip := alternatingTagFlip edges first second hfirst hsecond
  have hreverse : reverse = flip * step := rfl
  have hflipTwo : flip * flip = 1 := by
    apply Equiv.ext
    intro state
    exact alternatingTagFlip_involutive edges first second
      hfirst hsecond state
  have hreverseTwo : reverse * reverse = 1 := by
    apply Equiv.ext
    intro state
    exact alternatingEdgeReverse_involutive edges first second
      hfirst hsecond state
  have hflipInv : flip⁻¹ = flip :=
    inv_eq_of_mul_eq_one_right hflipTwo
  have hreverseInv : reverse⁻¹ = reverse :=
    inv_eq_of_mul_eq_one_right hreverseTwo
  have hstep : step = flip * reverse := by
    calc
      step = (flip * flip) * step := by rw [hflipTwo, one_mul]
      _ = flip * reverse := by rw [mul_assoc, ← hreverse]
  change reverse * step * reverse = step⁻¹
  rw [hstep, mul_inv_rev, hflipInv, hreverseInv]
  calc
    reverse * (flip * reverse) * reverse =
        reverse * flip * (reverse * reverse) := by group
    _ = reverse * flip := by rw [hreverseTwo, mul_one]

/-- Reversing one labelled edge never remains in the same alternating
step orbit. An assumed return would give an odd tag change or a fixed
point of the edge-reversal involution at the midpoint. -/
theorem alternatingEdgeReverse_not_sameCycle
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    ¬(alternatingDifferenceStep edges first second hfirst hsecond).SameCycle state
        (alternatingEdgeReverse edges first second hfirst hsecond state) := by
  let reverse := alternatingEdgeReverse edges first second hfirst hsecond
  let step := alternatingDifferenceStep edges first second hfirst hsecond
  intro hsame
  obtain ⟨count, hreturn⟩ := hsame.exists_nat_pow_eq
  have hreverseTwo : reverse * reverse = 1 := by
    apply Equiv.ext
    intro x
    exact alternatingEdgeReverse_involutive edges first second
      hfirst hsecond x
  have hconjugate : reverse * step * reverse = step⁻¹ :=
    alternatingEdgeReverse_conjugates_step
      edges first second hfirst hsecond
  have hcomm : reverse * step = step⁻¹ * reverse := by
    calc
      reverse * step = (reverse * step * reverse) * reverse := by
        rw [mul_assoc, hreverseTwo, mul_one]
      _ = step⁻¹ * reverse := by rw [hconjugate]
  have hcommPow (n : ℕ) :
      reverse * step ^ n = (step⁻¹) ^ n * reverse := by
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          reverse * step ^ (n + 1) =
              (reverse * step ^ n) * step := by rw [pow_succ, mul_assoc]
          _ = ((step⁻¹) ^ n * reverse) * step := by rw [ih]
          _ = (step⁻¹) ^ n * (step⁻¹ * reverse) := by
            rw [mul_assoc, hcomm]
          _ = (step⁻¹) ^ (n + 1) * reverse := by
            rw [pow_succ, mul_assoc]
  obtain ⟨half, hcount | hcount⟩ := Nat.even_or_odd' count
  · have hreturnEven : (step ^ (2 * half)) state = reverse state := by
      simpa only [hcount] using hreturn
    have hcancel : (step⁻¹) ^ half * step ^ (2 * half) =
        step ^ half := by
      rw [show 2 * half = half + half by omega,
        pow_add, inv_pow]
      simp
    have hfixed : reverse ((step ^ half) state) =
        (step ^ half) state := by
      calc
        reverse ((step ^ half) state) =
            (reverse * step ^ half) state := rfl
        _ = ((step⁻¹) ^ half * reverse) state := by rw [hcommPow]
        _ = ((step⁻¹) ^ half * step ^ (2 * half)) state := by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hreturnEven]
        _ = (step ^ half) state := by rw [hcancel]
    exact alternatingEdgeReverse_ne_self edges first second
      hfirst hsecond ((step ^ half) state) hfixed
  · have htag := congrArg
        (fun x : {state : Fin (2 * m) × Bool //
          DiffersAt edges first second hfirst hsecond state.1} => x.val.2)
        hreturn
    rw [hcount, alternatingDifferenceStep_odd_tag,
      alternatingEdgeReverse_tag] at htag
    cases h : state.val.2 <;> simp [h] at htag

/-- A tagged cycle factor traverses each labelled edge at most once.
The only other state carrying the same edge label is its reverse, and
that state lies in a different permutation cycle. -/
theorem alternatingEdge_injective_on_factor
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset) :
    Set.InjOn
      (fun state : {state : Fin (2 * m) × Bool //
          DiffersAt edges first second hfirst hsecond state.1} =>
        alternatingEdge edges first second hfirst hsecond state.val)
      cycle.supportFinset := by
  classical
  let step := alternatingDifferenceStep edges first second hfirst hsecond
  intro source hsource target htarget hrow
  rcases (alternatingEdge_eq_iff_eq_or_reverse
      edges first second hfirst hsecond source target).mp hrow with
    heq | heq
  · exact heq.symm
  · have hcycleOf : cycle = step.cycleOf source :=
      Equiv.Perm.cycle_is_cycleOf hsource hcycle
    have htargetCycle : step.SameCycle source target := by
      have ht : target ∈ (step.cycleOf source).supportFinset := by
        rw [← hcycleOf]
        exact htarget
      rw [Equiv.Perm.mem_supportFinset_cycleOf_iff'
        (alternatingDifferenceStep_ne_self edges first second
          hfirst hsecond source)] at ht
      exact ht
    subst target
    exact False.elim <|
      alternatingEdgeReverse_not_sameCycle
        edges first second hfirst hsecond source htargetCycle

/-- Switching the tag at a vertex is one alternating step after
reversing the currently selected edge. -/
theorem alternatingDifferenceStep_reverse_eq_tagFlip
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    alternatingDifferenceStep edges first second hfirst hsecond
        (alternatingEdgeReverse edges first second hfirst hsecond state) =
      alternatingTagFlip edges first second hfirst hsecond state := by
  apply Subtype.ext
  obtain ⟨⟨vertex, tag⟩, hdiff⟩ := state
  cases tag
  · simp [alternatingEdgeReverse, alternatingTagFlip,
      alternatingDifferenceStep, alternatingStep,
      matchingMate_involutive edges first hfirst vertex]
  · simp [alternatingEdgeReverse, alternatingTagFlip,
      alternatingDifferenceStep, alternatingStep,
      matchingMate_involutive edges second hsecond vertex]

/-- The two tags at one vertex lie in opposite tagged cycles. -/
theorem alternatingTagFlip_not_sameCycle
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    ¬(alternatingDifferenceStep edges first second hfirst hsecond).SameCycle
      state (alternatingTagFlip edges first second hfirst hsecond state) := by
  intro hsame
  rw [← alternatingDifferenceStep_reverse_eq_tagFlip
    edges first second hfirst hsecond state] at hsame
  have hreverse :
      (alternatingDifferenceStep edges first second hfirst hsecond).SameCycle
        state (alternatingEdgeReverse edges first second hfirst hsecond state) :=
    Equiv.Perm.sameCycle_apply_right.mp hsame
  exact alternatingEdgeReverse_not_sameCycle
    edges first second hfirst hsecond state hreverse

/-- The vertex projection is injective on each tagged factor. Hence a
factor is a vertex-simple alternating closed cycle, with a two-edge
parallel cycle represented by its two distinct vertices and labels. -/
theorem alternatingVertex_injective_on_factor
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset) :
    Set.InjOn
      (fun state : {state : Fin (2 * m) × Bool //
          DiffersAt edges first second hfirst hsecond state.1} => state.val.1)
      cycle.supportFinset := by
  classical
  let step := alternatingDifferenceStep edges first second hfirst hsecond
  intro source hsource target htarget hvertext
  have hcycleOf : cycle = step.cycleOf source :=
    Equiv.Perm.cycle_is_cycleOf hsource hcycle
  have htargetCycle : step.SameCycle source target := by
    have ht : target ∈ (step.cycleOf source).supportFinset := by
      rw [← hcycleOf]
      exact htarget
    rw [Equiv.Perm.mem_supportFinset_cycleOf_iff'
      (alternatingDifferenceStep_ne_self edges first second
        hfirst hsecond source)] at ht
    exact ht
  obtain ⟨⟨v, sourceTag⟩, hv⟩ := source
  obtain ⟨⟨w, targetTag⟩, hw⟩ := target
  change v = w at hvertext
  subst w
  cases sourceTag <;> cases targetTag
  · rfl
  · have htarget :
        (⟨(v, true), hw⟩ : {state : Fin (2 * m) × Bool //
          DiffersAt edges first second hfirst hsecond state.1}) =
          alternatingTagFlip edges first second hfirst hsecond
            ⟨(v, false), hv⟩ := by
      apply Subtype.ext
      rfl
    rw [htarget] at htargetCycle
    exact False.elim <|
      alternatingTagFlip_not_sameCycle edges first second
        hfirst hsecond ⟨(v, false), hv⟩ htargetCycle
  · have htarget :
        (⟨(v, false), hw⟩ : {state : Fin (2 * m) × Bool //
          DiffersAt edges first second hfirst hsecond state.1}) =
          alternatingTagFlip edges first second hfirst hsecond
            ⟨(v, true), hv⟩ := by
      apply Subtype.ext
      rfl
    rw [htarget] at htargetCycle
    exact False.elim <|
      alternatingTagFlip_not_sameCycle edges first second
        hfirst hsecond ⟨(v, true), hv⟩ htargetCycle
  · rfl

end
end SymPlGH.Algorithm.Pfaffian
