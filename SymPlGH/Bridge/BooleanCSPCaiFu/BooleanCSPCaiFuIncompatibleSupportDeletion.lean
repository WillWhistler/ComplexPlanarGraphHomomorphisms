module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitivePresentationProductType

/-!
# Cai–Fu Theorem 3.5: deleting a port from an antipodal block

In the incompatible-type induction, a selected unary is attached to
a port outside two witness ports. A primitive generalized-equality
block retains its two nonzero antipodal support points after that
contraction, because their projections remain distinct. This file
proves the exact local table and support laws for that operation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Fill a removed Boolean port from one state, retaining all other
physical ports in their original order. -/
noncomputable def caiFuFillRemovedPort
    {Port : Type}
    (removed : Port) (state : Fin 2)
    (remaining : {port : Port // port ≠ removed} → Fin 2)
    (port : Port) : Fin 2 :=
  if h : port = removed then state else remaining ⟨port, h⟩

/-- Filling the removed port puts the given state at that port. -/
@[simp] theorem caiFuFillRemovedPort_removed
    {Port : Type} (removed : Port) (state : Fin 2)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    caiFuFillRemovedPort removed state remaining removed =
      state := by
  simp [caiFuFillRemovedPort]

/-- Filling the removed port keeps the remaining assignment at every other port. -/
@[simp] theorem caiFuFillRemovedPort_other
    {Port : Type} (removed port : Port) (state : Fin 2)
    (remaining : {port : Port // port ≠ removed} → Fin 2)
    (hne : port ≠ removed) :
    caiFuFillRemovedPort removed state remaining port =
      remaining ⟨port, hne⟩ := by
  simp [caiFuFillRemovedPort, hne]

/-- Restrict a Boolean assignment to all ports except one. -/
def caiFuWithoutPort
    {Port : Type} (removed : Port)
    (bits : Port → Fin 2) :
    {port : Port // port ≠ removed} → Fin 2 :=
  fun port => bits port.val

/-- Filling the removed port with its original bit recovers the assignment. -/
@[simp] theorem caiFuFillRemovedPort_original
    {Port : Type} (removed : Port)
    (bits : Port → Fin 2) :
    caiFuFillRemovedPort removed (bits removed)
      (caiFuWithoutPort removed bits) = bits := by
  funext port
  by_cases hport : port = removed
  · subst port
    simp
  · simp [caiFuFillRemovedPort_other,
      caiFuWithoutPort, hport]

/-- Removing a filled port recovers the remaining assignment. -/
@[simp] theorem caiFuWithoutPort_filled
    {Port : Type} (removed : Port) (state : Fin 2)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    caiFuWithoutPort removed
      (caiFuFillRemovedPort removed state remaining) =
      remaining := by
  funext port
  simpa [caiFuWithoutPort] using
    caiFuFillRemovedPort_other removed port.val state
      remaining port.property

/-- Attach the normalized unary `[1, weight]` to one port of a
physical Boolean table. -/
noncomputable def caiFuDeletePortUnary
    {K Port : Type} [Field K]
    (table : (Port → Fin 2) → K)
    (removed : Port) (weight : K)
    (remaining : {port : Port // port ≠ removed} → Fin 2) : K :=
  ∑ state : Fin 2,
    (if state = 0 then (1 : K) else weight) *
      table (caiFuFillRemovedPort removed state remaining)

/-- At a projected antipodal point, only the original supported
assignment contributes to the unary contraction. The other point
has a distinct projection at any retained port. -/
theorem caiFuDeletePortUnary_atAntipode
    {K Port : Type} [Field K]
    (table : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (removed retained : Port)
    (hretained : retained ≠ removed)
    (hantipodal : ∀ port,
      alpha port ≠ beta port)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (weight : K) :
    caiFuDeletePortUnary table removed weight
        (caiFuWithoutPort removed alpha) =
      (if alpha removed = 0 then 1 else weight) *
        table alpha := by
  classical
  unfold caiFuDeletePortUnary
  rw [Finset.sum_eq_single_of_mem
    (alpha removed) (Finset.mem_univ _) ?_]
  · rw [caiFuFillRemovedPort_original]
  · intro state _ hstate
    have hzero :
        table (caiFuFillRemovedPort removed state
          (caiFuWithoutPort removed alpha)) = 0 := by
      by_contra hvalue
      rcases hsupport _ hvalue with hsame | hother
      · have hsameState := congrFun hsame removed
        exact hstate (by simpa using hsameState)
      · have hsameRetained := congrFun hother retained
        have hbad : alpha retained = beta retained := by
          simpa [caiFuFillRemovedPort_other,
            caiFuWithoutPort, hretained] using
            hsameRetained
        exact hantipodal retained hbad
    simp [hzero]

/-- A nonzero `[1, weight]` unary preserves a nonzero antipodal
entry when any other port remains to distinguish the two points. -/
theorem caiFuDeletePortUnary_atAntipode_nonzero
    {K Port : Type} [Field K]
    (table : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (removed retained : Port)
    (hretained : retained ≠ removed)
    (hantipodal : ∀ port,
      alpha port ≠ beta port)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (weight : K) (hweight : weight ≠ 0)
    (halpha : table alpha ≠ 0) :
    caiFuDeletePortUnary table removed weight
      (caiFuWithoutPort removed alpha) ≠ 0 := by
  rw [caiFuDeletePortUnary_atAntipode
    table alpha beta removed retained hretained
    hantipodal hsupport weight]
  apply mul_ne_zero _ halpha
  by_cases hbit : alpha removed = 0
  · simp [hbit]
  · simp [hbit, hweight]

/-- Outside the two projected antipodal assignments the contracted
table vanishes, for any unary weight. -/
theorem caiFuDeletePortUnary_support
    {K Port : Type} [Field K]
    (table : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (removed : Port)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (weight : K)
    (remaining : {port : Port // port ≠ removed} → Fin 2)
    (hvalue : caiFuDeletePortUnary table removed
      weight remaining ≠ 0) :
    remaining = caiFuWithoutPort removed alpha ∨
      remaining = caiFuWithoutPort removed beta := by
  by_contra houtside
  have hzero : ∀ state : Fin 2,
      table (caiFuFillRemovedPort removed state
        remaining) = 0 := by
    intro state
    by_contra htable
    rcases hsupport _ htable with hα | hβ
    · exact houtside (Or.inl (by
        rw [← caiFuWithoutPort_filled
          removed state remaining, hα]))
    · exact houtside (Or.inr (by
        rw [← caiFuWithoutPort_filled
          removed state remaining, hβ]))
  apply hvalue
  simp [caiFuDeletePortUnary, hzero]

/-- Removing a port preserves pointwise antipodality on every
remaining physical port. -/
theorem caiFuWithoutPort_antipodal
    {Port : Type}
    (alpha beta : Port → Fin 2)
    (removed : Port)
    (hantipodal : ∀ port,
      alpha port ≠ beta port) :
    ∀ port : {port : Port // port ≠ removed},
      caiFuWithoutPort removed alpha port ≠
        caiFuWithoutPort removed beta port := by
  intro port
  exact hantipodal port.val

/-- A witness port outside the deleted position still distinguishes
two projected assignments. -/
theorem caiFuWithoutPort_ne_of_witness
    {Port : Type}
    (first second : Port → Fin 2)
    (removed witness : Port)
    (hwitness : witness ≠ removed)
    (hdifferent : first witness ≠ second witness) :
    caiFuWithoutPort removed first ≠
      caiFuWithoutPort removed second := by
  intro heq
  exact hdifferent
    (congrFun heq ⟨witness, hwitness⟩)

/-- The unary contraction of a genuine antipodal primitive block
is again a genuine antipodal primitive block when another port
remains and the unary's second entry is nonzero. -/
theorem caiFuDeletePortUnary_antipodalAnchor
    {K Port : Type} [Field K]
    (table : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (removed retained : Port)
    (hretained : retained ≠ removed)
    (hantipodal : ∀ port,
      alpha port ≠ beta port)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (halpha : table alpha ≠ 0)
    (hbeta : table beta ≠ 0)
    (weight : K) (hweight : weight ≠ 0) :
    CaiFuAntipodalTwoPointAnchor
      (caiFuDeletePortUnary table removed weight) := by
  let alpha' := caiFuWithoutPort removed alpha
  let beta' := caiFuWithoutPort removed beta
  have hpointwise : ∀ port,
      alpha' port ≠ beta' port :=
    caiFuWithoutPort_antipodal
      alpha beta removed hantipodal
  have hne : alpha' ≠ beta' :=
    caiFuWithoutPort_ne_of_witness
      alpha beta removed retained hretained
      (hantipodal retained)
  have hα :
      caiFuDeletePortUnary table removed weight
        alpha' ≠ 0 :=
    caiFuDeletePortUnary_atAntipode_nonzero
      table alpha beta removed retained hretained
      hantipodal hsupport weight hweight halpha
  have hβ :
      caiFuDeletePortUnary table removed weight
        beta' ≠ 0 := by
    exact caiFuDeletePortUnary_atAntipode_nonzero
      table beta alpha removed retained hretained
      (fun port => (hantipodal port).symm)
      (fun bits hvalue => by
        rcases hsupport bits hvalue with hα | hβ
        · exact Or.inr hα
        · exact Or.inl hβ)
      weight hweight hbeta
  refine ⟨alpha', beta', hpointwise,
    hne, hα, hβ, ?_⟩
  intro bits hvalue
  exact caiFuDeletePortUnary_support
    table alpha beta removed hsupport
    weight bits hvalue

/-- For two distinct antipodal support pairs, one witness port has
matching orientation and another has opposite orientation. These
are the two physical ports Cai–Fu keeps in the incompatible-type
induction. -/
theorem caiFuDistinctAntipodalPairs_witnessPorts
    {Port : Type}
    (alpha gamma delta : Port → Fin 2)
    (hsecond : ∀ port,
      gamma port ≠ delta port)
    (hαγ : alpha ≠ gamma)
    (hαδ : alpha ≠ delta) :
    ∃ same different : Port,
      same ≠ different ∧
      alpha same = gamma same ∧
      alpha different ≠ gamma different := by
  have hsomeSame : ¬ ∀ port,
      alpha port = delta port := by
    intro hall
    apply hαδ
    funext port
    exact hall port
  have hsomeDifferent : ¬ ∀ port,
      alpha port = gamma port := by
    intro hall
    apply hαγ
    funext port
    exact hall port
  obtain ⟨same, hαδsame⟩ :=
    Classical.not_forall.mp hsomeSame
  obtain ⟨different, hαγdifferent⟩ :=
    Classical.not_forall.mp hsomeDifferent
  have hsame : alpha same = gamma same :=
    caiFuFin2_eq_of_ne_ne
      (alpha same) (delta same) (gamma same)
      hαδsame (hsecond same)
  refine ⟨same, different, ?_, hsame,
    hαγdifferent⟩
  intro heq
  subst different
  exact hαγdifferent hsame

end SymPlGH.Bridge
