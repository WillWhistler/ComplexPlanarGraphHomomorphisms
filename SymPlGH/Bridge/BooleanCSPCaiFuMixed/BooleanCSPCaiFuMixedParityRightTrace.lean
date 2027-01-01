module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualTriggeredSignCap

/-!
# Direct right-shore parity trace

Attaching the named left `EQᶜ₂` cap to two adjacent ports of a right
boundary leaves a right boundary. The local theorem below tracks both
nonzero words of a two-point support face and their exact coefficients.
It is the physical arity-decreasing step for the right-shore form of
Cai–Fu Lemma 3.1.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {K : Type} [Field K]
variable {palette : Palette K 2}

/-- Put the same bit on two adjacent head ports, retaining the ordered tail. -/
def caiFuDoubleHead (n : ℕ) (head : Fin 2)
    (tail : Fin n → Fin 2) : Fin (n + 2) → Fin 2 :=
  Fin.cons head (Fin.cons head tail)

private theorem caiFuDoubleHead_eq_tail
    {n : ℕ} {x y : Fin 2}
    {first second : Fin n → Fin 2}
    (h : caiFuDoubleHead n x first = caiFuDoubleHead n y second) :
    first = second := by
  funext port
  have hport := congrFun h port.succ.succ
  simpa [caiFuDoubleHead] using hport

private theorem caiFuDoubleHead_eq_head
    {n : ℕ} {x y : Fin 2}
    {first second : Fin n → Fin 2}
    (h : caiFuDoubleHead n x first = caiFuDoubleHead n y second) :
    x = y := by
  have hport := congrFun h 0
  simpa [caiFuDoubleHead] using hport

private theorem caiFuDoubleHead_ne_of_tail_ne
    {n : ℕ} {x y : Fin 2}
    {first second : Fin n → Fin 2}
    (h : first ≠ second) :
    caiFuDoubleHead n x first ≠ caiFuDoubleHead n y second := by
  intro heq
  exact h (caiFuDoubleHead_eq_tail heq)

private theorem caiFuDoubleHead_ne_of_head_ne
    {n : ℕ} {x y : Fin 2}
    {first second : Fin n → Fin 2}
    (h : x ≠ y) :
    caiFuDoubleHead n x first ≠ caiFuDoubleHead n y second := by
  intro heq
  exact h (caiFuDoubleHead_eq_head heq)

/-- On a two-point face with distinct surviving tails, the unit
diagonal cap preserves both coefficients exactly. In particular, if
both original coefficients are nonzero then the right boundary still
has two nonzero entries after tracing the first two ports. -/
theorem caiFuActualHeadTrace_twoPoint_values
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 1)
    (first second : Fin n → Fin 2)
    (firstHead secondHead : Fin 2)
    (hdistinct : first ≠ second)
    (hsupport : ∀ bits : Fin (n + 2) → Fin 2,
      source.sourceValue bits ≠ 0 →
        bits = caiFuDoubleHead n firstHead first ∨
        bits = caiFuDoubleHead n secondHead second) :
    (caiFuActualHeadTrace n source gate.boundary).sourceValue first =
        source.sourceValue (caiFuDoubleHead n firstHead first) ∧
    (caiFuActualHeadTrace n source gate.boundary).sourceValue second =
        source.sourceValue (caiFuDoubleHead n secondHead second) := by
  have hcap (x y : Fin 2) :
      gate.boundary.sourceValue ![x, y] =
        (1 : K) * (if x = y then if x = 0 then 1 else 1 else 0) := by
    have h := congrFun (gate.binary_cap_table palette) ![x, y]
    change gate.boundary.sourceValue ![x, y] =
      (if x = y then (1 : K) else 0) at h
    simpa using h
  have htrace (bits : Fin n → Fin 2) :
      (caiFuActualHeadTrace n source gate.boundary).sourceValue bits =
        source.sourceValue (caiFuDoubleHead n 0 bits) +
        source.sourceValue (caiFuDoubleHead n 1 bits) := by
    simpa [caiFuDoubleHead] using caiFuActualHeadTrace_value n source gate.boundary
      1 1 hcap bits
  constructor
  · rw [htrace]
    fin_cases firstHead
    · have hzero : source.sourceValue (caiFuDoubleHead n 1 first) = 0 := by
        by_contra hnonzero
        rcases hsupport _ hnonzero with heq | heq
        · exact (caiFuDoubleHead_ne_of_head_ne (by decide) heq)
        · exact (caiFuDoubleHead_ne_of_tail_ne hdistinct heq)
      simp [hzero]
    · have hzero : source.sourceValue (caiFuDoubleHead n 0 first) = 0 := by
        by_contra hnonzero
        rcases hsupport _ hnonzero with heq | heq
        · exact (caiFuDoubleHead_ne_of_head_ne (by decide) heq)
        · exact (caiFuDoubleHead_ne_of_tail_ne hdistinct heq)
      simp [hzero]
  · rw [htrace]
    fin_cases secondHead
    · have hzero : source.sourceValue (caiFuDoubleHead n 1 second) = 0 := by
        by_contra hnonzero
        rcases hsupport _ hnonzero with heq | heq
        · exact (caiFuDoubleHead_ne_of_tail_ne (Ne.symm hdistinct) heq)
        · exact (caiFuDoubleHead_ne_of_head_ne (by decide) heq)
      simp [hzero]
    · have hzero : source.sourceValue (caiFuDoubleHead n 0 second) = 0 := by
        by_contra hnonzero
        rcases hsupport _ hnonzero with heq | heq
        · exact (caiFuDoubleHead_ne_of_tail_ne (Ne.symm hdistinct) heq)
        · exact (caiFuDoubleHead_ne_of_head_ne (by decide) heq)
      simp [hzero]

/-- No third support word appears when the same actual right boundary
is traced through the unit `EQᶜ₂` cap. -/
theorem caiFuActualHeadTrace_twoPoint_support
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 1)
    (first second : Fin n → Fin 2)
    (firstHead secondHead : Fin 2)
    (hsupport : ∀ bits : Fin (n + 2) → Fin 2,
      source.sourceValue bits ≠ 0 →
        bits = caiFuDoubleHead n firstHead first ∨
        bits = caiFuDoubleHead n secondHead second)
    (bits : Fin n → Fin 2)
    (hne : (caiFuActualHeadTrace n source gate.boundary).sourceValue
      bits ≠ 0) :
    bits = first ∨ bits = second := by
  have hcap (x y : Fin 2) :
      gate.boundary.sourceValue ![x, y] =
        (1 : K) * (if x = y then if x = 0 then 1 else 1 else 0) := by
    have h := congrFun (gate.binary_cap_table palette) ![x, y]
    change gate.boundary.sourceValue ![x, y] =
      (if x = y then (1 : K) else 0) at h
    simpa using h
  have htrace :
      (caiFuActualHeadTrace n source gate.boundary).sourceValue bits =
        source.sourceValue (caiFuDoubleHead n 0 bits) +
        source.sourceValue (caiFuDoubleHead n 1 bits) := by
    simpa [caiFuDoubleHead] using caiFuActualHeadTrace_value n source
      gate.boundary 1 1 hcap bits
  rw [htrace] at hne
  have heither : source.sourceValue (caiFuDoubleHead n 0 bits) ≠ 0 ∨
      source.sourceValue (caiFuDoubleHead n 1 bits) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by rw [h.1, h.2]; ring)
  rcases heither with hzero | hone
  · rcases hsupport _ hzero with heq | heq
    · exact Or.inl (caiFuDoubleHead_eq_tail heq)
    · exact Or.inr (caiFuDoubleHead_eq_tail heq)
  · rcases hsupport _ hone with heq | heq
    · exact Or.inl (caiFuDoubleHead_eq_tail heq)
    · exact Or.inr (caiFuDoubleHead_eq_tail heq)

end SymPlGH.Bridge
