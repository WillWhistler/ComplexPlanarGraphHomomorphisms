module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Literal

@[expose] public section

attribute [local simp] Function.swap

/-!
# The parity palette in a gauge of the odd sort

See Section 43. A gauge
`γ` of the odd sort `X` multiplies the coordinate `e_c` of `X` by a unimodular `γ_c`; the palette data change to
`P.gauge γ`: the edge `γ_c γ_d H(c, d)`, the factor `γ_c⁻² m(c)` of `X X → A` and the weights
`γ_c^(n mod 2) w n c` (`PalData.gauge`). With `gaugeL γ` the product of `γ` at the colours of the odd sort of a
word, every class tensor transforms as a map from its source to its target (`tens_gauge`, `tensA_gauge`), the
cups by the square (`cwL_gauge`), and the primitive state of every generator and of its adjoint by the factor of
its word, the reversed source followed by the target (`sigmaA_gauge`). The digit product of gauged data is the
digit product in the product gauge (`repData_gauge`). Along an injective relabelling `E` of the colours the palette
data are `P.comap E`, and the class tensors and primitive states are read at the relabelled colours
(`tens_comap`, `sigmaA_comap`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open scoped BigOperators

variable {Col : Type} [DecidableEq Col]

/-- Two palette data with the same table `H`, multiplicities and weights are equal. -/
theorem PalData.ext' {P Q : PalData Col} (hH : ∀ a b, P.H a b = Q.H a b) (hm : ∀ a, P.m a = Q.m a)
    (hw : ∀ n a, P.w n a = Q.w n a) : P = Q := by
  cases P
  cases Q
  simp only [PalData.mk.injEq]
  exact ⟨funext fun a => funext (hH a), funext hm, funext fun n => funext (hw n)⟩

/-- **The palette data in the gauge `γ` of the odd sort.** -/
def PalData.gauge (P : PalData Col) (γ : Col → ℂ) : PalData Col where
  H c d := γ c * γ d * P.H c d
  m c := (γ c)⁻¹ ^ 2 * P.m c
  w n c := γ c ^ (n % 2) * P.w n c

/-- **The gauge factor of a word**: `γ` at the colours of the odd sort. -/
def gaugeL (γ : Col → ℂ) : List Bool → List Col → ℂ
  | s :: ss, c :: cs => (if s then γ c else 1) * gaugeL γ ss cs
  | _, _ => 1

variable (γ : Col → ℂ)

/-- The gauge factor of an append of matching lists is the product of the gauge factors. -/
theorem gaugeL_append : ∀ {ss₁ : List Bool} {cs₁ : List Col}, ss₁.length = cs₁.length →
    ∀ ss₂ cs₂, gaugeL γ (ss₁ ++ ss₂) (cs₁ ++ cs₂) = gaugeL γ ss₁ cs₁ * gaugeL γ ss₂ cs₂
  | [], [], _, _, _ => by simp [gaugeL]
  | s :: ss₁, c :: cs₁, h, ss₂, cs₂ => by
    simp only [List.cons_append, gaugeL]
    rw [gaugeL_append (by simpa using h), mul_assoc]

/-- The gauge factor does not change when both lists are reversed. -/
theorem gaugeL_reverse : ∀ {ss : List Bool} {cs : List Col}, ss.length = cs.length →
    gaugeL γ ss.reverse cs.reverse = gaugeL γ ss cs
  | [], [], _ => rfl
  | s :: ss, c :: cs, h => by
    have h' : ss.length = cs.length := by simpa using h
    rw [List.reverse_cons, List.reverse_cons, gaugeL_append γ (by simpa using h') [s] [c], gaugeL_reverse h']
    simp only [gaugeL, mul_one]
    ring

/-- For a unitary gauge the conjugate of the gauge factor is its inverse. -/
theorem star_gaugeL (hγ : ∀ c, star (γ c) = (γ c)⁻¹) :
    ∀ (ss : List Bool) (cs : List Col), star (gaugeL γ ss cs) = (gaugeL γ ss cs)⁻¹
  | s :: ss, c :: cs => by
    simp only [gaugeL, star_mul', star_gaugeL hγ ss cs, mul_inv]
    cases s <;> simp [hγ]
  | [], _ => by simp [gaugeL]
  | _ :: _, [] => by simp [gaugeL]

/-- The gauge factor of a nowhere zero gauge is nonzero. -/
theorem gaugeL_ne_zero (hγ0 : ∀ c, γ c ≠ 0) : ∀ (ss : List Bool) (cs : List Col), gaugeL γ ss cs ≠ 0
  | s :: ss, c :: cs => by
    simp only [gaugeL]
    refine mul_ne_zero ?_ (gaugeL_ne_zero hγ0 ss cs)
    cases s <;> simp [hγ0]
  | [], _ => by simp [gaugeL]
  | _ :: _, [] => by simp [gaugeL]

variable (P : PalData Col)

/-- The cups change by the square of the gauge factor. -/
theorem cwL_gauge : ∀ (ss : List Bool) (cs : List Col), cwL (P.gauge γ) ss cs = gaugeL γ ss cs ^ 2 * cwL P ss cs
  | s :: ss, c :: cs => by
    simp only [cwL, gaugeL, cwL_gauge ss cs]
    cases s
    · simp [cw]
    · simp only [cw, PalData.gauge, ↓reduceIte]
      ring
  | [], _ => by simp [cwL, gaugeL]
  | _ :: _, [] => by simp [cwL, gaugeL]

/-- The gauge raised to the parity of `n` is the gauge if `n` is odd and one otherwise. -/
theorem par_pow (n : ℕ) (c : Col) : γ c ^ (n % 2) = if par n then γ c else 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [par, h]

/-- **A class tensor transforms as a map from its source to its target.** -/
theorem tens_gauge (hγ0 : ∀ c, γ c ≠ 0) (g : Gen) (y x : List Col) (hy : y.length = g.tgt.length)
    (hx : x.length = g.src.length) :
    g.tens (P.gauge γ) y x = gaugeL γ g.tgt y * (gaugeL γ g.src x)⁻¹ * g.tens P y x := by
  cases g with
  | mu r s =>
    obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
      match y, hy with | [c], _ => exact ⟨c, rfl⟩
    obtain ⟨a, b, rfl⟩ : ∃ a b, x = [a, b] := by
      match x, hx with | [a, b], _ => exact ⟨a, b, rfl⟩
    by_cases h : a = c ∧ b = c
    · obtain ⟨ha, hb⟩ := h
      rw [ha, hb]
      cases r <;> cases s <;> simp [Gen.tens, Gen.tgt, Gen.src, gaugeL, PalData.gauge, hγ0, pow_two]
    · simp [Gen.tens, h]
  | eta =>
    obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
      match y, hy with | [c], _ => exact ⟨c, rfl⟩
    obtain rfl : x = [] := by
      match x, hx with | [], _ => rfl
    simp [Gen.tens, Gen.tgt, Gen.src, gaugeL]
  | edge =>
    obtain ⟨c, e, rfl⟩ : ∃ c e, y = [c, e] := by
      match y, hy with | [c, e], _ => exact ⟨c, e, rfl⟩
    obtain rfl : x = [] := by
      match x, hx with | [], _ => rfl
    simp [Gen.tens, Gen.tgt, Gen.src, gaugeL, PalData.gauge]
  | wt n =>
    obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
      match y, hy with | [c], _ => exact ⟨c, rfl⟩
    obtain rfl : x = [] := by
      match x, hx with | [], _ => rfl
    simp [Gen.tens, Gen.tgt, Gen.src, gaugeL, PalData.gauge, par_pow]
  | id z =>
    obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
      match y, hy with | [c], _ => exact ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, x = [a] := by
      match x, hx with | [a], _ => exact ⟨a, rfl⟩
    by_cases h : a = c
    · rw [h]
      cases z <;> simp [Gen.tens, Gen.tgt, Gen.src, gaugeL, hγ0]
    · simp [Gen.tens, h]

/-- **A class tensor or its adjoint transforms as a map from its source to its target.** -/
theorem tensA_gauge (hγ : ∀ c, star (γ c) = (γ c)⁻¹) (hγ0 : ∀ c, γ c ≠ 0) (g : Gen) (adj : Bool)
    (y x : List Col) (hy : y.length = (g.tgtA adj).length) (hx : x.length = (g.srcA adj).length) :
    g.tensA (P.gauge γ) adj y x = gaugeL γ (g.tgtA adj) y * (gaugeL γ (g.srcA adj) x)⁻¹ * g.tensA P adj y x := by
  cases adj
  · exact tens_gauge γ P hγ0 g y x hy hx
  · simp only [Gen.tensA, Gen.tgtA, Gen.srcA, ↓reduceIte] at hy hx ⊢
    rw [tens_gauge γ P hγ0 g x y hx hy, star_mul', star_mul', star_inv₀, star_gaugeL γ hγ, star_gaugeL γ hγ,
      inv_inv]
    ring

/-- **The primitive states in a gauge of the odd sort**: the primitive state of a generator or of its
adjoint changes by `γ` at the colours of the odd sort of its word (the reversed source, then the target). -/
theorem sigmaA_gauge (hγ : ∀ c, star (γ c) = (γ c)⁻¹) (hγ0 : ∀ c, γ c ≠ 0) (g : Gen) (adj : Bool)
    (ys : List Col) (hys : ys.length = (g.srcA adj).length + (g.tgtA adj).length) :
    sigmaA (P.gauge γ) g adj ys [] = gaugeL γ ((g.srcA adj).reverse ++ g.tgtA adj) ys * sigmaA P g adj ys [] := by
  have hn : (ys.take (g.srcA adj).length).length = (g.srcA adj).length := by simp [hys]
  have hd : (ys.drop (g.srcA adj).length).length = (g.tgtA adj).length := by simp [hys]
  have hr : ((ys.take (g.srcA adj).length).reverse).length = (g.srcA adj).length := by simp [hn]
  have hsplit : gaugeL γ ((g.srcA adj).reverse ++ g.tgtA adj) ys =
      gaugeL γ (g.srcA adj) (ys.take (g.srcA adj).length).reverse *
        gaugeL γ (g.tgtA adj) (ys.drop (g.srcA adj).length) := by
    conv_lhs => rw [← List.take_append_drop (g.srcA adj).length ys]
    rw [gaugeL_append γ (by simp [hn]), ← gaugeL_reverse γ (by simp [hn]), List.reverse_reverse]
  simp only [sigmaA]
  rw [tensA_gauge γ P hγ hγ0 g adj _ _ hd hr, cwL_gauge, hsplit]
  have h0 := gaugeL_ne_zero γ hγ0 (g.srcA adj) (ys.take (g.srcA adj).length).reverse
  field_simp

/-- **The digit product of gauged data** is the digit product in the product gauge. -/
theorem repData_gauge {d k : ℕ} (P : Fin d → PalData (Fin k)) (γ : Fin d → Fin k → ℂ) :
    (repData fun t => (P t).gauge (γ t)) = (repData P).gauge fun a => ∏ t, γ t (a t) := by
  simp only [repData, PalData.gauge, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_inv_distrib]

section Relabel

variable {Col' : Type} [DecidableEq Col']

/-- **The palette data along a relabelling of the colours.** -/
def PalData.comap (P : PalData Col') (E : Col → Col') : PalData Col where
  H c d := P.H (E c) (E d)
  m c := P.m (E c)
  w n c := P.w n (E c)

variable (P : PalData Col') {E : Col → Col'}

/-- The colour weight of a pulled-back palette is the colour weight at the mapped colours. -/
theorem cwL_comap : ∀ (ss : List Bool) (cs : List Col), cwL (P.comap E) ss cs = cwL P ss (cs.map E)
  | s :: ss, c :: cs => by
    simp only [cwL, List.map_cons, cwL_comap ss cs]
    cases s <;> rfl
  | [], _ => by simp [cwL]
  | _ :: _, [] => by simp [cwL]

/-- **A class tensor along an injective relabelling** is read at the relabelled colours. -/
theorem tens_comap (hE : Function.Injective E) (g : Gen) (y x : List Col) (hy : y.length = g.tgt.length)
    (hx : x.length = g.src.length) : g.tens (P.comap E) y x = g.tens P (y.map E) (x.map E) := by
  cases g with
  | mu r s =>
    obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
      match y, hy with | [c], _ => exact ⟨c, rfl⟩
    obtain ⟨a, b, rfl⟩ : ∃ a b, x = [a, b] := by
      match x, hx with | [a, b], _ => exact ⟨a, b, rfl⟩
    simp only [Gen.tens, List.map_cons, List.map_nil, hE.eq_iff, PalData.comap]
  | eta =>
    obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
      match y, hy with | [c], _ => exact ⟨c, rfl⟩
    obtain rfl : x = [] := by
      match x, hx with | [], _ => rfl
    rfl
  | edge =>
    obtain ⟨c, e, rfl⟩ : ∃ c e, y = [c, e] := by
      match y, hy with | [c, e], _ => exact ⟨c, e, rfl⟩
    obtain rfl : x = [] := by
      match x, hx with | [], _ => rfl
    rfl
  | wt n =>
    obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
      match y, hy with | [c], _ => exact ⟨c, rfl⟩
    obtain rfl : x = [] := by
      match x, hx with | [], _ => rfl
    rfl
  | id z =>
    obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
      match y, hy with | [c], _ => exact ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, x = [a] := by
      match x, hx with | [a], _ => exact ⟨a, rfl⟩
    simp only [Gen.tens, List.map_cons, List.map_nil, hE.eq_iff]

/-- **A primitive state along an injective relabelling** is read at the relabelled colours. -/
theorem sigmaA_comap (hE : Function.Injective E) (g : Gen) (adj : Bool) (ys : List Col)
    (hys : ys.length = (g.srcA adj).length + (g.tgtA adj).length) :
    sigmaA (P.comap E) g adj ys [] = sigmaA P g adj (ys.map E) [] := by
  have hd : (ys.drop (g.srcA adj).length).length = (g.tgtA adj).length := by simp [hys]
  have hr : ((ys.take (g.srcA adj).length).reverse).length = (g.srcA adj).length := by simp [hys]
  simp only [sigmaA, cwL_comap, ← List.map_drop, ← List.map_take, ← List.map_reverse]
  congr 1
  cases adj
  · exact tens_comap P hE g _ _ hd hr
  · simp only [Gen.tensA, Gen.srcA, Gen.tgtA, ↓reduceIte] at hd hr ⊢
    rw [tens_comap P hE g _ _ hr hd]

end Relabel

end SymPlGH.Decision.Compile.Bal.OrdPal
