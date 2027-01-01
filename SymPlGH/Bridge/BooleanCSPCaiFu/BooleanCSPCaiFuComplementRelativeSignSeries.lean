module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementRelativeDisequality
public import SymPlGH.Problem.Nonplanar.NonplanarSumFirst

/-!
# A relative sign yields disequality from a nonconstant binary derivative

The sign is kept relative to a free reference bit. This respects
global complement symmetry: a unary sign is not assumed realizable.
The first exact step is the two-by-two signed-series identity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators
open SymPlGH.Problem
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K]

/-- A binary relative sign has value `scale` on equal bits and
`-scale` on unequal bits. It is invariant under simultaneous
complement, as required by an all-complement-invariant language. -/
def caiFuRelativeSignPair (scale : K)
    (bits : Fin 2 → Fin 2) : K :=
  if bits 0 = bits 1 then scale else -scale

/-- Identifying the two classes of a complement-invariant source
table produces the relative sign pair when one selected entry is
the negative of the vacuum. -/
theorem caiFuComplementInvariant_twoClassSign
    {arity : ℕ} (f : (Fin arity → Fin 2) → K)
    (hcomplement : ∀ word : Fin arity → Fin 2,
      f (fun port => word port + 1) = f word)
    (point : Fin arity → Fin 2)
    (hnegative : f point = -f (fun _ => 0))
    (u v : Fin 2) :
    f (![u,v] ∘ point) =
      if u = v then f (fun _ => 0) else -f (fun _ => 0) := by
  rw [caiFuComplementCovariant_binaryEntries f 1
    (by simpa using hcomplement) point u v]
  fin_cases u <;> fin_cases v <;> simp [hnegative]

/-- The relative sign pair itself is realized by identifying source
ports into the vacuum and selected-negative classes. -/
theorem caiFuComplementInvariant_twoClassSign_realizable
    {arity : ℕ} (L : WeightedLanguage K 2)
    (f : (Fin arity → Fin 2) → K)
    (hreal : NonplanarRealizable L arity f)
    (hcomplement : ∀ word : Fin arity → Fin 2,
      f (fun port => word port + 1) = f word)
    (point : Fin arity → Fin 2)
    (hnegative : f point = -f (fun _ => 0)) :
    NonplanarRealizable L 2
      (caiFuRelativeSignPair (f (fun _ => 0))) := by
  have hbinary := hreal.reindex point
  convert hbinary using 1
  funext bits
  have hbits : bits = ![bits 0,bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  simpa [caiFuRelativeSignPair] using
    (caiFuComplementInvariant_twoClassSign
      f hcomplement point hnegative (bits 0) (bits 1)).symm

/-- Under equal square magnitudes, a nonzero two-by-two determinant
is exactly the negative cross-product condition. This is the finite
sign-only nonconstant-derivative test. -/
theorem caiFuSignedBinaryCross_of_det
    (g : (Fin 2 → Fin 2) → K)
    (hcolumnZero : g ![0,0] ^ 2 = g ![1,0] ^ 2)
    (hcolumnOne : g ![0,1] ^ 2 = g ![1,1] ^ 2)
    (hdet : g ![0,0] * g ![1,1] ≠
      g ![0,1] * g ![1,0]) :
    g ![0,0] * g ![1,1] =
      -(g ![0,1] * g ![1,0]) := by
  let a := g ![0,0]
  let b := g ![0,1]
  let c := g ![1,0]
  let d := g ![1,1]
  change a ^ 2 = c ^ 2 at hcolumnZero
  change b ^ 2 = d ^ 2 at hcolumnOne
  change a * d ≠ b * c at hdet
  have hsq : (a * d) ^ 2 = (b * c) ^ 2 := by
    rw [mul_pow, mul_pow, hcolumnZero, hcolumnOne]
    ring
  have hproduct : (a * d - b * c) * (a * d + b * c) = 0 := by
    calc
      _ = (a * d) ^ 2 - (b * c) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have hsum : a * d + b * c = 0 :=
    (mul_eq_zero.mp hproduct).resolve_left (sub_ne_zero.mpr hdet)
  exact add_eq_zero_iff_eq_neg.mp hsum

/-- The signed matrix series. The cross-product condition is the
nonconstant relative derivative; the square equalities encode the
sign-only uniform-phase case. -/
theorem caiFuSignedBinarySeries_disequality
    (g : (Fin 2 → Fin 2) → K) (scale : K)
    (hcolumnZero : g ![0,0] ^ 2 = g ![1,0] ^ 2)
    (hcolumnOne : g ![0,1] ^ 2 = g ![1,1] ^ 2)
    (hcross : g ![0,0] * g ![1,1] =
      -(g ![0,1] * g ![1,0]))
    (hlast : g ![1,1] ≠ 0)
    (u v : Fin 2) :
    (∑ middle : Fin 2,
      g ![middle,u] *
        (if middle = 0 then scale else -scale) *
        g ![middle,v]) =
      if u = v then 0 else
        (2 : K) * scale * g ![0,0] * g ![0,1] := by
  let a := g ![0,0]
  let b := g ![0,1]
  let c := g ![1,0]
  let d := g ![1,1]
  change a ^ 2 = c ^ 2 at hcolumnZero
  change b ^ 2 = d ^ 2 at hcolumnOne
  have hcross' : a * d + b * c = 0 := by
    change a * d = -(b * c) at hcross
    rw [hcross]
    ring
  have habcd : a * b = -(c * d) := by
    have hproduct : (a * b + c * d) * d = 0 := by
      calc
        _ = (a * d + b * c) * b + c * (d ^ 2 - b ^ 2) := by ring
        _ = 0 := by
          rw [hcross']
          rw [← hcolumnOne]
          ring
    have hsum : a * b + c * d = 0 :=
      (mul_eq_zero.mp hproduct).resolve_right hlast
    exact add_eq_zero_iff_eq_neg.mp hsum
  have hcdab : c * d = -(a * b) := by
    linear_combination habcd
  fin_cases u <;> fin_cases v
  all_goals
    rw [Fin.sum_univ_two]
    change _ = _
    simp only [ite_true]
  · change a * scale * a + c * -scale * c = 0
    calc
      _ = scale * (a ^ 2 - c ^ 2) := by ring
      _ = 0 := by rw [hcolumnZero]; ring
  · change a * scale * b + c * -scale * d =
        (2 : K) * scale * a * b
    calc
      _ = scale * (a * b - c * d) := by ring
      _ = _ := by rw [hcdab]; ring
  · change b * scale * a + d * -scale * c =
        (2 : K) * scale * a * b
    calc
      _ = scale * (a * b - c * d) := by ring
      _ = _ := by rw [hcdab]; ring
  · change b * scale * b + d * -scale * d = 0
    calc
      _ = scale * (b ^ 2 - d ^ 2) := by ring
      _ = 0 := by rw [hcolumnOne]; ring

/-- Complementing a Boolean bit is a literal finite permutation. -/
private def caiFuRelativeBitFlipEquiv : Fin 2 ≃ Fin 2 where
  toFun := fun bit => bit + 1
  invFun := fun bit => bit + 1
  left_inv := by intro bit; fin_cases bit <;> decide
  right_inv := by intro bit; fin_cases bit <;> decide

/-- The signed series retains a reference port, and its value is
independent of that reference. At reference zero this is the binary
signed-series identity. At reference one simultaneous complement
reindexes the internal sum and preserves disequality. -/
theorem caiFuComplementInvariant_relativeSeries
    (f : (Fin 3 → Fin 2) → K) (scale : K)
    (hcomplement : ∀ word : Fin 3 → Fin 2,
      f (fun port => word port + 1) = f word)
    (hcolumnZero : f ![0,0,0] ^ 2 = f ![1,0,0] ^ 2)
    (hcolumnOne : f ![0,1,0] ^ 2 = f ![1,1,0] ^ 2)
    (hcross : f ![0,0,0] * f ![1,1,0] =
      -(f ![0,1,0] * f ![1,0,0]))
    (hlast : f ![1,1,0] ≠ 0)
    (u v reference : Fin 2) :
    (∑ middle : Fin 2,
      f ![middle,u,reference] *
        caiFuRelativeSignPair scale ![middle,reference] *
        f ![middle,v,reference]) =
      if u = v then 0 else
        (2 : K) * scale * f ![0,0,0] * f ![0,1,0] := by
  let minor : (Fin 2 → Fin 2) → K :=
    fun bits => f ![bits 0,bits 1,0]
  have hminor (x y : Fin 2) :
      (∑ middle : Fin 2,
        minor ![middle,x] *
          (if middle = 0 then scale else -scale) *
          minor ![middle,y]) =
        if x = y then 0 else
          (2 : K) * scale * f ![0,0,0] * f ![0,1,0] := by
    exact caiFuSignedBinarySeries_disequality minor scale
      hcolumnZero hcolumnOne hcross hlast x y
  have hflip (z x : Fin 2) :
      f ![z,x,1] = minor ![z + 1,x + 1] := by
    have hword :
        (fun port => (![z + 1,x + 1,(0 : Fin 2)] :
          Fin 3 → Fin 2) port + 1) = ![z,x,1] := by
      funext port
      fin_cases port <;> fin_cases z <;> fin_cases x <;> decide
    have h := hcomplement ![z + 1,x + 1,(0 : Fin 2)]
    rw [hword] at h
    exact h
  have hsign (z : Fin 2) :
      caiFuRelativeSignPair scale ![z,1] =
        (if z + 1 = 0 then scale else -scale) := by
    fin_cases z <;> simp [caiFuRelativeSignPair]
  fin_cases reference
  · simpa [minor, caiFuRelativeSignPair] using hminor u v
  · calc
      (∑ middle : Fin 2,
        f ![middle,u,1] *
          caiFuRelativeSignPair scale ![middle,1] *
          f ![middle,v,1]) =
        ∑ middle : Fin 2,
          minor ![middle + 1,u + 1] *
            (if middle + 1 = 0 then scale else -scale) *
            minor ![middle + 1,v + 1] := by
          apply Finset.sum_congr rfl
          intro middle _
          rw [hflip middle u, hflip middle v, hsign middle]
      _ = ∑ middle : Fin 2,
          minor ![middle,u + 1] *
            (if middle = 0 then scale else -scale) *
            minor ![middle,v + 1] := by
          exact Fintype.sum_equiv caiFuRelativeBitFlipEquiv
            (fun middle =>
              minor ![middle + 1,u + 1] *
                (if middle + 1 = 0 then scale else -scale) *
                minor ![middle + 1,v + 1])
            (fun middle =>
              minor ![middle,u + 1] *
                (if middle = 0 then scale else -scale) *
                minor ![middle,v + 1]) (by intro middle; rfl)
      _ = if u = v then 0 else
          (2 : K) * scale * f ![0,0,0] * f ![0,1,0] := by
        rw [hminor]
        have heq : (u + 1 = v + 1) ↔ u = v := by
          constructor
          · exact add_right_cancel
          · intro h; rw [h]
        simp only [heq]

/-- The complement-invariant sign pair is a genuine binary resource.
Two ternary minors and that pair yield a scaled disequality after
summing the internal bit and then the free reference. No unary sign
resource or pin is used. -/
theorem caiFuComplementInvariant_relativeSeries_realizable
    (L : WeightedLanguage K 2)
    (f : (Fin 3 → Fin 2) → K)
    (hreal : NonplanarRealizable L 3 f)
    (scale : K)
    (hsign : NonplanarRealizable L 2
      (caiFuRelativeSignPair scale))
    (hcomplement : ∀ word : Fin 3 → Fin 2,
      f (fun port => word port + 1) = f word)
    (hcolumnZero : f ![0,0,0] ^ 2 = f ![1,0,0] ^ 2)
    (hcolumnOne : f ![0,1,0] ^ 2 = f ![1,1,0] ^ 2)
    (hcross : f ![0,0,0] * f ![1,1,0] =
      -(f ![0,1,0] * f ![1,0,0]))
    (hlast : f ![1,1,0] ≠ 0) :
    NonplanarRealizable L 2
      (fun bits => if bits 0 = bits 1 then 0 else
        (4 : K) * scale * f ![0,0,0] * f ![0,1,0]) := by
  let first : Fin 3 → Fin 4 := ![0,1,3]
  let second : Fin 3 → Fin 4 := ![0,2,3]
  let signIndex : Fin 2 → Fin 4 := ![0,3]
  let four : (Fin 4 → Fin 2) → K := fun full =>
    f (full ∘ first) *
      caiFuRelativeSignPair scale (full ∘ signIndex) *
      f (full ∘ second)
  have hfour : NonplanarRealizable L 4 four :=
    ((hreal.reindex first).mul (hsign.reindex signIndex)).mul
      (hreal.reindex second)
  have hfirstValue (bits : Fin 2 → Fin 2) (reference : Fin 2) :
      nonplanarSumFirst four (Fin.snoc bits reference) =
      if bits 0 = bits 1 then 0 else
        (2 : K) * scale * f ![0,0,0] * f ![0,1,0] := by
    unfold nonplanarSumFirst four
    calc
      (∑ middle : Fin 2,
        f ((Fin.cons middle (Fin.snoc bits reference)) ∘ first) *
          caiFuRelativeSignPair scale
            ((Fin.cons middle (Fin.snoc bits reference)) ∘ signIndex) *
          f ((Fin.cons middle (Fin.snoc bits reference)) ∘ second)) =
        ∑ middle : Fin 2,
          f ![middle,bits 0,reference] *
            caiFuRelativeSignPair scale ![middle,reference] *
            f ![middle,bits 1,reference] := by
          apply Finset.sum_congr rfl
          intro middle _
          have hone :
              Fin.cons middle (Fin.snoc bits reference) ∘ first =
                ![middle,bits 0,reference] := by
            funext port
            fin_cases port <;> rfl
          have htwo :
              Fin.cons middle (Fin.snoc bits reference) ∘ second =
                ![middle,bits 1,reference] := by
            funext port
            fin_cases port <;> rfl
          have hsignIndex :
              Fin.cons middle (Fin.snoc bits reference) ∘ signIndex =
                ![middle,reference] := by
            funext port
            fin_cases port <;> rfl
          rw [hone, htwo, hsignIndex]
      _ = _ := caiFuComplementInvariant_relativeSeries
        f scale hcomplement hcolumnZero hcolumnOne hcross hlast
        (bits 0) (bits 1) reference
  have hthree := hfour.sum_first L
  have htwo := hthree.sumLast
  convert htwo using 1
  funext bits
  change (if bits 0 = bits 1 then 0 else
      (4 : K) * scale * f ![0,0,0] * f ![0,1,0]) =
    ∑ reference : Fin 2,
      nonplanarSumFirst four (Fin.snoc bits reference)
  simp_rw [hfirstValue]
  rw [Fin.sum_univ_two]
  split_ifs <;> ring

end SymPlGH.Bridge
