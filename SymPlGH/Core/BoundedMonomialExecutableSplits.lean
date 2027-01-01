module

public import SymPlGH.Core.BoundedMonomialCoefficientConvolution

/-!
# Executable exponent splits for bounded coefficient convolution

For a fixed finite coordinate set and a target of total degree at most
`n`, enumerate the left exponent by a finite function into `Fin (n+1)`;
the right exponent is the coordinatewise remainder. This replaces the
noncomputable generic `Finsupp` antidiagonal with a concrete finite
grid of at most `(n+1)^|C|` candidates.
-/

@[expose] public section

namespace SymPlGH

variable {C F : Type} [Fintype C] [DecidableEq C] [Field F]

/-- Turn a finite exponent table into a finitely supported exponent.
The fixed finite coordinate set makes this construction computable. -/
def finiteExponentFinsupp (n : ℕ) (e : C → Fin (n + 1)) : C →₀ ℕ :=
  { support := Finset.univ.filter (fun c => (e c).val ≠ 0)
    toFun := fun c => (e c).val
    mem_support_toFun := by simp }

omit [DecidableEq C] in
/-- The finitely supported exponent of `e` at `c` is `e c`. -/
@[simp] theorem finiteExponentFinsupp_apply
    (n : ℕ) (e : C → Fin (n + 1)) (c : C) :
    finiteExponentFinsupp n e c = (e c).val := rfl

/-- The complementary exponent relative to a bounded target. -/
def finiteExponentRemainder (n : ℕ)
    (target : BoundedMonomialExponent C n)
    (e : C → Fin (n + 1)) : C →₀ ℕ :=
  { support := Finset.univ.filter
      (fun c => (target.1 c).val - (e c).val ≠ 0)
    toFun := fun c => (target.1 c).val - (e c).val
    mem_support_toFun := by simp }

omit [DecidableEq C] in
/-- The remainder exponent at `c` is the target minus `e c`. -/
@[simp] theorem finiteExponentRemainder_apply
    (n : ℕ) (target : BoundedMonomialExponent C n)
    (e : C → Fin (n + 1)) (c : C) :
    finiteExponentRemainder n target e c =
      (target.1 c).val - (e c).val := rfl

/-- Coordinatewise remainder for an arbitrary finitely supported
target. It is used at intermediate stages of a finite-factor fold. -/
def finiteFinsuppRemainder (n : ℕ) (target : C →₀ ℕ)
    (e : C → Fin (n + 1)) : C →₀ ℕ :=
  { support := Finset.univ.filter (fun c => target c - (e c).val ≠ 0)
    toFun := fun c => target c - (e c).val
    mem_support_toFun := by simp }

omit [DecidableEq C] in
/-- The finitely supported remainder at `c` is the target minus `e c`. -/
@[simp] theorem finiteFinsuppRemainder_apply
    (n : ℕ) (target : C →₀ ℕ)
    (e : C → Fin (n + 1)) (c : C) :
    finiteFinsuppRemainder n target e c = target c - (e c).val := rfl

/-- An executable split grid for any target whose coordinates do not
exceed `n`. The bound is a theorem hypothesis, not part of the data,
so this function can be called recursively on intermediate targets. -/
def boundedFinsuppSplits (n : ℕ) (target : C →₀ ℕ) :
    Finset ((C →₀ ℕ) × (C →₀ ℕ)) :=
  ((Finset.univ : Finset (C → Fin (n + 1))).filter
    (fun e => ∀ c, (e c).val ≤ target c)).image
      (fun e => (finiteExponentFinsupp n e,
        finiteFinsuppRemainder n target e))

/-- A pair is a bounded split exactly when it sums to the target. -/
theorem mem_boundedFinsuppSplits_iff
    (n : ℕ) (target : C →₀ ℕ)
    (hbound : ∀ c, target c ≤ n)
    (pair : (C →₀ ℕ) × (C →₀ ℕ)) :
    pair ∈ boundedFinsuppSplits n target ↔
      pair.1 + pair.2 = target := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩
    have hle : ∀ c, (e c).val ≤ target c :=
      (Finset.mem_filter.mp he).2
    apply Finsupp.ext
    intro c
    simp [Finsupp.add_apply, Nat.add_sub_of_le (hle c)]
  · intro h
    have hleft (c : C) : pair.1 c ≤ target c := by
      have hc := congrArg (fun s : C →₀ ℕ => s c) h
      simp only [Finsupp.add_apply] at hc
      omega
    let e : C → Fin (n + 1) := fun c =>
      ⟨pair.1 c, Nat.lt_succ_of_le ((hleft c).trans (hbound c))⟩
    apply Finset.mem_image.mpr
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro c
      exact hleft c
    · apply Prod.ext
      · apply Finsupp.ext
        intro c
        simp [e]
      · apply Finsupp.ext
        intro c
        have hc := congrArg (fun s : C →₀ ℕ => s c) h
        simp only [Finsupp.add_apply] at hc
        simp [e, ← hc]

/-- The bounded splits of a bounded exponent are its antidiagonal. -/
theorem boundedFinsuppSplits_eq_antidiagonal
    (n : ℕ) (target : C →₀ ℕ)
    (hbound : ∀ c, target c ≤ n) :
    boundedFinsuppSplits n target =
      Finset.HasAntidiagonal.antidiagonal target := by
  ext pair
  simp only [mem_boundedFinsuppSplits_iff n target hbound,
    Finset.HasAntidiagonal.mem_antidiagonal]

end SymPlGH
