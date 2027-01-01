module

public import SymPlGH.Paper.Section14StepsDualStrings

/-!
# Numbered strings with few colour wires have bounded multiplicities (Lemma 14.48(c))

The last clause of Lemma 14.48(c): a numbered string with at most four colour wires has multiplicities bounded by a
constant that depends on the datum only. A factor of a string is a numbered letter (`NumLetter`, multiplicities
those of its matching) or a colour factor: any carrier of the family with at most as many coordinates as the
largest colour wire, with any projection commuting with both actions (`StringPart`). The colour wires of the
family and their duals are such carriers (`card_X_le_familyColourCount`).

* `StringPart.concat`, `factorString`: the string of a nonempty list of factors, `f₀ (f₁ (⋯ f_r))`;
* `partMult_concat`: the multiplicities of a string compose (Lemma 14.48(b));
* `partMult_le_colour`: a colour factor has multiplicities at most `n δ`, `n` the largest number of colours and
  `δ` the largest size of a simple summand;
* `factorString_mult_le_pow`: a string with `k` colour factors has multiplicities at most `(#summands · n δ)^k`;
* `numberedString_mult_le` (**Lemma 14.48(c), the bound**): a numbered string with at most four colour factors has
  multiplicities at most `(#summands · n δ + 1)^4`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDualStrings

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsSingleParts
open SymPlGH.Paper.StepsFamilySingle SymPlGH.Paper.StepsNumberedStrings SymPlGH.Paper.StepsStringsFamily
open SymPlGH.Paper.StepsNumberedMultiplicities
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
  (W : Wedderburn (famAlg R))

/-- **A part of a string**: a carrier `X` of the family with a projection `Θ` on `N ⊗ X` commuting with both
actions. -/
structure StringPart where
  X : Type
  [fX : Fintype X]
  [dX : DecidableEq X]
  P : F.Carrier X
  Θ : Matrix (Fin k × X) (Fin k × X) ℂ
  comm : (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) Θ
  idem : Θ * Θ = Θ

attribute [instance] StringPart.fX StringPart.dX

variable {R}

/-- The multiplicity of the pair `(b, c)` in a part. -/
def partMult (p : StringPart R) (b c : W.B) : ℚ :=
  pairMult (famAlg R) W (F.compPass p.P sort R.ι) (LinearMap.range p.Θ.mulVecLin) b c

theorem partMult_nonneg (p : StringPart R) (b c : W.B) : 0 ≤ partMult W p b c := by
  unfold partMult pairMult
  positivity

/-- The part of a numbered letter. -/
def NumLetter.toPart (l : NumLetter R W) : StringPart R where
  X := l.X
  P := l.P
  Θ := l.Θ
  comm := l.comm
  idem := l.idem

theorem partMult_toPart (l : NumLetter R W) (b c : W.B) :
    partMult W (l.toPart W) b c = if c = l.lam b then 1 else 0 :=
  l.mult b c

/-- **The string of two parts** (Lemma 14.48(b)): on the carrier `X X'`, the projection
`(Θ ⊗ 1) P_X⁻¹ (1 ⊗ Θ') P_X`. -/
def StringPart.concat (l m : StringPart R) : StringPart R where
  X := l.X × m.X
  P := l.P.tensor m.P
  Θ := reNg (l.Θ ⊗ₖ (1 : Matrix m.X m.X ℂ)) * strTg (F.compPass l.P sort R.ι) m.Θ
  comm := (fam_string_multiplicity R full W l.P m.P l.Θ l.comm l.idem m.Θ m.comm m.idem).1
  idem := (fam_string_multiplicity R full W l.P m.P l.Θ l.comm l.idem m.Θ m.comm m.idem).2.1

/-- **The multiplicities of a string of two parts compose** (Lemma 14.48(b)). -/
theorem partMult_concat (l m : StringPart R) (b c : W.B) :
    partMult W (l.concat full W m) b c = ∑ d, partMult W l b d * partMult W m d c :=
  (fam_string_multiplicity R full W l.P m.P l.Θ l.comm l.idem m.Θ m.comm m.idem).2.2 b c

/-- The part of a factor: a numbered letter, or a colour factor. -/
def factorPart : NumLetter R W ⊕ StringPart R → StringPart R
  | Sum.inl l => l.toPart W
  | Sum.inr p => p

/-- **The string of a nonempty list of factors** `f₀, f₁, …, f_r`: `f₀ (f₁ (⋯ f_r))`. -/
def factorString : NumLetter R W ⊕ StringPart R → List (NumLetter R W ⊕ StringPart R) → StringPart R
  | f, [] => factorPart W f
  | f, g :: rest => (factorPart W f).concat full W (factorString g rest)

/-- The number of colour factors of a string. -/
def colourFactors (f : NumLetter R W ⊕ StringPart R) (fs : List (NumLetter R W ⊕ StringPart R)) : ℕ :=
  (f :: fs).countP (fun g => g.isRight)

variable (F) in
/-- The largest number of colours of a wire of the family. -/
def familyColourCount : ℕ := Finset.univ.sup fun s : σ => Fintype.card (F.X s)

/-- The largest size of a simple summand of the algebra of numberings. -/
def maxSize : ℕ := Finset.univ.sup W.size

theorem card_X_le_familyColourCount (s : σ) : Fintype.card (F.X s) ≤ familyColourCount F :=
  Finset.le_sup (f := fun s : σ => Fintype.card (F.X s)) (Finset.mem_univ s)

theorem size_le_maxSize (b : W.B) : W.size b ≤ maxSize W :=
  Finset.le_sup (f := W.size) (Finset.mem_univ b)

include full in
/-- **A colour factor has multiplicities at most `n δ`**: a part on a carrier with at most `N` coordinates has
multiplicities at most `N δ`, `δ` the largest size of a summand. -/
theorem partMult_le_colour (p : StringPart R) {N : ℕ} (hN : Fintype.card p.X ≤ N) (b c : W.B) :
    partMult W p b c ≤ (N : ℚ) * maxSize W := by
  have h := pairMult_le_card W (famPass R full p.P).iso (famPass R full p.P).coiso
    (fun w _ => fam_ract_eq_rho R p.P w) p.comm p.idem b c
  have h1 : (Fintype.card p.X : ℚ) ≤ N := by exact_mod_cast hN
  have h2 : (W.size b : ℚ) ≤ maxSize W := by exact_mod_cast size_le_maxSize W b
  unfold partMult
  calc _ ≤ (Fintype.card p.X : ℚ) * W.size b := h
    _ ≤ (N : ℚ) * maxSize W := mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **The multiplicities of a numbered letter are at most one.** -/
theorem partMult_toPart_le_one (l : NumLetter R W) (b c : W.B) : partMult W (l.toPart W) b c ≤ 1 := by
  rw [partMult_toPart]; split_ifs <;> norm_num

/-- **A string with `k` colour factors has multiplicities at most `(#summands · N δ)^k`**, when every colour
factor has at most `N` coordinates (Lemma 14.48(c), by induction on the length). -/
theorem factorString_mult_le_pow {N : ℕ}
    (f : NumLetter R W ⊕ StringPart R) (fs : List (NumLetter R W ⊕ StringPart R))
    (hcol : ∀ p : StringPart R, Sum.inr p ∈ f :: fs → Fintype.card p.X ≤ N) (b c : W.B) :
    partMult W (factorString full W f fs) b c ≤
      ((Fintype.card W.B : ℚ) * (N * maxSize W)) ^ colourFactors W f fs := by
  have hB : (1 : ℚ) ≤ Fintype.card W.B := by
    have : 0 < Fintype.card W.B := Fintype.card_pos_iff.mpr ⟨b⟩
    exact_mod_cast this
  have hNδ : (0 : ℚ) ≤ N * maxSize W := by positivity
  induction fs generalizing f b c with
  | nil =>
    cases f with
    | inl l =>
      simp only [factorString, factorPart, colourFactors, List.countP_singleton, Sum.isRight_inl]
      simpa using partMult_toPart_le_one W l b c
    | inr p =>
      simp only [factorString, factorPart, colourFactors, List.countP_singleton, Sum.isRight_inr]
      simp only [ite_true, pow_one]
      calc partMult W p b c ≤ (N : ℚ) * maxSize W :=
            partMult_le_colour full W p (hcol p (List.mem_singleton_self _)) b c
        _ = 1 * ((N : ℚ) * maxSize W) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hB hNδ
  | cons g rest ih =>
    have ih' := fun b c => ih g (fun p hp => hcol p (List.mem_cons_of_mem _ hp)) b c
    simp only [factorString]
    rw [partMult_concat]
    cases f with
    | inl l =>
      have e : colourFactors W (Sum.inl l) (g :: rest) = colourFactors W g rest := by
        simp [colourFactors, List.countP_cons]
      rw [e]
      simp only [factorPart, partMult_toPart, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ (l.lam b)]
      simp only [Finset.mem_univ, ite_true]
      exact ih' _ c
    | inr p =>
      have e : colourFactors W (Sum.inr p) (g :: rest) = colourFactors W g rest + 1 := by
        simp [colourFactors, List.countP_cons]
      rw [e]
      simp only [factorPart]
      have hp := hcol p List.mem_cons_self
      calc ∑ d, partMult W p b d * partMult W (factorString full W g rest) d c
          ≤ ∑ _d : W.B, ((N : ℚ) * maxSize W) *
              ((Fintype.card W.B : ℚ) * (N * maxSize W)) ^ colourFactors W g rest :=
            Finset.sum_le_sum fun d _ => mul_le_mul (partMult_le_colour full W p hp b d) (ih' d c)
              (partMult_nonneg W _ d c) hNδ
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]; ring

/-- The constant of Lemma 14.48(c) for colour factors with at most `N` coordinates:
`(#summands · N δ + 1)^4`, `δ` the largest size of a simple summand. -/
def numberedBound (N : ℕ) : ℚ := ((Fintype.card W.B : ℚ) * (N * maxSize W) + 1) ^ 4

/-- **Lemma 14.48(c), the bound, for factors with at most `N` coordinates**: a numbered string with at most four
colour factors, each on a carrier with at most `N` coordinates, has multiplicities at most
`(#summands · N δ + 1)^4`. -/
theorem numberedString_mult_le_of_card {N : ℕ}
    (f : NumLetter R W ⊕ StringPart R) (fs : List (NumLetter R W ⊕ StringPart R))
    (hcol : ∀ p : StringPart R, Sum.inr p ∈ f :: fs → Fintype.card p.X ≤ N)
    (four : colourFactors W f fs ≤ 4) (b c : W.B) :
    partMult W (factorString full W f fs) b c ≤ numberedBound W N := by
  have h := factorString_mult_le_pow full W f fs hcol b c
  have h0 : (0 : ℚ) ≤ (Fintype.card W.B : ℚ) * (N * maxSize W) := by positivity
  unfold numberedBound
  calc _ ≤ _ := h
    _ ≤ ((Fintype.card W.B : ℚ) * (N * maxSize W) + 1) ^ colourFactors W f fs :=
        pow_le_pow_left₀ h0 (by linarith) _
    _ ≤ _ := pow_le_pow_right₀ (by linarith) four

/-- **Lemma 14.48(c), the bound**: a numbered string, a string of numbered letters and of colour factors (a colour
factor: any carrier of the family with at most as many coordinates as the largest colour wire, with any
projection commuting with both actions; for instance a colour wire or its dual), with at most four colour factors,
has multiplicities at most the constant `(#summands · n δ + 1)^4`, with `n` the largest number of colours and `δ`
the largest size of a simple summand: a constant that depends on the family and its algebra of numberings
only. -/
theorem numberedString_mult_le
    (f : NumLetter R W ⊕ StringPart R) (fs : List (NumLetter R W ⊕ StringPart R))
    (hcol : ∀ p : StringPart R, Sum.inr p ∈ f :: fs → Fintype.card p.X ≤ familyColourCount F)
    (four : colourFactors W f fs ≤ 4) (b c : W.B) :
    partMult W (factorString full W f fs) b c ≤ numberedBound W (familyColourCount F) :=
  numberedString_mult_le_of_card full W f fs hcol four b c


end SymPlGH.Paper.StepsDualStrings
