module

public import SymPlGH.Evaluation.Odd.Structure.CornerIdentityWire
public import SymPlGH.Evaluation.Odd.Structure.OuterPositions

/-!
# The right position is central on the opened corner (Lemma 15.16)

`M^R_(JJ') Z_0 = [J = J'] Z_0`: `O_R` passes `U Y` by the literal exchange (Lemma 15.16).

On the corner carrier `Y_S = U Y`, the passage of `O_R` reads the copied point `J₀` literally: its blocks
at `J₀` are `U_m^* M^R_(J J₀) U_m = [J = J₀] 1`, since `M^R_(J J₀) Z₀ = [J = J₀] Z₀` with `Z₀ = U_m U_m^*`.
Hence the position `p` of the copied point at a right slot passes the opening `F(Y_S)`, and acts equally
on both sides of it:

* `OpenedCarrierData.left_eq_right_of_passes`: a passing element of the reference acts equally on both
  sides of an opened carrier;
* `OddSupportPair.cornerCarrier_point`: the blocks of `O_R` on `Y_S` at the copied point;
* `OddSupportPair.cornerCarrier_unitCommutes`: `p F(Y_S) = F(Y_S) p`, the hypothesis `hpY` of
  `cut_rightSquare` at the corner.
* `CodeFamily.Carrier.restrict_pointBlock`, `OuterOpening.restrict_unitCommutes_of`: the same for a restriction
  `U^* W U` of a carrier on which the own code reads its point as `U U^*` and kills it by its other blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D : OpenedCarrierData laws std hV hp)

/-- **A passing element acts equally on both sides of the opened carrier.** -/
theorem left_eq_right_of_passes (T : regularAlg m laws)
    (pass : PassesCarrier m η D.c (T : Matrix X X ℂ)) :
    D.letter.bim.left (⟨cornerHom hV T, T, rfl⟩ : cornerAlg hV) =
      D.letter.bim.right (op (⟨cornerHom hV T, T, rfl⟩ : cornerAlg hV)) := by
  change (Supported.recast D.supported).left _ = (Supported.recast D.supported).right _
  rw [Supported.cornerLeft_mk, Supported.cornerRight_mk]
  change (Vᴴ * (T : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) =
    (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * openedRight m η D.c (T : Matrix X X ℂ) *
      (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ))
  unfold PassesCarrier at pass
  rw [pass, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

end OpenedCarrierData

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd

open CategoryTheory Matrix MulOpposite SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Classical Matrix Kronecker

/-- **The own code passes a restriction literally at its point** (Lemma 15.16): when the code `s` reads its point
`x` on `W` as `U U^*` and its other blocks at `x` kill `U U^*`, the blocks of `s` through `U^* W U` at `x` are
`[x' = x] 1`. -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.Carrier.restrict_pointBlock {σ : Type} [Fintype σ]
    [DecidableEq σ] {F : CodeFamily σ} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (W : F.Carrier X) (Um : Matrix X Y ℂ) (iso : Umᴴ * Um = 1)
    (keep : ∀ s a b, passageBlock (W.pass s) a b * Um = Um * (Umᴴ * passageBlock (W.pass s) a b * Um))
    {s : σ} (x : F.X s) (hpt : passageBlock (W.pass s) x x = Um * Umᴴ)
    (hoff : ∀ b, b ≠ x → passageBlock (W.pass s) b x * (Um * Umᴴ) = 0) (x' : F.X s) :
    passageBlock ((W.restrict Um iso keep).pass s) x' x = if x' = x then 1 else 0 := by
  have hb : passageBlock (W.pass s) x' x * (Um * Umᴴ) = if x' = x then Um * Umᴴ else 0 := by
    split_ifs with h
    · subst h
      rw [hpt, Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ, iso, Matrix.one_mul]
    · exact hoff x' h
  change Umᴴ * passageBlock (W.pass s) x' x * Um = _
  calc Umᴴ * passageBlock (W.pass s) x' x * Um
      = Umᴴ * (passageBlock (W.pass s) x' x * (Um * Umᴴ)) * Um := by
        simp only [Matrix.mul_assoc, iso, Matrix.mul_one]
    _ = _ := by
        rw [hb]
        split_ifs
        · simp only [Matrix.mul_assoc, iso, Matrix.mul_one]
        · simp

/-- **The position of the point is central on the opened restriction** (Lemma 15.16): under the hypotheses of
`CodeFamily.Carrier.restrict_pointBlock`, the position `p` of `x` at a slot acts equally on both sides of
`F(U^* W U)`. -/
theorem OuterOpening.restrict_unitCommutes_of {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
    (O : OuterOpening F) {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (W : F.Carrier X) (Um : Matrix X Y ℂ)
    (iso : Umᴴ * Um = 1)
    (keep : ∀ s a b, passageBlock (W.pass s) a b * Um = Um * (Umᴴ * passageBlock (W.pass s) a b * Um))
    {s : σ} (x : F.X s) (flips : F.PointFlips s x) (hpt : passageBlock (W.pass s) x x = Um * Umᴴ)
    (hoff : ∀ b, b ≠ x → passageBlock (W.pass s) b x * (Um * Umᴴ) = 0)
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
    (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass W O.sort O.res.ι) (V * Vᴴ))
    (i : Fin (O.n + 2)) (p : cornerAlg hV) (hpx : p = O.cornerPos hV x i) (hz : ∀ a, p * a = a * p) :
    UnitCommutes (BimCat.centralUnit p hz)
      (carrierData O.res (W.restrict Um iso keep) hV hp (O.restrict_pass_of W Um iso keep hV hp pass)).letter := by
  rw [BimCat.unitCommutes_iff]
  subst hpx
  exact (carrierData O.res (W.restrict Um iso keep) hV hp
      (O.restrict_pass_of W Um iso keep hV hp pass)).left_eq_right_of_passes
    (O.position x i)
    (O.position_passesCarrier (W.restrict Um iso keep) s x i
      (CodeFamily.Carrier.restrict_pointBlock W Um iso keep x hpt hoff) (O.position_central flips i))


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

end SymPlGH.Evaluation.Odd
