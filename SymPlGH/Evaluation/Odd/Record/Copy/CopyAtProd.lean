module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions

/-!
# The product of the copies at a position (Lemma 15.17: the product and unit squares carry the block)

See Lemma 15.17.

If the copies at the base multiply as `mul ∘ (c_k ⊗ c_i) = [i = k] c_i`, the copies at a position `p` multiply
the same way for the product moved to `p` (`RecordDatum.SlotOrbit.copyAt_prod`): the twist by the shift of `p`
carries products to products and the labels by a bijection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace SlotOrbit

variable (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι)

omit laws in
private theorem otwist_zeroC (hR : R.Laws) (g : R.Perms) {u v : List (Fin R.letters)} :
    otwist hR g (0 : R.OMap u v) = 0 := by
  have h0 : atUnit (R.regAlgebra hR) (0 : R.OMap u v) = 0 := by
    ext p q
    simp [atUnit]
  unfold otwist
  rw [h0]
  ext p q
  simp [leftExtend, slotTwist]

/-- **The copies at a position multiply as at the base** (Lemma 15.17): from `mul ∘ (c_k ⊗ c_i) = [i = k] c_i` at the
base, `mul_p ∘ (c_(p,k) ⊗ c_(p,i)) = [i = k] c_(p,i)` for the product and the copies moved to `p`. -/
theorem copyAt_prod [DecidableEq ι] {w : List (Fin R.letters)} {mul : R.OMap (w ++ w) w} (hm : R.LeftLinear mul)
    (c : ι → R.OMap [] w) (hprod : ∀ i k, ocomp laws mul (otensor laws (c k) (c i)) = if i = k then c i else 0)
    (p : O.V) (i k : ι) :
    ocomp laws (O.mapAt laws mul p) (otensor laws (O.copyAt laws A c p k) (O.copyAt laws A c p i)) =
      if i = k then O.copyAt laws A c p i else 0 := by
  unfold mapAt copyAt
  rw [← otwist_otensor, ← otwist_ocomp laws _ hm, hprod]
  by_cases h : i = k
  · subst h
    simp
  · have h' : A.act (O.shift p)⁻¹ i ≠ A.act (O.shift p)⁻¹ k := fun e => h (by
      have := congrArg (A.act (O.shift p)) e
      rwa [A.act_act_inv, A.act_act_inv] at this)
    simp only [h, h', ite_false]
    exact otwist_zeroC laws _

end SlotOrbit

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
