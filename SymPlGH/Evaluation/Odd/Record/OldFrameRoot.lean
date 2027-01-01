module

public import SymPlGH.Evaluation.Odd.Record.FrameDatumRoot

/-!
# The record datum on old letters rooted at an available projection (Section 15)

See Section 15. The statements of FrameDatumRoot for any family of old letters
(`EvenLetterFamily.ofOld letters oldDim carrier dual`) with mate carriers, genuine cups and caps and
the opened readers of natural actions `rd`: the datum rooted at a central idempotent `h` and read at
a minimal central idempotent `e` under `h` (`oldFrameDatumAt`) has its laws
(`oldFrameDatumAt_laws`), and for an algebraic `h` some algebraic `e` exists
(`exists_oldFrameDatum_laws_at_root`). The charge-typed odd letters are an instance.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)
  (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters) (hdim : ∀ a, oldDim (dual a) = oldDim a)
  (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
  (rd : ∀ a, F.Reader (carrier a) (I.letterSort a))

/-- **The record datum on the old letters rooted at `h`**, read at the block `e`. -/
abbrev oldFrameDatumAt (h e : Fin k → ℂ) : ComplexRecordData :=
  evenComplexData (EvenLetterFamily.ofOld letters oldDim carrier dual) sort R.ι
    (((I.withReading _ sort R.ι
      (ComplexRecordData.minimalRow (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) e)).withRoot h).withActionReaders
        R letters oldDim carrier dual rd)

/-- **The laws of the record datum on the old letters rooted at `h` and read at `e`**: `h` a central idempotent over
the minimal central idempotent `e`. -/
theorem oldFrameDatumAt_laws (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (mate : MateCarriers letters oldDim carrier dual hdim)
    (cups : GenuineCups letters oldDim carrier dual hdim I) (caps : GenuineCaps letters oldDim carrier dual hdim I)
    (right : ActionReadersRight R letters oldDim carrier dual
      I rd)
    (h e : Fin k → ℂ)
    (hhc : CompCentral (R := R) h) (hhi : compProd (R := R) h h = h) (hhe : compProd (R := R) h e = e)
    (hc : CompCentral (R := R) e) (hi : compProd (R := R) e e = e) (h0 : e ≠ 0)
    (hmin : ∀ z, CompCentral (R := R) z → ∃ c : ℂ, compProd (R := R) z e = c • e) :
    (oldFrameDatumAt R letters oldDim carrier dual I rd h e).Laws := by
  have ref := old_reference_laws R letters oldDim carrier dual
    ((I.withReading _ sort R.ι
      (ComplexRecordData.minimalRow (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) e)).withRoot h)
    (fun a i => openedActionReader R letters oldDim carrier a (rd a) i)
  have cen : ∀ z : Fin k → ℂ, CompCentral (R := R) z →
      (oldFrameDatumAt R letters oldDim carrier dual I rd h e).IsCentral z :=
    fun z hz => (evenComplexData_isCentral_iff _ _ _ _ z).2 hz
  have cen' : ∀ z : Fin k → ℂ,
      (oldFrameDatumAt R letters oldDim carrier dual I rd h e).IsCentral z →
        CompCentral (R := R) z :=
    fun z hz => (evenComplexData_isCentral_iff _ _ _ _ z).1 hz
  have pr : ∀ a b : Fin k → ℂ,
      (oldFrameDatumAt R letters oldDim carrier dual I rd h e).prod a b = compProd (R := R) a b :=
    fun a b => evenComplexData_prod _ _ _ _ a b
  have rr := ComplexRecordData.rootReadingLaws_at ref (cen h hhc) ((pr h h).trans hhi)
    ((pr h e).trans hhe) (cen e hc) ((pr e e).trans hi) h0
    (fun z hz => by obtain ⟨c, hc'⟩ := hmin z (cen' z hz); exact ⟨c, (pr z e).trans hc'⟩) rfl rfl
  refine evenLaws_of_actionReaders R letters oldDim carrier dual
    ((I.withReading _ sort R.ι
      (ComplexRecordData.minimalRow (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) e)).withRoot h)
    full rd right
    { cup_natural := ?_
      cap_natural := ?_
      root_central := rr.1
      root_idem := rr.2.1
      reading_mul := rr.2.2.1
      reading_unit := rr.2.2.2.1
      reading_star := rr.2.2.2.2.1
      reading_root := rr.2.2.2.2.2 }
  · rintro a ⟨u, ⟨⟩⟩ ⟨⟨y₁, ⟨y₂, ⟨⟩⟩⟩, v⟩
    have hc := ofOld_cup_natural_apply R letters oldDim carrier dual hdim mate
      _ cups a u y₁ y₂ v
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
    exact hc
  · rintro a ⟨u, ⟨z', ⟨z, ⟨⟩⟩⟩⟩ ⟨⟨⟩, v⟩
    have hc := ofOld_cap_natural_apply R letters oldDim carrier dual hdim mate
      _ caps a u z' z v
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
    exact hc

end SymPlGH.Evaluation.Odd.Record
