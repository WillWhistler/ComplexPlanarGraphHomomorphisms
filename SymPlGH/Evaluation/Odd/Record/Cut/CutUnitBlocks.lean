module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutUnitActions
public import SymPlGH.Evaluation.Odd.Record.HostBlockFactorVacua
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyEndCut

/-!
# The turned actions of the cut units of a vacuum of a record compose as the blocks (Section 15 and Lemma 15.17)

Section 15 and Lemma 15.17.

At a vacuum `v` of record vacua with their laws, the cut units `u_i = rU ≫ rQ_i` are passed by the self-crossing as
the unit is (`RecordDatum.RecordVacua.cutUnit_cross`) and fixed by the projection
(`Q_supp`). For an action `G` of the host on a letter that is a module for the braided-opposite product
`rX ≫ rM` (the whole turned laws), if the cut units are the readings of opened states `c_i` with
`mul ∘ (c_k ⊗ c_i) = [i = k] c_i`, the actions of the cut units compose as the blocks
(`RecordDatum.RecordVacua.cutUnit_acts_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- **The actions of the cut units compose as the blocks**, with the zero state acting by zero in place of a
monoidal preadditive structure. -/
theorem copyStateAct_blocks_of_law' {H Z : C} (G : H ⊗ Z ⟶ Z) (X : H ⊗ H ⟶ H ⊗ H) (E : H ⟶ H)
    (M : H ⊗ H ⟶ H) (hlaw : ((X ≫ M) ▷ Z) ≫ G = (α_ H H Z).hom ≫ (H ◁ G) ≫ G)
    (hzero : ((0 : 𝟙_ C ⟶ H) ▷ Z) = 0)
    {ι : Type} [DecidableEq ι] (c : ι → (𝟙_ C ⟶ H))
    (hcross : ∀ i, (λ_ H).inv ≫ (c i ▷ H) ≫ X = E ≫ (ρ_ H).inv ≫ (H ◁ c i)) (hce : ∀ k, c k ≫ E = c k)
    (hprod : ∀ i k, (λ_ (𝟙_ C)).inv ≫ (c k ⊗ₘ c i) ≫ M = if i = k then c i else 0) (i k : ι) :
    copyStateAct G (c i) ≫ copyStateAct G (c k) = if i = k then copyStateAct G (c i) else 0 := by
  rw [copyStateAct_comp_of_law G (X ≫ M) hlaw (c k) (c i), crossProd_of_laws X E M (c k) (c i) (hcross k) (hce i),
    hprod k i]
  by_cases h : i = k
  · subst h
    simp
  · simp [h, Ne.symm h, copyStateAct, hzero]

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws}

/-- **The turned actions of the cut units compose as the blocks** (Section 15 and Lemma 15.17): for a module `G` of the
braided-opposite product of the host at `v`, with the cut units read from opened states `c_i` satisfying
`mul ∘ (c_k ⊗ c_i) = [i = k] c_i`, `act(u_i) ∘ act(u_k) = [i = k] act(u_i)`. -/
theorem cutUnit_acts_blocks (hX : X.RecordLaws) (v : X.V) {d : Fin R.letters}
    (G : X.rH v ⊗ (⟨[d]⟩ : WordCat laws) ⟶ ⟨[d]⟩)
    (hlaw : ((X.rX v v ≫ X.rM v) ▷ (⟨[d]⟩ : WordCat laws)) ≫ G = (α_ _ _ _).hom ≫ (X.rH v ◁ G) ≫ G)
    [DecidableEq (X.ι v)] (c : X.ι v → R.OMap [] (X.host v)) (hcb : ∀ i, R.OBimod laws (c i))
    (hcu : ∀ i, X.rU v ≫ X.rQ v i = wordRd laws (c i))
    (hprod : ∀ i k, ocomp laws (X.mul v) (otensor laws (c k) (c i)) = if i = k then c i else 0) (i k : X.ι v) :
    copyStateAct G (X.rU v ≫ X.rQ v i) ≫ copyStateAct G (X.rU v ≫ X.rQ v k) =
      if i = k then copyStateAct G (X.rU v ≫ X.rQ v i) else 0 := by
  have hzero : ((0 : 𝟙_ (WordCat laws) ⟶ X.rH v) ▷ (⟨[d]⟩ : WordCat laws)) = 0 := by
    have e : (0 : 𝟙_ (WordCat laws) ⟶ X.rH v) = wordRd laws (0 : R.OMap [] (X.host v)) := wordRd_zero'.symm
    rw [e, ← MonoidalCategory.tensorHom_id, ← wordRd_oid,
      ← wordRd_otensor laws obimod_zero (obimod_oid laws _), otensor_zero_left, wordRd_zero']
  refine copyStateAct_blocks_of_law' G (X.rX v v) (X.rE v) (X.rM v) hlaw hzero (fun i => X.rU v ≫ X.rQ v i)
    (cutUnit_cross hX v) (fun k => by rw [Category.assoc, hX.Q_supp v k]) (fun i k => ?_) i k
  rw [hcu, hcu, ← wordRd_otensor laws (hcb k) (hcb i),
    ← wordRd_ocomp laws (obimod_otensor (hcb k) (hcb i)) (X.obimod_mul v), hprod]
  split_ifs
  · exact leftUnitor_inv_comp_word laws [] _
  · rw [wordRd_zero']
    exact leftUnitor_inv_comp_word laws [] _

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
