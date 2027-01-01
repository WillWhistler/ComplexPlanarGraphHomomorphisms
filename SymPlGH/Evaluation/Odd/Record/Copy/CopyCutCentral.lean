module

public import SymPlGH.Evaluation.Odd.Structure.RangeCrossedCentral
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws

/-!
# A copy fixed by the separability projection and passed by the self-crossing is central (Lemma 15.17)

Lemma 15.17 (the crossed centralizer is the range of the crossed action of the separability
cup), Lemma 15.17 (the lifted block units `p̂_i` are central).

* `RecordDatum.central_of_osepW`: for opened maps of a word whose readings form a vacuum on the range of the projection
  (`Structure.RangePassage`), a bimodule state on the projection fixed by the separability projection `osepW` and
  passed by the self-crossing as the unit is central for the product (`CopyCutData.c_central`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {w : List (Fin R.letters)} {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
  {X : R.OMap (w ++ w) (w ++ w)} {c : R.OMap [] w}

/-- **A copy fixed by the separability projection and passed by the self-crossing is central**
(`CopyCutData.c_central`): `m (1 ⊗ c) = m (c ⊗ 1)`. -/
theorem central_of_osepW (B : Structure.RangePassage (wordDagger laws) (⟨w⟩ : WordCat laws))
    (hBe : B.e = wordRd laws e) (hBm : B.mul = wordRd laws mul) (hBu : B.unit = wordRd laws unit)
    (hBs : B.self = wordRd laws X) (he : R.OBimod laws e) (hm : R.OBimod laws mul) (hu : R.OBimod laws unit)
    (hX : R.OBimod laws X) (hc : R.OBimod laws c) (hce : ocomp laws e c = c)
    (hZ : ocomp laws (osepW laws mul unit X) c = c)
    (hcross : ocomp laws X (otensor laws c (oid laws w)) =
      ocomp laws (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) c)) e) :
    ocomp laws mul (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) c)) = copyCutO laws mul c := by
  have h1 := obimod_otensor (obimod_oid laws w) hc
  have hcE : wordRd laws c ≫ B.e = wordRd laws c := by
    rw [hBe, ← wordRd_ocomp laws hc he, hce]
  have hZr : wordRd laws c ≫ SymPlGH.Evaluation.Symmetric.sepMorW (wordDagger laws) B.mul B.unit B.self =
      wordRd laws c := by
    rw [hBm, hBu, hBs, ← wordRd_osepW hm hu hX, ← wordRd_ocomp laws hc (obimod_osepW hm hu hX), hZ]
  have hXr : (λ_ (⟨w⟩ : WordCat laws)).inv ≫ (wordRd laws c ▷ (⟨w⟩ : WordCat laws)) ≫ B.self =
      B.e ≫ (ρ_ (⟨w⟩ : WordCat laws)).inv ≫ ((⟨w⟩ : WordCat laws) ◁ wordRd laws c) := by
    have h := congrArg (wordRd laws) hcross
    rw [wordRd_ocomp laws (obimod_otensor hc (obimod_oid laws w)) hX,
      wordRd_otensor laws hc (obimod_oid laws w), wordRd_oid, MonoidalCategory.tensorHom_id,
      wordRd_ocomp laws he (obimod_ocast (List.append_nil w) rfl h1), wordRd_ocast_append_nil,
      wordRd_otensor laws (obimod_oid laws w) hc, wordRd_oid, MonoidalCategory.id_tensorHom] at h
    rw [hBs, hBe, leftUnitor_inv_word, Category.id_comp]
    simpa only [Category.assoc] using h
  have key := B.central_of_sepMorW hcE hZr hXr
  rw [hBm] at key
  refine wordRd_injective laws (obimod_ocomp hm (obimod_ocast (List.append_nil w) rfl h1))
    (obimod_copyCutO hm hc) ?_
  rw [wordRd_ocomp laws (obimod_ocast (List.append_nil w) rfl h1) hm, wordRd_ocast_append_nil,
    wordRd_otensor laws (obimod_oid laws w) hc, wordRd_oid, MonoidalCategory.id_tensorHom,
    wordRd_copyCutO hm hc]
  simpa only [Category.assoc, mulByState] using key

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
