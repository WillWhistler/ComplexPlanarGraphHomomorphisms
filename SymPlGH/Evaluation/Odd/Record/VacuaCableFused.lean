module

public import SymPlGH.Evaluation.Odd.Record.VacuaCableRealized
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitLaws

/-!
# The base cable is natural for the slot twists of a passage through a fused letter (Lemmas 15.16 and 15.17)

Lemmas 13.27, 15.16 and 15.17.

When the passage of a host through a letter `c` is the passage along an isometry `φ : [c] → [x, y]`, fixed by the slot
twists, of the cable of the passages through `x` and `y`, the slot twist of the passage through `c` is the passage
along `φ` of the cable of the twisted passages (`otwist_fusedPassO`). The cable of two natural passages is natural,
and `φ` with its adjoint is natural for the base cable (`cabNat_of_fused`), so the base cable is natural for the
twisted passage through `c` as soon as it is natural for the twisted passages through `x` and `y`
(`baseNat_otwist_fusedPassO`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {h : List (Fin R.letters)}
  {e₀ : R.OMap h h} {pass₀ : ∀ c : Fin R.letters, R.OMap (h ++ [c]) ([c] ++ h)}

/-- **The base cable is natural for the slot twist of a passage through a fused letter** (Lemmas 15.16 and 15.17): the
passage through `c` is the passage along an isometry `φ: [c] → [x, y]` fixed by the slot twists
of the cable of the passages through `x` and `y`, and the base cable is natural for the twisted passages through `x`
and `y`. -/
theorem baseNat_otwist_fusedPassO (hE : wordRd laws e₀ ≫ wordRd laws e₀ = wordRd laws e₀)
    (hp : ∀ c, R.OBimod laws (pass₀ c))
    (hps : ∀ c, (wordRd laws e₀ ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (pass₀ c) = wordRd laws (pass₀ c))
    (hpr : ∀ c, wordRd laws (pass₀ c) ≫ ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws e₀) = wordRd laws (pass₀ c))
    {x y c : Fin R.letters} {φ : R.OMap [c] [x, y]} (hφ : R.OBimod laws φ)
    (hφφ : ocomp laws φ (oadj laws φ) = oid laws [x, y]) (hφt : ∀ g, otwist laws g φ = φ)
    (hc : pass₀ c = fusedPassO laws (pass₀ x) (pass₀ y) φ) (k : R.Perms)
    (nx : CabNat (h := (⟨h⟩ : WordCat laws)) (wordRd laws e₀) (fun c => wordRd laws (pass₀ c))
      (wordRd laws (otwist laws k (pass₀ x))))
    (ny : CabNat (h := (⟨h⟩ : WordCat laws)) (wordRd laws e₀) (fun c => wordRd laws (pass₀ c))
      (wordRd laws (otwist laws k (pass₀ y)))) :
    CabNat (h := (⟨h⟩ : WordCat laws)) (wordRd laws e₀) (fun c => wordRd laws (pass₀ c))
      (wordRd laws (otwist laws k (pass₀ c))) := by
  have hΦ : (wordDagger laws).adjoint (wordRd laws φ) ≫ wordRd laws φ = 𝟙 _ := by
    rw [← wordRd_oadj laws hφ, ← wordRd_ocomp laws (obimod_oadj laws hφ) hφ, hφφ, wordRd_oid]
  have hpc : wordRd laws (pass₀ c) = passAlong (wordDagger laws)
      (Structure.cab (wordRd laws (pass₀ x)) (wordRd laws (pass₀ y))) (wordRd laws φ) := by
    rw [hc, wordRd_fusedPassO laws (hp x) (hp y) hφ]
    rfl
  have hf := cabNat_of_fused (p := fun c => wordRd laws (pass₀ c)) hpr hΦ hpc
  rw [hc, otwist_fusedPassO laws k (hφt k),
    wordRd_fusedPassO laws (obimod_otwist laws k (hp x)) (obimod_otwist laws k (hp y)) hφ]
  exact cabNat_passAlong hE hps (cabNat_cab hE hps nx ny) hf.1 hf.2

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
