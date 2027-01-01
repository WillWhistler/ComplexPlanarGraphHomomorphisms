module

public import SymPlGH.Evaluation.Odd.Record.HostOPairing
public import SymPlGH.Evaluation.Odd.Record.HostSideMirrorOf
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRecord
public import SymPlGH.Evaluation.Odd.Structure.PassMirrorEvalCut
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The evaluation form of the mirror of the passages of a block from opened maps (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

Two bends of the adjoints of opened passages `c : B d → d B` and `c' : B dᵛ → dᵛ B` of a block word
`B = [d, dᵛ, d, dᵛ]` through the adjoint of the cup of `d` and a form `F` of the block, with the identities of the
block realized by a projection `e`, are an identity of opened maps. When the form is the nested cap of `B` cut by `e`
on both legs, `e` is its own mate for the nested cap and the passages absorb `e`, the readings satisfy the evaluation
form of the mirror of the passage for the pairing of `dᵛ` with `d` and the nested pairing of `B`
(`RecordDatum.OPairing.passMirrorEval_of_opened`); the adjoint of the cup of `d` is the cap of that pairing.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace OPairing

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (snake : R.Snake) (d : Fin R.letters)
  (hdd : R.dual (R.dual d) = d)

set_option hygiene false in
local notation "B4" => [d, R.dual d, d, R.dual d]

open scoped Notation.𝔻_𝔼 Notation.𝔹

set_option hygiene false in
local notation "O₂" => dualLetter laws snake d hdd

set_option hygiene false in
local notation "PB" => block (ofLetter laws snake d) (dualLetter laws snake d hdd)

/-- **The evaluation form of the mirror of the passages from the realized bends** (Lemmas 15.16 and 15.17): an
identity of opened maps of the two bends of the adjoints of the passages, with every identity of the block a
projection `e`, the form `F` the nested cap cut by `e` and the cap of `d dᵛ` the adjoint of the cup of `d`, gives the
evaluation form of the mirror of the passages for the readings, when `e` is self-adjoint, idempotent and its own mate
and the passages absorb `e`. -/
theorem passMirrorEval_of_opened {cD : R.OMap (B4 ++ [d]) ([d] ++ B4)}
    {cE : R.OMap (B4 ++ [R.dual d]) ([R.dual d] ++ B4)}
    {e : R.OMap B4 B4} {F : R.OMap (B4 ++ B4) []} (hpiv : R.PivotalBends')
    (hcD : R.OBimod laws cD) (hcE : R.OBimod laws cE) (he : R.OBimod laws e)
    (hee : ocomp laws e e = e) (hea : oadj laws e = e)
    (hD : ocomp laws cD (otensor laws e (oid laws [d])) = cD)
    (hE : ocomp laws cE (otensor laws e (oid laws [R.dual d])) = cE)
    (hEt : ocomp laws (PB).cap (otensor laws e (oid laws B4)) = ocomp laws (PB).cap (otensor laws (oid laws B4) e))
    (hF : F = ocomp laws (PB).cap (otensor laws e e))
    (hΩ : ocomp laws (v := B4 ++ ([d, R.dual d] ++ B4))
        (ocomp laws (v := B4 ++ B4) F (otensor laws e (ocomp laws e (otensor laws (oadj laws (ocup laws d)) e))))
        (otensor laws (oadj laws cD) (otensor laws (oid laws [R.dual d]) e) :
          R.OMap (([d] ++ B4) ++ ([R.dual d] ++ B4)) ((B4 ++ [d]) ++ ([R.dual d] ++ B4))) =
      ocomp laws (v := [d] ++ ((B4 ++ B4) ++ [R.dual d]))
        (ocomp laws (v := [d, R.dual d]) (oadj laws (ocup laws d))
          (otensor laws (oid laws [d]) (ocomp laws (oid laws [R.dual d]) (otensor laws F (oid laws [R.dual d])))))
        (otensor laws (otensor laws (oid laws [d]) e) (oadj laws cE) :
          R.OMap (([d] ++ B4) ++ ([R.dual d] ++ B4)) (([d] ++ B4) ++ (B4 ++ [R.dual d])))) :
    ((wordDagger laws).adjoint (wordRd laws cD : 𝔹 ⊗ 𝔻 ⟶ 𝔻 ⊗ 𝔹) ▷ (𝔼 ⊗ 𝔹)) ≫
        (𝟙 ((𝔹 ⊗ 𝔻) ⊗ (𝔼 ⊗ 𝔹)) ⊗≫ 𝔹 ◁ ((O₂).P.evaluation' ▷ 𝔹) ⊗≫ (PB).P.evaluation') =
      ((𝔻 ⊗ 𝔹) ◁ (wordDagger laws).adjoint (wordRd laws cE : 𝔹 ⊗ 𝔼 ⟶ 𝔼 ⊗ 𝔹)) ≫
        (𝟙 ((𝔻 ⊗ 𝔹) ⊗ (𝔹 ⊗ 𝔼)) ⊗≫ 𝔻 ◁ ((PB).P.evaluation' ▷ 𝔼) ⊗≫ (O₂).P.evaluation') := by
  have hκ : oadj laws (ocup laws d) = (O₂).cap :=
    eq_of_heq ((oadj_ocup_heq_ocap (laws := laws) hpiv d (R.dual d) rfl).trans (heq_ocast _ rfl _).symm)
  rw [hκ] at hΩ
  subst hF
  have hcap := (PB).obimod_cap
  have hκc := (O₂).obimod_cap
  have he1 := obimod_oid laws [d]
  have he2 := obimod_oid laws [R.dual d]
  have hκe := obimod_otensor hκc he
  have hA1 := obimod_otensor (obimod_oadj laws hcD) (obimod_otensor he2 he)
  have hA2 := obimod_otensor he (obimod_ocomp he hκe)
  have hA3 := obimod_ocomp hcap (obimod_otensor he he)
  have hB1 := obimod_otensor (obimod_otensor he1 he) (obimod_oadj laws hcE)
  have hB3 := obimod_otensor hA3 he2
  have hB2 := obimod_otensor he1 (obimod_ocomp he2 hB3)
  have W := congrArg (wordRd laws) hΩ
  rw [wordRd_ocomp laws hA1 (obimod_ocomp hA3 hA2), wordRd_ocomp laws hA2 hA3,
    wordRd_otensor laws (obimod_oadj laws hcD) (obimod_otensor he2 he), wordRd_oadj laws hcD,
    wordRd_otensor laws he2 he, wordRd_otensor laws he (obimod_ocomp he hκe), wordRd_ocomp laws hκe he,
    wordRd_otensor laws hκc he, wordRd_ocomp laws (obimod_otensor he he) hcap, wordRd_otensor laws he he,
    wordRd_ocomp laws hB1 (obimod_ocomp hκc hB2), wordRd_ocomp laws hB2 hκc,
    wordRd_otensor laws (obimod_otensor he1 he) (obimod_oadj laws hcE), wordRd_otensor laws he1 he,
    wordRd_oadj laws hcE, wordRd_otensor laws he1 (obimod_ocomp he2 hB3), wordRd_ocomp laws hB3 he2,
    wordRd_otensor laws hA3 he2, wordRd_ocomp laws (obimod_otensor he he) hcap, wordRd_otensor laws he he,
    wordRd_oid, wordRd_oid, ← (PB).hcap, ← (O₂).hcap] at W
  have hea' : (wordDagger laws).adjoint (wordRd laws e) = wordRd laws e := by
    rw [← wordRd_oadj laws he, hea]
  have hee' : wordRd laws e ≫ wordRd laws e = wordRd laws e := by
    rw [← wordRd_ocomp laws he he, hee]
  have hself : (wordRd laws e ▷ 𝔹) ≫ (PB).P.evaluation' = (𝔹 ◁ wordRd laws e) ≫ (PB).P.evaluation' := by
    have k := congrArg (wordRd laws) hEt
    rw [wordRd_ocomp laws (obimod_otensor he (obimod_oid laws _)) hcap,
      wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) he) hcap, wordRd_otensor laws he (obimod_oid laws _),
      wordRd_otensor laws (obimod_oid laws _) he, wordRd_oid, ← (PB).hcap] at k
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom]
    exact k
  have ha : (wordRd laws e ▷ 𝔻) ≫ (wordRd laws cD : 𝔹 ⊗ 𝔻 ⟶ 𝔻 ⊗ 𝔹) = wordRd laws cD := by
    have k := congrArg (wordRd laws) hD
    rw [wordRd_ocomp laws (obimod_otensor he (obimod_oid laws _)) hcD, wordRd_otensor laws he (obimod_oid laws _),
      wordRd_oid] at k
    rw [← MonoidalCategory.tensorHom_id]
    exact k
  have ha' : (wordRd laws e ▷ 𝔼) ≫ (wordRd laws cE : 𝔹 ⊗ 𝔼 ⟶ 𝔼 ⊗ 𝔹) = wordRd laws cE := by
    have k := congrArg (wordRd laws) hE
    rw [wordRd_ocomp laws (obimod_otensor he (obimod_oid laws _)) hcE, wordRd_otensor laws he (obimod_oid laws _),
      wordRd_oid] at k
    rw [← MonoidalCategory.tensorHom_id]
    exact k
  refine Structure.passMirror_eval_of_cut (wordDagger laws) (B := 𝔹) (T := 𝔻) (T' := 𝔼) (wordRd laws cD)
    (wordRd laws cE) (wordRd laws e) (O₂).P.evaluation' (PB).P.evaluation' hea' hee' hself ha ha' ?_
  simp only [word_assoc_hom, word_assoc_inv, word_leftUnitor_hom, eqToHom_refl]
  repeat (first | erw [Category.id_comp] at W | erw [Category.comp_id] at W)
  repeat (first | erw [Category.id_comp] | erw [Category.comp_id])
  exact W

end OPairing

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
