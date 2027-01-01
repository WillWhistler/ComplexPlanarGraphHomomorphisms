module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.Turned.Notation

/-!
# A passage natural for an action beside projections is natural beside identities (Lemma 15.16)

Section 15 (the `C`-actions are natural for the code passages), Lemma 15.16 (the strands are
partial isometries onto the projections of their words).

The realization of a naturality square of words carries the identities of the words to their realized projections
`e_x`, `e_b`, not to identities. `RecordDatum.natural_oid_of_absorb`: **if a passage `D` absorbs `e_x` on both sides,
a cross `c` absorbs `e_x ⊗ e_b` at its input and `e_b ⊗ e_x` at its output and `e_x` is idempotent, then the square
`D (e_x ⊗ A) = (A ⊗ e_x) (1 ⊗ c) (D ⊗ e_b)` gives the square `D (1 ⊗ A) = (A ⊗ 1) (1 ⊗ c) (D ⊗ 1)`** (the base
identity `H` of `passD_natural_of_orbit`), for the block word `bw = d dᵛ d dᵛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

open scoped Notation.bw

/-- **A naturality square beside realized projections absorbed by its maps is the square beside identities.** -/
theorem natural_oid_of_absorb {d : Fin R.letters} (D : R.OMap (bw ++ [d]) ([d] ++ bw))
    (A : R.OMap ([d] ++ bw) [d]) (c : R.OMap (bw ++ bw) (bw ++ bw)) (ex eb : R.OMap bw bw)
    (hD : R.OBimod laws D) (hA : R.OBimod laws A) (hc : R.OBimod laws c) (hex : R.OBimod laws ex)
    (heb : R.OBimod laws eb) (hex2 : ocomp laws ex ex = ex)
    (a1 : ocomp laws D (otensor laws ex (oid laws [d])) = D)
    (a2 : ocomp laws (otensor laws (oid laws [d]) ex) D = D)
    (a3 : ocomp laws c (otensor laws ex eb) = c) (a4 : ocomp laws (otensor laws eb ex) c = c)
    (H : ocomp laws D (otensor laws ex A : R.OMap (bw ++ ([d] ++ bw)) (bw ++ [d])) =
      ocomp laws (ocomp laws (otensor laws A ex : R.OMap (([d] ++ bw) ++ bw) ([d] ++ bw))
          (otensor laws (oid laws [d]) c : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw))))
        (otensor laws D eb : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))) :
    ocomp laws D (otensor laws (oid laws bw) A : R.OMap (bw ++ ([d] ++ bw)) (bw ++ [d])) =
      ocomp laws (otensor laws A (oid laws bw) : R.OMap (([d] ++ bw) ++ bw) ([d] ++ bw))
        (ocomp laws (otensor laws (oid laws [d]) c : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor laws D (oid laws bw) : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))) := by
  -- the left side
  have hL1 : otensor laws ex A =
      ocomp laws (otensor laws ex (oid laws [d])) (otensor laws (oid laws bw) A) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws bw) (obimod_oid laws [d]), ocomp_oid_right,
      ocomp_oid_left laws A hA.1]
  have hL : ocomp laws D (otensor laws (oid laws bw) A) = ocomp laws D (otensor laws ex A) := by
    rw [hL1, ocomp_assoc, a1]
  -- the cross absorbs the projection of the passing word at its output
  have hcx : ocomp laws (otensor laws (oid laws bw) ex) c = c := by
    have k : ocomp laws (otensor laws (oid laws bw) ex) (otensor laws eb ex) = otensor laws eb ex := by
      rw [otensor_ocomp_obimod laws _ _ _ _ heb hex, ocomp_oid_left laws eb heb.1, hex2]
    calc ocomp laws (otensor laws (oid laws bw) ex) c
        = ocomp laws (otensor laws (oid laws bw) ex) (ocomp laws (otensor laws eb ex) c) := by rw [a4]
      _ = c := by rw [ocomp_assoc, k, a4]
  -- reassociating identities and projections beside the cross
  have e1 : (otensor laws (otensor laws (oid laws [d]) ex) eb : R.OMap (([d] ++ bw) ++ bw) (([d] ++ bw) ++ bw)) =
      (otensor laws (oid laws [d]) (otensor laws ex eb) : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw))) :=
    eq_of_heq ((heq_of_eq (otensor_assoc laws (oid laws [d]) ex eb)).trans (heq_ocast _ _ _))
  have e2 : (otensor laws (oid laws ([d] ++ bw)) ex : R.OMap (([d] ++ bw) ++ bw) (([d] ++ bw) ++ bw)) =
      (otensor laws (oid laws [d]) (otensor laws (oid laws bw) ex) :
        R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw))) := by
    rw [← otensor_oid_oid laws [d] bw]
    exact eq_of_heq ((heq_of_eq (otensor_assoc laws (oid laws [d]) (oid laws bw) ex)).trans (heq_ocast _ _ _))
  -- the right side
  have hRa : (otensor laws D eb : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)) =
      ocomp laws (otensor laws (otensor laws (oid laws [d]) ex) eb :
          R.OMap (([d] ++ bw) ++ bw) (([d] ++ bw) ++ bw))
        (otensor laws D (oid laws bw) : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hD heb, a2, ocomp_oid_right]
  have hRb : ocomp laws (otensor laws (oid laws [d]) c : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
      (otensor laws (otensor laws (oid laws [d]) ex) eb : R.OMap (([d] ++ bw) ++ bw) (([d] ++ bw) ++ bw)) =
        otensor laws (oid laws [d]) c := by
    rw [e1, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws [d]) hc, ocomp_oid_right, a3]
  have hRc0 : (otensor laws A ex : R.OMap (([d] ++ bw) ++ bw) ([d] ++ bw)) =
      ocomp laws (otensor laws A (oid laws bw) : R.OMap (([d] ++ bw) ++ bw) ([d] ++ bw))
        (otensor laws (oid laws ([d] ++ bw)) ex) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws bw), ocomp_oid_right,
      ocomp_oid_left laws ex hex.1]
  have hRc1 : ocomp laws (otensor laws (oid laws ([d] ++ bw)) ex : R.OMap (([d] ++ bw) ++ bw) (([d] ++ bw) ++ bw))
      (otensor laws (oid laws [d]) c : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw))) =
        otensor laws (oid laws [d]) c := by
    rw [e2, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws [d]) (obimod_otensor (obimod_oid laws bw) hex),
      ocomp_oid_right, hcx]
  rw [hL, H, hRa, hRc0]
  refine (congrArg (fun t => ocomp laws t (ocomp laws (otensor laws (otensor laws (oid laws [d]) ex) eb :
      R.OMap (([d] ++ bw) ++ bw) (([d] ++ bw) ++ bw)) (otensor laws D (oid laws bw) :
        R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))))
    ((ocomp_assoc laws _ _ _).symm.trans (congrArg (ocomp laws (otensor laws A (oid laws bw) :
      R.OMap (([d] ++ bw) ++ bw) ([d] ++ bw))) hRc1))).trans ?_
  refine (ocomp_assoc laws _ _ _).symm.trans (congrArg (ocomp laws (otensor laws A (oid laws bw) :
    R.OMap (([d] ++ bw) ++ bw) ([d] ++ bw))) ?_)
  exact (ocomp_assoc laws _ _ _).trans (congrArg (fun t => ocomp laws t (otensor laws D (oid laws bw) :
    R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))) hRb)

set_option hygiene false in
local notation "dv" => R.dual d

/-- **The mirror for a return**: a return `P` absorbing `e_x` on both sides, a cross absorbing `e_b ⊗ e_x` at its
input and `e_x ⊗ e_b` at its output, and the square `P (A ⊗ e_x) = (e_x ⊗ A) (c ⊗ 1) (e_b ⊗ P)` give the square
`P (A ⊗ 1) = (1 ⊗ A) (c ⊗ 1) (1 ⊗ P)` (the base identity `H` of `passDv_return_natural_of_orbit`). -/
theorem return_oid_of_absorb {d : Fin R.letters} (P : R.OMap ([dv] ++ bw) (bw ++ [dv]))
    (A : R.OMap (bw ++ [dv]) [dv]) (c : R.OMap (bw ++ bw) (bw ++ bw)) (ex eb : R.OMap bw bw)
    (hA : R.OBimod laws A) (hc : R.OBimod laws c) (hex : R.OBimod laws ex)
    (heb : R.OBimod laws eb) (hex2 : ocomp laws ex ex = ex)
    (a1 : ocomp laws P (otensor laws (oid laws [dv]) ex) = P)
    (a2 : ocomp laws (otensor laws ex (oid laws [dv])) P = P)
    (a3 : ocomp laws c (otensor laws eb ex) = c) (a4 : ocomp laws (otensor laws ex eb) c = c)
    (H : ocomp laws P (otensor laws A ex : R.OMap ((bw ++ [dv]) ++ bw) ([dv] ++ bw)) =
      ocomp laws (ocomp laws (otensor laws ex A : R.OMap (bw ++ (bw ++ [dv])) (bw ++ [dv]))
          (otensor laws c (oid laws [dv]) : R.OMap ((bw ++ bw) ++ [dv]) ((bw ++ bw) ++ [dv])))
        (otensor laws eb P : R.OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv])))) :
    ocomp laws P (otensor laws A (oid laws bw) : R.OMap ((bw ++ [dv]) ++ bw) ([dv] ++ bw)) =
      ocomp laws (otensor laws (oid laws bw) A : R.OMap (bw ++ (bw ++ [dv])) (bw ++ [dv]))
        (ocomp laws (otensor laws c (oid laws [dv]) : R.OMap ((bw ++ bw) ++ [dv]) ((bw ++ bw) ++ [dv]))
          (otensor laws (oid laws bw) P : R.OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv])))) := by
  have hL1 : otensor laws A ex =
      ocomp laws (otensor laws (oid laws [dv]) ex) (otensor laws A (oid laws bw)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hA hex, ocomp_oid_right, ocomp_oid_left laws A hA.1]
  have hL : ocomp laws P (otensor laws A (oid laws bw)) = ocomp laws P (otensor laws A ex) := by
    rw [hL1, ocomp_assoc, a1]
  have hcx : ocomp laws (otensor laws ex (oid laws bw)) c = c := by
    have k : ocomp laws (otensor laws ex (oid laws bw)) (otensor laws ex eb) = otensor laws ex eb := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hex (obimod_oid laws _), hex2, ocomp_oid_left laws eb heb.1]
    calc ocomp laws (otensor laws ex (oid laws bw)) c
        = ocomp laws (otensor laws ex (oid laws bw)) (ocomp laws (otensor laws ex eb) c) := by rw [a4]
      _ = c := by rw [ocomp_assoc, k, a4]
  have e1 : (otensor laws eb (otensor laws ex (oid laws [dv])) : R.OMap (bw ++ (bw ++ [dv])) (bw ++ (bw ++ [dv]))) =
      (otensor laws (otensor laws eb ex) (oid laws [dv]) : R.OMap ((bw ++ bw) ++ [dv]) ((bw ++ bw) ++ [dv])) :=
    eq_of_heq ((heq_ocast _ _ _).symm.trans (heq_of_eq (otensor_assoc laws eb ex (oid laws [dv])).symm))
  have e2 : (otensor laws ex (oid laws (bw ++ [dv])) : R.OMap (bw ++ (bw ++ [dv])) (bw ++ (bw ++ [dv]))) =
      (otensor laws (otensor laws ex (oid laws bw)) (oid laws [dv]) :
        R.OMap ((bw ++ bw) ++ [dv]) ((bw ++ bw) ++ [dv])) := by
    rw [← otensor_oid_oid laws bw [dv]]
    exact eq_of_heq ((heq_ocast _ _ _).symm.trans (heq_of_eq (otensor_assoc laws ex (oid laws bw) (oid laws [dv])).symm))
  have hRa : (otensor laws eb P : R.OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv]))) =
      ocomp laws (otensor laws eb (otensor laws ex (oid laws [dv])) :
          R.OMap (bw ++ (bw ++ [dv])) (bw ++ (bw ++ [dv])))
        (otensor laws (oid laws bw) P : R.OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv]))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws bw) (obimod_otensor hex (obimod_oid laws _)),
      ocomp_oid_right, a2]
  have hRb : ocomp laws (otensor laws c (oid laws [dv]) : R.OMap ((bw ++ bw) ++ [dv]) ((bw ++ bw) ++ [dv]))
      (otensor laws eb (otensor laws ex (oid laws [dv])) : R.OMap (bw ++ (bw ++ [dv])) (bw ++ (bw ++ [dv]))) =
        otensor laws c (oid laws [dv]) := by
    rw [e1, otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor heb hex) (obimod_oid laws [dv]), ocomp_oid_right, a3]
  have hRc0 : (otensor laws ex A : R.OMap (bw ++ (bw ++ [dv])) (bw ++ [dv])) =
      ocomp laws (otensor laws (oid laws bw) A : R.OMap (bw ++ (bw ++ [dv])) (bw ++ [dv]))
        (otensor laws ex (oid laws (bw ++ [dv]))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hex hA, ocomp_oid_left laws ex hex.1, ocomp_oid_right]
  have hRc1 : ocomp laws (otensor laws ex (oid laws (bw ++ [dv])) : R.OMap (bw ++ (bw ++ [dv])) (bw ++ (bw ++ [dv])))
      (otensor laws c (oid laws [dv]) : R.OMap ((bw ++ bw) ++ [dv]) ((bw ++ bw) ++ [dv])) =
        otensor laws c (oid laws [dv]) := by
    rw [e2, otensor_ocomp_obimod laws _ _ _ _ hc (obimod_oid laws [dv]), ocomp_oid_right, hcx]
  rw [hL, H, hRa, hRc0]
  refine (congrArg (fun t => ocomp laws t (ocomp laws (otensor laws eb (otensor laws ex (oid laws [dv])) :
      R.OMap (bw ++ (bw ++ [dv])) (bw ++ (bw ++ [dv]))) (otensor laws (oid laws bw) P :
        R.OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv])))))
    ((ocomp_assoc laws _ _ _).symm.trans (congrArg (ocomp laws (otensor laws (oid laws bw) A :
      R.OMap (bw ++ (bw ++ [dv])) (bw ++ [dv]))) hRc1))).trans ?_
  refine (ocomp_assoc laws _ _ _).symm.trans (congrArg (ocomp laws (otensor laws (oid laws bw) A :
    R.OMap (bw ++ (bw ++ [dv])) (bw ++ [dv]))) ?_)
  exact (ocomp_assoc laws _ _ _).trans (congrArg (fun t => ocomp laws t (otensor laws (oid laws bw) P :
    R.OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv])))) hRb)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
