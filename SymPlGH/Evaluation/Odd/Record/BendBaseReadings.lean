module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedBaseReadingsReturn
public import SymPlGH.Evaluation.Odd.Record.CouponsTransfer
public import SymPlGH.Evaluation.Odd.Record.Turned.Notation

/-!
# The readings of the base squares at the bent datum (Lemmas 15.17 and 15.23)

Lemmas 15.17 and 15.23.

The bent datum with the wire is the datum with the wire with other coupons, and the opened maps, their composites,
tensor products, identities, adjoints and the actions of the middle pair are those of the datum with the wire. So the
hypotheses of the readings of the base squares (the passage and return laws, the braid laws, the product flips),
stated with the opened maps of the datum with the wire, hold at the bent datum, each checked on the abstract datum
with other coupons, and the readings hold in the words of the bent datum:

* `ResolvedChargedData.bend_natural_reading_of_oid`, `bend_return_reading_of_oid`: the passage and return laws;
* `ResolvedChargedData.bend_braid_reading_of_oid`, `bend_braidR_reading_of_oid`: the braid laws;
* `ResolvedChargedData.bend_mulFlip_reading_of_oid`, `bend_mulFlipR_reading_of_oid`: the product flips.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

open SymPlGH.Evaluation.Odd.Chains

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (n : ℕ)
  (cin cout : Fin n → List (Fin R.letters))
  (cp : ∀ k, Matrix (WordIdx R.letterDim (cout k)) (WordIdx R.letterDim (cin k)) L.K) {d : Fin R.letters}
  (hdd : R.dual (R.dual d) = d)

set_option hygiene false in
local notation "lw" => withCoupons_laws R n cin cout cp laws

open scoped Notation.bw

/-- The hypothesis `H` of the passage law of a passage through `d` with other coupons. -/
theorem natural_reading_of_oid_H_withCoupons {D : R.OMap (bw ++ [d]) ([d] ++ bw)} {F : R.OMap bw [R.dual d, d]}
    {c : R.OMap (bw ++ bw) (bw ++ bw)}
    (H : ocomp laws D (otensor laws (oid laws bw)
        (ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) F)) :
          R.OMap (bw ++ ([d] ++ bw)) (bw ++ [d])) =
      ocomp laws (otensor laws (ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) F))
          (oid laws bw) : R.OMap (([d] ++ bw) ++ bw) ([d] ++ bw))
        (ocomp laws (otensor laws (oid laws [d]) c : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor laws D (oid laws bw) : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)))) :
    ocomp (lw) D (otensor (lw) (oid (lw) bw)
        (ocomp (lw) (rightActD (lw) d hdd) (otensor (lw) (oid (lw) [d]) F)) :
          R.OMap (bw ++ ([d] ++ bw)) (bw ++ [d])) =
      ocomp (lw) (otensor (lw) (ocomp (lw) (rightActD (lw) d hdd) (otensor (lw) (oid (lw) [d]) F))
          (oid (lw) bw) : R.OMap (([d] ++ bw) ++ bw) ([d] ++ bw))
        (ocomp (lw) (otensor (lw) (oid (lw) [d]) c : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor (lw) D (oid (lw) bw) : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))) :=
  H

/-- The hypothesis `H` of the return law of a return over `dᵛ` with other coupons. -/
theorem return_reading_of_oid_H_withCoupons {D : R.OMap (bw ++ [R.dual d]) ([R.dual d] ++ bw)}
    {F : R.OMap bw [R.dual d, d]} {c : R.OMap (bw ++ bw) (bw ++ bw)}
    (H : ocomp laws (oadj laws D) (otensor laws
        (ocomp laws (leftActDv laws d hdd) (otensor laws F (oid laws [R.dual d]))) (oid laws bw) :
          R.OMap ((bw ++ [R.dual d]) ++ bw) ([R.dual d] ++ bw)) =
      ocomp laws (otensor laws (oid laws bw)
          (ocomp laws (leftActDv laws d hdd) (otensor laws F (oid laws [R.dual d]))) :
            R.OMap (bw ++ (bw ++ [R.dual d])) (bw ++ [R.dual d]))
        (ocomp laws
          (otensor laws c (oid laws [R.dual d]) : R.OMap ((bw ++ bw) ++ [R.dual d]) ((bw ++ bw) ++ [R.dual d]))
          (otensor laws (oid laws bw) (oadj laws D) :
            R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d]))))) :
    ocomp (lw) (oadj (lw) D) (otensor (lw)
        (ocomp (lw) (leftActDv (lw) d hdd) (otensor (lw) F (oid (lw) [R.dual d]))) (oid (lw) bw) :
          R.OMap ((bw ++ [R.dual d]) ++ bw) ([R.dual d] ++ bw)) =
      ocomp (lw) (otensor (lw) (oid (lw) bw)
          (ocomp (lw) (leftActDv (lw) d hdd) (otensor (lw) F (oid (lw) [R.dual d]))) :
            R.OMap (bw ++ (bw ++ [R.dual d])) (bw ++ [R.dual d]))
        (ocomp (lw)
          (otensor (lw) c (oid (lw) [R.dual d]) : R.OMap ((bw ++ bw) ++ [R.dual d]) ((bw ++ bw) ++ [R.dual d]))
          (otensor (lw) (oid (lw) bw) (oadj (lw) D) :
            R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d])))) :=
  H

/-- The hypothesis `a₂` of the braid law of two passages through `d` with other coupons. -/
theorem braid_reading_of_oid_a₂_withCoupons {D₂ : R.OMap (bw ++ [d]) ([d] ++ bw)} {E₂ : R.OMap bw bw}
    (a₂ : ocomp laws D₂ (otensor laws E₂ (oid laws [d])) = D₂) :
    ocomp (lw) D₂ (otensor (lw) E₂ (oid (lw) [d])) = D₂ :=
  a₂

/-- The hypothesis `b₂` of the braid law of two passages through `d` with other coupons. -/
theorem braid_reading_of_oid_b₂_withCoupons {D₂ : R.OMap (bw ++ [d]) ([d] ++ bw)} {E₂ : R.OMap bw bw}
    (b₂ : ocomp laws (otensor laws (oid laws [d]) E₂) D₂ = D₂) :
    ocomp (lw) (otensor (lw) (oid (lw) [d]) E₂) D₂ = D₂ :=
  b₂

/-- The hypothesis `i₁` of the braid law of two passages through `d` with other coupons. -/
theorem braid_reading_of_oid_i₁_withCoupons {E₁ : R.OMap bw bw} (i₁ : ocomp laws E₁ E₁ = E₁) :
    ocomp (lw) E₁ E₁ = E₁ :=
  i₁

/-- The hypothesis `kin` of the braid law of two passages through `d` with other coupons. -/
theorem braid_reading_of_oid_kin_withCoupons {k : R.OMap (bw ++ bw) (bw ++ bw)} {E₁ E₂ : R.OMap bw bw}
    (kin : ocomp laws k (otensor laws E₂ E₁) = k) :
    ocomp (lw) k (otensor (lw) E₂ E₁) = k :=
  kin

/-- The hypothesis `kout` of the braid law of two passages through `d` with other coupons. -/
theorem braid_reading_of_oid_kout_withCoupons {k : R.OMap (bw ++ bw) (bw ++ bw)} {E₁ E₂ : R.OMap bw bw}
    (kout : ocomp laws (otensor laws E₁ E₂) k = k) :
    ocomp (lw) (otensor (lw) E₁ E₂) k = k :=
  kout

/-- The hypothesis `H` of the braid law of two passages through `d` with other coupons. -/
theorem braid_reading_of_oid_H_withCoupons {D₁ D₂ : R.OMap (bw ++ [d]) ([d] ++ bw)} {k : R.OMap (bw ++ bw) (bw ++ bw)}
    {E₁ E₂ : R.OMap bw bw}
    (H : ocomp laws
        (ocomp laws (otensor laws (oid laws [d]) k : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor laws D₂ E₁ : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)))
        (otensor laws E₂ D₁ : R.OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))) =
      ocomp laws
        (ocomp laws (otensor laws D₁ E₂ : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))
          (otensor laws E₁ D₂ : R.OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))))
        (otensor laws k (oid laws [d]) : R.OMap ((bw ++ bw) ++ [d]) ((bw ++ bw) ++ [d]))) :
    ocomp (lw)
        (ocomp (lw) (otensor (lw) (oid (lw) [d]) k : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor (lw) D₂ E₁ : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)))
        (otensor (lw) E₂ D₁ : R.OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))) =
      ocomp (lw)
        (ocomp (lw) (otensor (lw) D₁ E₂ : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))
          (otensor (lw) E₁ D₂ : R.OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))))
        (otensor (lw) k (oid (lw) [d]) : R.OMap ((bw ++ bw) ++ [d]) ((bw ++ bw) ++ [d])) :=
  H

/-- The hypothesis `a` of the product flip of a passage through `d` with other coupons. -/
theorem mulFlip_reading_of_oid_a_withCoupons {D : R.OMap (bw ++ [d]) ([d] ++ bw)} {E : R.OMap bw bw}
    (a : ocomp laws D (otensor laws E (oid laws [d])) = D) :
    ocomp (lw) D (otensor (lw) E (oid (lw) [d])) = D :=
  a

/-- The hypothesis `b` of the product flip of a passage through `d` with other coupons. -/
theorem mulFlip_reading_of_oid_b_withCoupons {D : R.OMap (bw ++ [d]) ([d] ++ bw)} {E : R.OMap bw bw}
    (b : ocomp laws (otensor laws (oid laws [d]) E) D = D) :
    ocomp (lw) (otensor (lw) (oid (lw) [d]) E) D = D :=
  b

/-- The hypothesis `H` of the product flip of a passage through `d` with other coupons. -/
theorem mulFlip_reading_of_oid_H_withCoupons {D : R.OMap (bw ++ [d]) ([d] ++ bw)} {M : R.OMap (bw ++ bw) bw}
    {E : R.OMap bw bw}
    (H : ocomp laws D (otensor laws M (oid laws [d]) : R.OMap ((bw ++ bw) ++ [d]) (bw ++ [d])) =
      ocomp laws (otensor laws (oid laws [d]) M : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ bw))
        (ocomp laws (otensor laws D E : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))
          (otensor laws E D : R.OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))))) :
    ocomp (lw) D (otensor (lw) M (oid (lw) [d]) : R.OMap ((bw ++ bw) ++ [d]) (bw ++ [d])) =
      ocomp (lw) (otensor (lw) (oid (lw) [d]) M : R.OMap ([d] ++ (bw ++ bw)) ([d] ++ bw))
        (ocomp (lw) (otensor (lw) D E : R.OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))
          (otensor (lw) E D : R.OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw)))) :=
  H

/-- The hypothesis `a` of the product flip of a return over `dᵛ` with other coupons. -/
theorem mulFlipR_reading_of_oid_a_withCoupons {V : R.OMap ([R.dual d] ++ bw) (bw ++ [R.dual d])} {E : R.OMap bw bw}
    (a : ocomp laws V (otensor laws (oid laws [R.dual d]) E) = V) :
    ocomp (lw) V (otensor (lw) (oid (lw) [R.dual d]) E) = V :=
  a

/-- The hypothesis `b` of the product flip of a return over `dᵛ` with other coupons. -/
theorem mulFlipR_reading_of_oid_b_withCoupons {V : R.OMap ([R.dual d] ++ bw) (bw ++ [R.dual d])} {E : R.OMap bw bw}
    (b : ocomp laws (otensor laws E (oid laws [R.dual d])) V = V) :
    ocomp (lw) (otensor (lw) E (oid (lw) [R.dual d])) V = V :=
  b

/-- The hypothesis `H` of the product flip of a return over `dᵛ` with other coupons. -/
theorem mulFlipR_reading_of_oid_H_withCoupons {V : R.OMap ([R.dual d] ++ bw) (bw ++ [R.dual d])}
    {M : R.OMap (bw ++ bw) bw} {E : R.OMap bw bw}
    (H : ocomp laws V (otensor laws (oid laws [R.dual d]) M : R.OMap ([R.dual d] ++ (bw ++ bw)) ([R.dual d] ++ bw)) =
      ocomp laws
        (ocomp laws (otensor laws M (oid laws [R.dual d]) : R.OMap ((bw ++ bw) ++ [R.dual d]) (bw ++ [R.dual d]))
          (otensor laws E V : R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d]))))
        (otensor laws V E : R.OMap (([R.dual d] ++ bw) ++ bw) ((bw ++ [R.dual d]) ++ bw))) :
    ocomp (lw) V (otensor (lw) (oid (lw) [R.dual d]) M : R.OMap ([R.dual d] ++ (bw ++ bw)) ([R.dual d] ++ bw)) =
      ocomp (lw)
        (ocomp (lw) (otensor (lw) M (oid (lw) [R.dual d]) : R.OMap ((bw ++ bw) ++ [R.dual d]) (bw ++ [R.dual d]))
          (otensor (lw) E V : R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d]))))
        (otensor (lw) V E : R.OMap (([R.dual d] ++ bw) ++ bw) ((bw ++ [R.dual d]) ++ bw)) :=
  H

/-- The hypothesis `a₁` of the braid law of two returns over `dᵛ` with other coupons. -/
theorem braidR_reading_of_oid_a₁_withCoupons {V₁ : R.OMap ([R.dual d] ++ bw) (bw ++ [R.dual d])} {E₁ : R.OMap bw bw}
    (a₁ : ocomp laws V₁ (otensor laws (oid laws [R.dual d]) E₁) = V₁) :
    ocomp (lw) V₁ (otensor (lw) (oid (lw) [R.dual d]) E₁) = V₁ :=
  a₁

/-- The hypothesis `b₁` of the braid law of two returns over `dᵛ` with other coupons. -/
theorem braidR_reading_of_oid_b₁_withCoupons {V₁ : R.OMap ([R.dual d] ++ bw) (bw ++ [R.dual d])} {E₁ : R.OMap bw bw}
    (b₁ : ocomp laws (otensor laws E₁ (oid laws [R.dual d])) V₁ = V₁) :
    ocomp (lw) (otensor (lw) E₁ (oid (lw) [R.dual d])) V₁ = V₁ :=
  b₁

/-- The hypothesis `a₂` of the braid law of two returns over `dᵛ` with other coupons. -/
theorem braidR_reading_of_oid_a₂_withCoupons {V₂ : R.OMap ([R.dual d] ++ bw) (bw ++ [R.dual d])} {E₂ : R.OMap bw bw}
    (a₂ : ocomp laws V₂ (otensor laws (oid laws [R.dual d]) E₂) = V₂) :
    ocomp (lw) V₂ (otensor (lw) (oid (lw) [R.dual d]) E₂) = V₂ :=
  a₂

/-- The hypothesis `b₂` of the braid law of two returns over `dᵛ` with other coupons. -/
theorem braidR_reading_of_oid_b₂_withCoupons {V₂ : R.OMap ([R.dual d] ++ bw) (bw ++ [R.dual d])} {E₂ : R.OMap bw bw}
    (b₂ : ocomp laws (otensor laws E₂ (oid laws [R.dual d])) V₂ = V₂) :
    ocomp (lw) (otensor (lw) E₂ (oid (lw) [R.dual d])) V₂ = V₂ :=
  b₂

/-- The hypothesis `H` of the braid law of two returns over `dᵛ` with other coupons. -/
theorem braidR_reading_of_oid_H_withCoupons {V₁ V₂ : R.OMap ([R.dual d] ++ bw) (bw ++ [R.dual d])}
    {σ : R.OMap (bw ++ bw) (bw ++ bw)} {E₁ E₂ : R.OMap bw bw}
    (H : ocomp laws
        (ocomp laws (otensor laws E₁ V₂ : R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d])))
          (otensor laws V₁ E₂ : R.OMap (([R.dual d] ++ bw) ++ bw) ((bw ++ [R.dual d]) ++ bw)))
        (otensor laws (oid laws [R.dual d]) σ :
          R.OMap ([R.dual d] ++ (bw ++ bw)) ([R.dual d] ++ (bw ++ bw))) =
      ocomp laws
        (ocomp laws (otensor laws σ (oid laws [R.dual d]) :
            R.OMap ((bw ++ bw) ++ [R.dual d]) ((bw ++ bw) ++ [R.dual d]))
          (otensor laws E₂ V₁ : R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d]))))
        (otensor laws V₂ E₁ : R.OMap (([R.dual d] ++ bw) ++ bw) ((bw ++ [R.dual d]) ++ bw))) :
    ocomp (lw)
        (ocomp (lw) (otensor (lw) E₁ V₂ : R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d])))
          (otensor (lw) V₁ E₂ : R.OMap (([R.dual d] ++ bw) ++ bw) ((bw ++ [R.dual d]) ++ bw)))
        (otensor (lw) (oid (lw) [R.dual d]) σ :
          R.OMap ([R.dual d] ++ (bw ++ bw)) ([R.dual d] ++ (bw ++ bw))) =
      ocomp (lw)
        (ocomp (lw) (otensor (lw) σ (oid (lw) [R.dual d]) :
            R.OMap ((bw ++ bw) ++ [R.dual d]) ((bw ++ bw) ++ [R.dual d]))
          (otensor (lw) E₂ V₁ : R.OMap (bw ++ ([R.dual d] ++ bw)) (bw ++ (bw ++ [R.dual d]))))
        (otensor (lw) V₂ E₁ : R.OMap (([R.dual d] ++ bw) ++ bw) ((bw ++ [R.dual d]) ++ bw)) :=
  H

end RecordDatum

namespace RecordDatum

section Bend

variable {L : ExactFieldPresentation} {R : RecordDatum L} (hdual : ∀ a, R.dual (R.dual a) = a) (W : R.WireLetters)
  (laws : (R.adjoinWire W).Laws) (lb : ((R.bendDatum hdual).adjoinWire (W.toBend hdual)).Laws)
  {d : Fin (R.adjoinWire W).letters} (hdd : (R.adjoinWire W).dual ((R.adjoinWire W).dual d) = d)

set_option hygiene false in
local notation "Rw1" => R.adjoinWire W

set_option hygiene false in
local notation "Rb1" => (R.bendDatum hdual).adjoinWire (W.toBend hdual)

set_option hygiene false in
local notation "dv1" => (Rw1).dual d

set_option hygiene false in
local notation "bw1" => [d, dv1, d, dv1]

end Bend

end RecordDatum

namespace ResolvedChargedData

open SymPlGH.Evaluation.Odd.Chains RecordDatum

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {Dq : FramedProductData Pr Rp} {pd : ℕ}
  [NeZero pd] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {kq : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) kq} {Lt : ResolvedLetters Fr (2 * pd) (fun _ => qP)}
  {letterSort : Fin (2 * pd) → σ}
  {lrd : (a : Fin (2 * pd)) → Fin (slots (letterSort a)) → Matrix (Fin kq × Fin qP) (Fin kq × Fin qP) ℂ}
  (Xr : ResolvedChargedData Dq pd Fr Lt letterSort lrd) (Er : Xr.ExtendedReaders) (s : Bool)
  {d : Fin (Xr.adjoinWireDatum Er s).letters}
  (hdd : (Xr.adjoinWireDatum Er s).dual ((Xr.adjoinWireDatum Er s).dual d) = d)

set_option hygiene false in
local notation "Ra" => Xr.adjoinWireDatum Er s

set_option hygiene false in
local notation "la" => Xr.adjoinWireDatum_laws Er s

set_option hygiene false in
local notation "Rbd" => Xr.bendWireDatum Er s

set_option hygiene false in
local notation "lb" => Xr.bendWireDatum_laws Er s

set_option hygiene false in
local notation "dv" => (Ra).dual d

set_option hygiene false in
local notation "bw" => [d, dv, d, dv]

set_option hygiene false in
local notation "BWb" => (⟨[d, dv, d, dv]⟩ : WordCat (lb))

set_option hygiene false in
local notation "Pdb" => (⟨[d]⟩ : WordCat (lb))

set_option hygiene false in
local notation "Pvb" => (⟨[dv]⟩ : WordCat (lb))

/-- The hypothesis `H` of the passage law of a passage through `d`, at the bent datum. -/
theorem bend_natural_reading_of_oid_H {D : (Ra).OMap (bw ++ [d]) ([d] ++ bw)} {F : (Ra).OMap bw [dv, d]}
    {c : (Ra).OMap (bw ++ bw) (bw ++ bw)}
    (H : ocomp (la) D (otensor (la) (oid (la) bw)
        (ocomp (la) (rightActD (la) d hdd) (otensor (la) (oid (la) [d]) F)) :
          (Ra).OMap (bw ++ ([d] ++ bw)) (bw ++ [d])) =
      ocomp (la) (otensor (la) (ocomp (la) (rightActD (la) d hdd) (otensor (la) (oid (la) [d]) F))
          (oid (la) bw) : (Ra).OMap (([d] ++ bw) ++ bw) ([d] ++ bw))
        (ocomp (la) (otensor (la) (oid (la) [d]) c : (Ra).OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor (la) D (oid (la) bw) : (Ra).OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)))) :
    ocomp (lb) D (otensor (lb) (oid (lb) bw)
        (ocomp (lb) (rightActD (lb) d hdd) (otensor (lb) (oid (lb) [d]) F)) :
          (Ra).OMap (bw ++ ([d] ++ bw)) (bw ++ [d])) =
      ocomp (lb) (otensor (lb) (ocomp (lb) (rightActD (lb) d hdd) (otensor (lb) (oid (lb) [d]) F))
          (oid (lb) bw) : (Ra).OMap (([d] ++ bw) ++ bw) ([d] ++ bw))
        (ocomp (lb) (otensor (lb) (oid (lb) [d]) c : (Ra).OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor (lb) D (oid (lb) bw) : (Ra).OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))) :=
  natural_reading_of_oid_H_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon hdd H

/-- The hypothesis `H` of the return law of a return over `dᵛ`, at the bent datum. -/
theorem bend_return_reading_of_oid_H {D : (Ra).OMap (bw ++ [dv]) ([dv] ++ bw)} {F : (Ra).OMap bw [dv, d]}
    {c : (Ra).OMap (bw ++ bw) (bw ++ bw)}
    (H : ocomp (la) (oadj (la) D) (otensor (la)
        (ocomp (la) (leftActDv (la) d hdd) (otensor (la) F (oid (la) [dv]))) (oid (la) bw) :
          (Ra).OMap ((bw ++ [dv]) ++ bw) ([dv] ++ bw)) =
      ocomp (la) (otensor (la) (oid (la) bw)
          (ocomp (la) (leftActDv (la) d hdd) (otensor (la) F (oid (la) [dv]))) :
            (Ra).OMap (bw ++ (bw ++ [dv])) (bw ++ [dv]))
        (ocomp (la)
          (otensor (la) c (oid (la) [dv]) : (Ra).OMap ((bw ++ bw) ++ [dv]) ((bw ++ bw) ++ [dv]))
          (otensor (la) (oid (la) bw) (oadj (la) D) :
            (Ra).OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv]))))) :
    ocomp (lb) (oadj (lb) D) (otensor (lb)
        (ocomp (lb) (leftActDv (lb) d hdd) (otensor (lb) F (oid (lb) [dv]))) (oid (lb) bw) :
          (Ra).OMap ((bw ++ [dv]) ++ bw) ([dv] ++ bw)) =
      ocomp (lb) (otensor (lb) (oid (lb) bw)
          (ocomp (lb) (leftActDv (lb) d hdd) (otensor (lb) F (oid (lb) [dv]))) :
            (Ra).OMap (bw ++ (bw ++ [dv])) (bw ++ [dv]))
        (ocomp (lb)
          (otensor (lb) c (oid (lb) [dv]) : (Ra).OMap ((bw ++ bw) ++ [dv]) ((bw ++ bw) ++ [dv]))
          (otensor (lb) (oid (lb) bw) (oadj (lb) D) :
            (Ra).OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv])))) :=
  return_reading_of_oid_H_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon hdd H

/-- The hypothesis `a₂` of the braid law of two passages through `d`, at the bent datum. -/
theorem bend_braid_reading_of_oid_a₂ {D₂ : (Ra).OMap (bw ++ [d]) ([d] ++ bw)} {E₂ : (Ra).OMap bw bw}
    (a₂ : ocomp (la) D₂ (otensor (la) E₂ (oid (la) [d])) = D₂) :
    ocomp (lb) D₂ (otensor (lb) E₂ (oid (lb) [d])) = D₂ :=
  braid_reading_of_oid_a₂_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon a₂

/-- The hypothesis `b₂` of the braid law of two passages through `d`, at the bent datum. -/
theorem bend_braid_reading_of_oid_b₂ {D₂ : (Ra).OMap (bw ++ [d]) ([d] ++ bw)} {E₂ : (Ra).OMap bw bw}
    (b₂ : ocomp (la) (otensor (la) (oid (la) [d]) E₂) D₂ = D₂) :
    ocomp (lb) (otensor (lb) (oid (lb) [d]) E₂) D₂ = D₂ :=
  braid_reading_of_oid_b₂_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon b₂

/-- The hypothesis `i₁` of the braid law of two passages through `d`, at the bent datum. -/
theorem bend_braid_reading_of_oid_i₁ {E₁ : (Ra).OMap bw bw} (i₁ : ocomp (la) E₁ E₁ = E₁) :
    ocomp (lb) E₁ E₁ = E₁ :=
  braid_reading_of_oid_i₁_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon i₁

/-- The hypothesis `kin` of the braid law of two passages through `d`, at the bent datum. -/
theorem bend_braid_reading_of_oid_kin {k : (Ra).OMap (bw ++ bw) (bw ++ bw)} {E₁ E₂ : (Ra).OMap bw bw}
    (kin : ocomp (la) k (otensor (la) E₂ E₁) = k) :
    ocomp (lb) k (otensor (lb) E₂ E₁) = k :=
  braid_reading_of_oid_kin_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon kin

/-- The hypothesis `kout` of the braid law of two passages through `d`, at the bent datum. -/
theorem bend_braid_reading_of_oid_kout {k : (Ra).OMap (bw ++ bw) (bw ++ bw)} {E₁ E₂ : (Ra).OMap bw bw}
    (kout : ocomp (la) (otensor (la) E₁ E₂) k = k) :
    ocomp (lb) (otensor (lb) E₁ E₂) k = k :=
  braid_reading_of_oid_kout_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon kout

/-- The hypothesis `H` of the braid law of two passages through `d`, at the bent datum. -/
theorem bend_braid_reading_of_oid_H {D₁ D₂ : (Ra).OMap (bw ++ [d]) ([d] ++ bw)} {k : (Ra).OMap (bw ++ bw) (bw ++ bw)}
    {E₁ E₂ : (Ra).OMap bw bw}
    (H : ocomp (la)
        (ocomp (la) (otensor (la) (oid (la) [d]) k : (Ra).OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor (la) D₂ E₁ : (Ra).OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)))
        (otensor (la) E₂ D₁ : (Ra).OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))) =
      ocomp (la)
        (ocomp (la) (otensor (la) D₁ E₂ : (Ra).OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))
          (otensor (la) E₁ D₂ : (Ra).OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))))
        (otensor (la) k (oid (la) [d]) : (Ra).OMap ((bw ++ bw) ++ [d]) ((bw ++ bw) ++ [d]))) :
    ocomp (lb)
        (ocomp (lb) (otensor (lb) (oid (lb) [d]) k : (Ra).OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor (lb) D₂ E₁ : (Ra).OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)))
        (otensor (lb) E₂ D₁ : (Ra).OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))) =
      ocomp (lb)
        (ocomp (lb) (otensor (lb) D₁ E₂ : (Ra).OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))
          (otensor (lb) E₁ D₂ : (Ra).OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))))
        (otensor (lb) k (oid (lb) [d]) : (Ra).OMap ((bw ++ bw) ++ [d]) ((bw ++ bw) ++ [d])) :=
  braid_reading_of_oid_H_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon H

/-- The hypothesis `a` of the product flip of a passage through `d`, at the bent datum. -/
theorem bend_mulFlip_reading_of_oid_a {D : (Ra).OMap (bw ++ [d]) ([d] ++ bw)} {E : (Ra).OMap bw bw}
    (a : ocomp (la) D (otensor (la) E (oid (la) [d])) = D) :
    ocomp (lb) D (otensor (lb) E (oid (lb) [d])) = D :=
  mulFlip_reading_of_oid_a_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon a

/-- The hypothesis `b` of the product flip of a passage through `d`, at the bent datum. -/
theorem bend_mulFlip_reading_of_oid_b {D : (Ra).OMap (bw ++ [d]) ([d] ++ bw)} {E : (Ra).OMap bw bw}
    (b : ocomp (la) (otensor (la) (oid (la) [d]) E) D = D) :
    ocomp (lb) (otensor (lb) (oid (lb) [d]) E) D = D :=
  mulFlip_reading_of_oid_b_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon b

/-- The hypothesis `H` of the product flip of a passage through `d`, at the bent datum. -/
theorem bend_mulFlip_reading_of_oid_H {D : (Ra).OMap (bw ++ [d]) ([d] ++ bw)} {M : (Ra).OMap (bw ++ bw) bw}
    {E : (Ra).OMap bw bw}
    (H : ocomp (la) D (otensor (la) M (oid (la) [d]) : (Ra).OMap ((bw ++ bw) ++ [d]) (bw ++ [d])) =
      ocomp (la) (otensor (la) (oid (la) [d]) M : (Ra).OMap ([d] ++ (bw ++ bw)) ([d] ++ bw))
        (ocomp (la) (otensor (la) D E : (Ra).OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))
          (otensor (la) E D : (Ra).OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))))) :
    ocomp (lb) D (otensor (lb) M (oid (lb) [d]) : (Ra).OMap ((bw ++ bw) ++ [d]) (bw ++ [d])) =
      ocomp (lb) (otensor (lb) (oid (lb) [d]) M : (Ra).OMap ([d] ++ (bw ++ bw)) ([d] ++ bw))
        (ocomp (lb) (otensor (lb) D E : (Ra).OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))
          (otensor (lb) E D : (Ra).OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw)))) :=
  mulFlip_reading_of_oid_H_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon H

/-- The hypothesis `a` of the product flip of a return over `dᵛ`, at the bent datum. -/
theorem bend_mulFlipR_reading_of_oid_a {V : (Ra).OMap ([dv] ++ bw) (bw ++ [dv])} {E : (Ra).OMap bw bw}
    (a : ocomp (la) V (otensor (la) (oid (la) [dv]) E) = V) :
    ocomp (lb) V (otensor (lb) (oid (lb) [dv]) E) = V :=
  mulFlipR_reading_of_oid_a_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon a

/-- The hypothesis `b` of the product flip of a return over `dᵛ`, at the bent datum. -/
theorem bend_mulFlipR_reading_of_oid_b {V : (Ra).OMap ([dv] ++ bw) (bw ++ [dv])} {E : (Ra).OMap bw bw}
    (b : ocomp (la) (otensor (la) E (oid (la) [dv])) V = V) :
    ocomp (lb) (otensor (lb) E (oid (lb) [dv])) V = V :=
  mulFlipR_reading_of_oid_b_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon b

/-- The hypothesis `H` of the product flip of a return over `dᵛ`, at the bent datum. -/
theorem bend_mulFlipR_reading_of_oid_H {V : (Ra).OMap ([dv] ++ bw) (bw ++ [dv])} {M : (Ra).OMap (bw ++ bw) bw}
    {E : (Ra).OMap bw bw}
    (H : ocomp (la) V (otensor (la) (oid (la) [dv]) M : (Ra).OMap ([dv] ++ (bw ++ bw)) ([dv] ++ bw)) =
      ocomp (la)
        (ocomp (la) (otensor (la) M (oid (la) [dv]) : (Ra).OMap ((bw ++ bw) ++ [dv]) (bw ++ [dv]))
          (otensor (la) E V : (Ra).OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv]))))
        (otensor (la) V E : (Ra).OMap (([dv] ++ bw) ++ bw) ((bw ++ [dv]) ++ bw))) :
    ocomp (lb) V (otensor (lb) (oid (lb) [dv]) M : (Ra).OMap ([dv] ++ (bw ++ bw)) ([dv] ++ bw)) =
      ocomp (lb)
        (ocomp (lb) (otensor (lb) M (oid (lb) [dv]) : (Ra).OMap ((bw ++ bw) ++ [dv]) (bw ++ [dv]))
          (otensor (lb) E V : (Ra).OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv]))))
        (otensor (lb) V E : (Ra).OMap (([dv] ++ bw) ++ bw) ((bw ++ [dv]) ++ bw)) :=
  mulFlipR_reading_of_oid_H_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon H

/-- The hypothesis `a₁` of the braid law of two returns over `dᵛ`, at the bent datum. -/
theorem bend_braidR_reading_of_oid_a₁ {V₁ : (Ra).OMap ([dv] ++ bw) (bw ++ [dv])} {E₁ : (Ra).OMap bw bw}
    (a₁ : ocomp (la) V₁ (otensor (la) (oid (la) [dv]) E₁) = V₁) :
    ocomp (lb) V₁ (otensor (lb) (oid (lb) [dv]) E₁) = V₁ :=
  braidR_reading_of_oid_a₁_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon a₁

/-- The hypothesis `b₁` of the braid law of two returns over `dᵛ`, at the bent datum. -/
theorem bend_braidR_reading_of_oid_b₁ {V₁ : (Ra).OMap ([dv] ++ bw) (bw ++ [dv])} {E₁ : (Ra).OMap bw bw}
    (b₁ : ocomp (la) (otensor (la) E₁ (oid (la) [dv])) V₁ = V₁) :
    ocomp (lb) (otensor (lb) E₁ (oid (lb) [dv])) V₁ = V₁ :=
  braidR_reading_of_oid_b₁_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon b₁

/-- The hypothesis `a₂` of the braid law of two returns over `dᵛ`, at the bent datum. -/
theorem bend_braidR_reading_of_oid_a₂ {V₂ : (Ra).OMap ([dv] ++ bw) (bw ++ [dv])} {E₂ : (Ra).OMap bw bw}
    (a₂ : ocomp (la) V₂ (otensor (la) (oid (la) [dv]) E₂) = V₂) :
    ocomp (lb) V₂ (otensor (lb) (oid (lb) [dv]) E₂) = V₂ :=
  braidR_reading_of_oid_a₂_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon a₂

/-- The hypothesis `b₂` of the braid law of two returns over `dᵛ`, at the bent datum. -/
theorem bend_braidR_reading_of_oid_b₂ {V₂ : (Ra).OMap ([dv] ++ bw) (bw ++ [dv])} {E₂ : (Ra).OMap bw bw}
    (b₂ : ocomp (la) (otensor (la) E₂ (oid (la) [dv])) V₂ = V₂) :
    ocomp (lb) (otensor (lb) E₂ (oid (lb) [dv])) V₂ = V₂ :=
  braidR_reading_of_oid_b₂_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon b₂

/-- The hypothesis `H` of the braid law of two returns over `dᵛ`, at the bent datum. -/
theorem bend_braidR_reading_of_oid_H {V₁ V₂ : (Ra).OMap ([dv] ++ bw) (bw ++ [dv])} {σ : (Ra).OMap (bw ++ bw) (bw ++ bw)}
    {E₁ E₂ : (Ra).OMap bw bw}
    (H : ocomp (la)
        (ocomp (la) (otensor (la) E₁ V₂ : (Ra).OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv])))
          (otensor (la) V₁ E₂ : (Ra).OMap (([dv] ++ bw) ++ bw) ((bw ++ [dv]) ++ bw)))
        (otensor (la) (oid (la) [dv]) σ :
          (Ra).OMap ([dv] ++ (bw ++ bw)) ([dv] ++ (bw ++ bw))) =
      ocomp (la)
        (ocomp (la) (otensor (la) σ (oid (la) [dv]) :
            (Ra).OMap ((bw ++ bw) ++ [dv]) ((bw ++ bw) ++ [dv]))
          (otensor (la) E₂ V₁ : (Ra).OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv]))))
        (otensor (la) V₂ E₁ : (Ra).OMap (([dv] ++ bw) ++ bw) ((bw ++ [dv]) ++ bw))) :
    ocomp (lb)
        (ocomp (lb) (otensor (lb) E₁ V₂ : (Ra).OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv])))
          (otensor (lb) V₁ E₂ : (Ra).OMap (([dv] ++ bw) ++ bw) ((bw ++ [dv]) ++ bw)))
        (otensor (lb) (oid (lb) [dv]) σ :
          (Ra).OMap ([dv] ++ (bw ++ bw)) ([dv] ++ (bw ++ bw))) =
      ocomp (lb)
        (ocomp (lb) (otensor (lb) σ (oid (lb) [dv]) :
            (Ra).OMap ((bw ++ bw) ++ [dv]) ((bw ++ bw) ++ [dv]))
          (otensor (lb) E₂ V₁ : (Ra).OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv]))))
        (otensor (lb) V₂ E₁ : (Ra).OMap (([dv] ++ bw) ++ bw) ((bw ++ [dv]) ++ bw)) :=
  braidR_reading_of_oid_H_withCoupons (la) (Rbd).coupons (Rbd).couponIn (Rbd).couponOut (Rbd).coupon H

/-- **The reading of the opened passage law of a passage through `d` at the datum with the wire, at the bent
datum.** -/
theorem bend_natural_reading_of_oid (D : (Ra).OMap (bw ++ [d]) ([d] ++ bw)) (F : (Ra).OMap bw [dv, d])
    (c : (Ra).OMap (bw ++ bw) (bw ++ bw)) (hD : (Ra).OBimod (la) D) (hF : (Ra).OBimod (la) F) (hc : (Ra).OBimod (la) c)
    (H : ocomp (la) D (otensor (la) (oid (la) bw)
        (ocomp (la) (rightActD (la) d hdd) (otensor (la) (oid (la) [d]) F)) :
          (Ra).OMap (bw ++ ([d] ++ bw)) (bw ++ [d])) =
      ocomp (la) (otensor (la) (ocomp (la) (rightActD (la) d hdd) (otensor (la) (oid (la) [d]) F))
          (oid (la) bw) : (Ra).OMap (([d] ++ bw) ++ bw) ([d] ++ bw))
        (ocomp (la) (otensor (la) (oid (la) [d]) c : (Ra).OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor (la) D (oid (la) bw) : (Ra).OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)))) :
    (BWb ◁ algRightAct (midEnd (lb) d hdd).rightAct (wordRd (lb) F)) ≫ wordRd (lb) D =
      (α_ BWb Pdb BWb).inv ≫ (wordRd (lb) D ▷ BWb) ≫ (α_ Pdb BWb BWb).hom ≫ (Pdb ◁ wordRd (lb) c) ≫
        (α_ Pdb BWb BWb).inv ≫ (algRightAct (midEnd (lb) d hdd).rightAct (wordRd (lb) F) ▷ BWb) :=
  RecordDatum.natural_reading_of_oid (laws := lb) (d := d) (hdd := hdd) (D := D) (F := F) (c := c)
    (hD := bend_obimod Xr Er s hD) (hF := bend_obimod Xr Er s hF) (hc := bend_obimod Xr Er s hc)
    (H := bend_natural_reading_of_oid_H Xr Er s hdd H)

/-- **The reading of the opened return law of a return over `dᵛ` at the datum with the wire, at the bent datum.** -/
theorem bend_return_reading_of_oid (D : (Ra).OMap (bw ++ [dv]) ([dv] ++ bw)) (F : (Ra).OMap bw [dv, d])
    (c : (Ra).OMap (bw ++ bw) (bw ++ bw)) (hD : (Ra).OBimod (la) D) (hF : (Ra).OBimod (la) F) (hc : (Ra).OBimod (la) c)
    (H : ocomp (la) (oadj (la) D) (otensor (la)
        (ocomp (la) (leftActDv (la) d hdd) (otensor (la) F (oid (la) [dv]))) (oid (la) bw) :
          (Ra).OMap ((bw ++ [dv]) ++ bw) ([dv] ++ bw)) =
      ocomp (la) (otensor (la) (oid (la) bw)
          (ocomp (la) (leftActDv (la) d hdd) (otensor (la) F (oid (la) [dv]))) :
            (Ra).OMap (bw ++ (bw ++ [dv])) (bw ++ [dv]))
        (ocomp (la)
          (otensor (la) c (oid (la) [dv]) : (Ra).OMap ((bw ++ bw) ++ [dv]) ((bw ++ bw) ++ [dv]))
          (otensor (la) (oid (la) bw) (oadj (la) D) :
            (Ra).OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv]))))) :
    (algLeftAct (midEnd (lb) d hdd).leftAct (wordRd (lb) F) ▷ BWb) ≫ wordRd (lb) (oadj (lb) D) =
      (α_ BWb Pvb BWb).hom ≫ (BWb ◁ wordRd (lb) (oadj (lb) D)) ≫ (α_ BWb BWb Pvb).inv ≫ (wordRd (lb) c ▷ Pvb) ≫
        (α_ BWb BWb Pvb).hom ≫ (BWb ◁ algLeftAct (midEnd (lb) d hdd).leftAct (wordRd (lb) F)) :=
  RecordDatum.return_reading_of_oid (laws := lb) (d := d) (hdd := hdd) (D := D) (F := F) (c := c)
    (hD := bend_obimod Xr Er s hD) (hF := bend_obimod Xr Er s hF) (hc := bend_obimod Xr Er s hc)
    (H := bend_return_reading_of_oid_H Xr Er s hdd H)

/-- **The reading of the opened braid law of two passages through `d` at the datum with the wire, at the bent
datum.** -/
theorem bend_braid_reading_of_oid {D₁ D₂ : (Ra).OMap (bw ++ [d]) ([d] ++ bw)} {k : (Ra).OMap (bw ++ bw) (bw ++ bw)}
    {E₁ E₂ : (Ra).OMap bw bw} (hD₁ : (Ra).OBimod (la) D₁) (hD₂ : (Ra).OBimod (la) D₂) (hk : (Ra).OBimod (la) k)
    (hE₁ : (Ra).OBimod (la) E₁) (hE₂ : (Ra).OBimod (la) E₂) (a₂ : ocomp (la) D₂ (otensor (la) E₂ (oid (la) [d])) = D₂)
    (b₂ : ocomp (la) (otensor (la) (oid (la) [d]) E₂) D₂ = D₂) (i₁ : ocomp (la) E₁ E₁ = E₁)
    (kin : ocomp (la) k (otensor (la) E₂ E₁) = k) (kout : ocomp (la) (otensor (la) E₁ E₂) k = k)
    (H : ocomp (la)
        (ocomp (la) (otensor (la) (oid (la) [d]) k : (Ra).OMap ([d] ++ (bw ++ bw)) ([d] ++ (bw ++ bw)))
          (otensor (la) D₂ E₁ : (Ra).OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw)))
        (otensor (la) E₂ D₁ : (Ra).OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))) =
      ocomp (la)
        (ocomp (la) (otensor (la) D₁ E₂ : (Ra).OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))
          (otensor (la) E₁ D₂ : (Ra).OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))))
        (otensor (la) k (oid (la) [d]) : (Ra).OMap ((bw ++ bw) ++ [d]) ((bw ++ bw) ++ [d]))) :
    (α_ BWb BWb Pdb).inv ≫ (wordRd (lb) k ▷ Pdb) ≫ (α_ BWb BWb Pdb).hom ≫ (BWb ◁ wordRd (lb) D₂) ≫
        (α_ BWb Pdb BWb).inv ≫ (wordRd (lb) D₁ ▷ BWb) ≫ (α_ Pdb BWb BWb).hom =
      (BWb ◁ wordRd (lb) D₁) ≫ (α_ BWb Pdb BWb).inv ≫ (wordRd (lb) D₂ ▷ BWb) ≫ (α_ Pdb BWb BWb).hom ≫
        (Pdb ◁ wordRd (lb) k) :=
  RecordDatum.braid_reading_of_oid (laws := lb) (d := d) (hD₁ := bend_obimod Xr Er s hD₁)
    (hD₂ := bend_obimod Xr Er s hD₂) (hk := bend_obimod Xr Er s hk) (hE₁ := bend_obimod Xr Er s hE₁)
    (hE₂ := bend_obimod Xr Er s hE₂) (a₂ := bend_braid_reading_of_oid_a₂ Xr Er s a₂)
    (b₂ := bend_braid_reading_of_oid_b₂ Xr Er s b₂) (i₁ := bend_braid_reading_of_oid_i₁ Xr Er s i₁)
    (kin := bend_braid_reading_of_oid_kin Xr Er s kin) (kout := bend_braid_reading_of_oid_kout Xr Er s kout)
    (H := bend_braid_reading_of_oid_H Xr Er s H)

/-- **The reading of the opened product flip of a passage through `d` at the datum with the wire, at the bent
datum.** -/
theorem bend_mulFlip_reading_of_oid {D : (Ra).OMap (bw ++ [d]) ([d] ++ bw)} {M : (Ra).OMap (bw ++ bw) bw}
    {E : (Ra).OMap bw bw} (hD : (Ra).OBimod (la) D) (hM : (Ra).OBimod (la) M) (hE : (Ra).OBimod (la) E)
    (a : ocomp (la) D (otensor (la) E (oid (la) [d])) = D) (b : ocomp (la) (otensor (la) (oid (la) [d]) E) D = D)
    (H : ocomp (la) D (otensor (la) M (oid (la) [d]) : (Ra).OMap ((bw ++ bw) ++ [d]) (bw ++ [d])) =
      ocomp (la) (otensor (la) (oid (la) [d]) M : (Ra).OMap ([d] ++ (bw ++ bw)) ([d] ++ bw))
        (ocomp (la) (otensor (la) D E : (Ra).OMap ((bw ++ [d]) ++ bw) (([d] ++ bw) ++ bw))
          (otensor (la) E D : (Ra).OMap (bw ++ (bw ++ [d])) (bw ++ ([d] ++ bw))))) :
    (wordRd (lb) M ▷ Pdb) ≫ wordRd (lb) D = (α_ BWb BWb Pdb).hom ≫ (BWb ◁ wordRd (lb) D) ≫ (α_ BWb Pdb BWb).inv ≫
      (wordRd (lb) D ▷ BWb) ≫ (α_ Pdb BWb BWb).hom ≫ (Pdb ◁ wordRd (lb) M) :=
  RecordDatum.mulFlip_reading_of_oid (laws := lb) (d := d) (hD := bend_obimod Xr Er s hD) (hM := bend_obimod Xr Er s hM)
    (hE := bend_obimod Xr Er s hE) (a := bend_mulFlip_reading_of_oid_a Xr Er s a)
    (b := bend_mulFlip_reading_of_oid_b Xr Er s b) (H := bend_mulFlip_reading_of_oid_H Xr Er s H)

/-- **The reading of the opened product flip of a return over `dᵛ` at the datum with the wire, at the bent datum.** -/
theorem bend_mulFlipR_reading_of_oid {V : (Ra).OMap ([dv] ++ bw) (bw ++ [dv])} {M : (Ra).OMap (bw ++ bw) bw}
    {E : (Ra).OMap bw bw} (hV : (Ra).OBimod (la) V) (hM : (Ra).OBimod (la) M) (hE : (Ra).OBimod (la) E)
    (a : ocomp (la) V (otensor (la) (oid (la) [dv]) E) = V) (b : ocomp (la) (otensor (la) E (oid (la) [dv])) V = V)
    (H : ocomp (la) V (otensor (la) (oid (la) [dv]) M : (Ra).OMap ([dv] ++ (bw ++ bw)) ([dv] ++ bw)) =
      ocomp (la)
        (ocomp (la) (otensor (la) M (oid (la) [dv]) : (Ra).OMap ((bw ++ bw) ++ [dv]) (bw ++ [dv]))
          (otensor (la) E V : (Ra).OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv]))))
        (otensor (la) V E : (Ra).OMap (([dv] ++ bw) ++ bw) ((bw ++ [dv]) ++ bw))) :
    (Pvb ◁ wordRd (lb) M) ≫ wordRd (lb) V = (α_ Pvb BWb BWb).inv ≫ (wordRd (lb) V ▷ BWb) ≫ (α_ BWb Pvb BWb).hom ≫
      (BWb ◁ wordRd (lb) V) ≫ (α_ BWb BWb Pvb).inv ≫ (wordRd (lb) M ▷ Pvb) :=
  RecordDatum.mulFlipR_reading_of_oid (laws := lb) (d := d) (hV := bend_obimod Xr Er s hV)
    (hM := bend_obimod Xr Er s hM) (hE := bend_obimod Xr Er s hE) (a := bend_mulFlipR_reading_of_oid_a Xr Er s a)
    (b := bend_mulFlipR_reading_of_oid_b Xr Er s b) (H := bend_mulFlipR_reading_of_oid_H Xr Er s H)

/-- **The reading of the opened braid law of two returns over `dᵛ` at the datum with the wire, at the bent datum.** -/
theorem bend_braidR_reading_of_oid {V₁ V₂ : (Ra).OMap ([dv] ++ bw) (bw ++ [dv])} {σ : (Ra).OMap (bw ++ bw) (bw ++ bw)}
    {E₁ E₂ : (Ra).OMap bw bw} (hV₁ : (Ra).OBimod (la) V₁) (hV₂ : (Ra).OBimod (la) V₂) (hσ : (Ra).OBimod (la) σ)
    (hE₁ : (Ra).OBimod (la) E₁) (hE₂ : (Ra).OBimod (la) E₂) (a₁ : ocomp (la) V₁ (otensor (la) (oid (la) [dv]) E₁) = V₁)
    (b₁ : ocomp (la) (otensor (la) E₁ (oid (la) [dv])) V₁ = V₁)
    (a₂ : ocomp (la) V₂ (otensor (la) (oid (la) [dv]) E₂) = V₂)
    (b₂ : ocomp (la) (otensor (la) E₂ (oid (la) [dv])) V₂ = V₂)
    (H : ocomp (la)
        (ocomp (la) (otensor (la) E₁ V₂ : (Ra).OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv])))
          (otensor (la) V₁ E₂ : (Ra).OMap (([dv] ++ bw) ++ bw) ((bw ++ [dv]) ++ bw)))
        (otensor (la) (oid (la) [dv]) σ :
          (Ra).OMap ([dv] ++ (bw ++ bw)) ([dv] ++ (bw ++ bw))) =
      ocomp (la)
        (ocomp (la) (otensor (la) σ (oid (la) [dv]) :
            (Ra).OMap ((bw ++ bw) ++ [dv]) ((bw ++ bw) ++ [dv]))
          (otensor (la) E₂ V₁ : (Ra).OMap (bw ++ ([dv] ++ bw)) (bw ++ (bw ++ [dv]))))
        (otensor (la) V₂ E₁ : (Ra).OMap (([dv] ++ bw) ++ bw) ((bw ++ [dv]) ++ bw))) :
    (Pvb ◁ wordRd (lb) σ) ≫ (α_ Pvb BWb BWb).inv ≫ (wordRd (lb) V₁ ▷ BWb) ≫ (α_ BWb Pvb BWb).hom ≫
        (BWb ◁ wordRd (lb) V₂) ≫ (α_ BWb BWb Pvb).inv =
      (α_ Pvb BWb BWb).inv ≫ (wordRd (lb) V₂ ▷ BWb) ≫ (α_ BWb Pvb BWb).hom ≫ (BWb ◁ wordRd (lb) V₁) ≫
        (α_ BWb BWb Pvb).inv ≫ (wordRd (lb) σ ▷ Pvb) :=
  RecordDatum.braidR_reading_of_oid (laws := lb) (d := d) (hV₁ := bend_obimod Xr Er s hV₁)
    (hV₂ := bend_obimod Xr Er s hV₂) (hσ := bend_obimod Xr Er s hσ) (hE₁ := bend_obimod Xr Er s hE₁)
    (hE₂ := bend_obimod Xr Er s hE₂) (a₁ := bend_braidR_reading_of_oid_a₁ Xr Er s a₁)
    (b₁ := bend_braidR_reading_of_oid_b₁ Xr Er s b₁) (a₂ := bend_braidR_reading_of_oid_a₂ Xr Er s a₂)
    (b₂ := bend_braidR_reading_of_oid_b₂ Xr Er s b₂) (H := bend_braidR_reading_of_oid_H Xr Er s H)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
