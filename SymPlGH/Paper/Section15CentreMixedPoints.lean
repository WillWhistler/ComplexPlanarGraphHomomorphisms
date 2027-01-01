module

public import SymPlGH.Paper.Section15CentrePointsMagicOrient
public import SymPlGH.Evaluation.Odd.Fine.CentreRealization

/-!
# The passages of the codes through the points of a carrier with a self-crossing

Let `P` be a carrier of a family `F` of codes on `ι`, with a self-crossing `S` of `ι` (a passage of `ι` through
itself), and let `emb : ι ← I` be an isometry whose range is kept by the passages of the codes and, on either
leg, by `S`. The restriction of `S` to the range, `(emb ⊗ emb)ᴴ S (emb ⊗ emb)`, is the crossing of a code on
`I`; the restrictions of the passages of the codes through `ι` are their passages through it.

* `restrict_passCompress`: compressing the passing leg and then the passed leg of a self-crossing is its
  restriction to the range on both legs;
* `probeHalfBraid_restrictSelf`: **a half-braid of the passage of a code through `ι` with the self-crossing
  restricts to the range**: if the passage of a code through `ι` is natural for `S` (the half-braid of the code
  with two copies of `ι`), then its restriction is natural for the restricted self-crossing;
* `CarrierPoints`: the data: the carrier, the isometry, the code `G` on `I` whose crossing is the restricted
  self-crossing, the kept range, the unit flip and the magic array of the inverse restrictions, and the half-braid
  of every code with two copies of `ι`;
* `CarrierPoints.mixed`: **the passages of the codes of `F` through the code `G` on the points**, a mixed crossing
  of `F` and `G`: the restrictions of the passages through `ι`, with the six half-braids (those with two copies of
  `G` from the restricted half-braid with the self-crossing).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section SelfCrossing

variable {ι I U : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

/-- **Compressing the passing leg and then the passed leg of a self-crossing** is its restriction on both legs. -/
theorem restrict_passCompress (J : Matrix ι I ℂ) (S : Matrix (ι × ι) (ι × ι) ℂ) :
    restrictProbePassage J (passCompress J S) = (J ⊗ₖ J)ᴴ * S * (J ⊗ₖ J) := by
  have a : (Jᴴ ⊗ₖ (1 : Matrix I I ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ Jᴴ) = (J ⊗ₖ J)ᴴ := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, conjTranspose_kronecker]
  have b : (J ⊗ₖ (1 : Matrix ι ι ℂ)) * ((1 : Matrix I I ℂ) ⊗ₖ J) = J ⊗ₖ J := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [restrictProbePassage_eq_mul, passCompress, ← a, ← b]
  simp only [Matrix.mul_assoc]

/-- The compressed self-crossing keeps the range on its passed leg when the self-crossing does. -/
theorem passCompress_keep (J : Matrix ι I ℂ) (S : Matrix (ι × ι) (ι × ι) ℂ)
    (hS : S * ((1 : Matrix ι ι ℂ) ⊗ₖ (J * Jᴴ)) = ((J * Jᴴ) ⊗ₖ (1 : Matrix ι ι ℂ)) * S) :
    passCompress J S * ((1 : Matrix I I ℂ) ⊗ₖ (J * Jᴴ)) = ((J * Jᴴ) ⊗ₖ (1 : Matrix I I ℂ)) * passCompress J S := by
  have e1 : (J ⊗ₖ (1 : Matrix ι ι ℂ)) * ((1 : Matrix I I ℂ) ⊗ₖ (J * Jᴴ)) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ (J * Jᴴ)) * (J ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have e2 : ((1 : Matrix ι ι ℂ) ⊗ₖ Jᴴ) * ((J * Jᴴ) ⊗ₖ (1 : Matrix ι ι ℂ)) =
      ((J * Jᴴ) ⊗ₖ (1 : Matrix I I ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ Jᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  unfold passCompress
  calc ((1 : Matrix ι ι ℂ) ⊗ₖ Jᴴ) * S * (J ⊗ₖ (1 : Matrix ι ι ℂ)) * ((1 : Matrix I I ℂ) ⊗ₖ (J * Jᴴ))
      = ((1 : Matrix ι ι ℂ) ⊗ₖ Jᴴ) * (S * ((1 : Matrix ι ι ℂ) ⊗ₖ (J * Jᴴ))) * (J ⊗ₖ (1 : Matrix ι ι ℂ)) := by
        rw [Matrix.mul_assoc _ (J ⊗ₖ _), e1]; simp only [Matrix.mul_assoc]
    _ = (((1 : Matrix ι ι ℂ) ⊗ₖ Jᴴ) * ((J * Jᴴ) ⊗ₖ (1 : Matrix ι ι ℂ))) * S * (J ⊗ₖ (1 : Matrix ι ι ℂ)) := by
        rw [hS]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [e2]; simp only [Matrix.mul_assoc]

/-- **A half-braid of a passage through `ι` with a self-crossing of `ι` restricts to the range of an isometry**
kept by the passage and, on either leg, by the self-crossing: the restricted passage is natural for the
restricted self-crossing. -/
theorem probeHalfBraid_restrictSelf {P : Matrix (ι × U) (U × ι) ℂ} {S : Matrix (ι × ι) (ι × ι) ℂ}
    (h : ProbeHalfBraid P P S) (J : Matrix ι I ℂ) (iso : Jᴴ * J = 1)
    (hP : P * ((1 : Matrix U U ℂ) ⊗ₖ (J * Jᴴ)) = ((J * Jᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * P)
    (hS₁ : MatrixPassNatural S S (J * Jᴴ))
    (hS₂ : S * ((1 : Matrix ι ι ℂ) ⊗ₖ (J * Jᴴ)) = ((J * Jᴴ) ⊗ₖ (1 : Matrix ι ι ℂ)) * S) :
    ProbeHalfBraid (restrictProbePassage J P) (restrictProbePassage J P) ((J ⊗ₖ J)ᴴ * S * (J ⊗ₖ J)) := by
  have slideP := restrictProbePassage_block_slide_of_projection P J iso hP
  have hC : P * ((1 : Matrix U U ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix U U ℂ)) * restrictProbePassage J P :=
    restrictProbePassage_slide J P slideP
  have step₁ : ProbeHalfBraid (restrictProbePassage J P) P (passCompress J S) :=
    ProbeHalfBraid.compress_probes h (1 : Matrix U U ℂ) J (by rw [conjTranspose_one, Matrix.one_mul]) iso
      (MatrixPassNatural.one P) (passCompress_slide J iso S hS₁) hC
  have step₂ := ProbeHalfBraid.restrict step₁ J iso slideP
    (restrictProbePassage_block_slide_of_projection (passCompress J S) J iso (passCompress_keep J S hS₂))
  rwa [restrict_passCompress] at step₂

end SelfCrossing

section Points

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **The points of a code in a carrier with a self-crossing**: a carrier `car` on `ι` of the codes `F`, an
isometry `emb : ι ← G.X ()` onto the basis of a code `G` whose crossing is the self-crossing `self` restricted to
the range, kept by the passages of the codes and by `self` on either leg; the restrictions of the passages flip the
unit of the points and their inverses are magic arrays; every code passes `self` (its half-braid with two copies of
`ι`). -/
structure CarrierPoints (F : CodeFamily σ) (G : CodeFamily Unit) (ι : Type) [Fintype ι] [DecidableEq ι] where
  car : F.Carrier ι
  emb : Matrix ι (G.X ()) ℂ
  emb_iso : embᴴ * emb = 1
  keep : ∀ s, car.pass s * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (emb * embᴴ)) =
    ((emb * embᴴ) ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * car.pass s
  unitFlip : ∀ s (a b : F.X s), passageBlock (restrictProbePassage emb (car.pass s)) a b *ᵥ
    (fun _ : G.X () => (1 : ℂ)) = if a = b then (fun _ : G.X () => (1 : ℂ)) else 0
  magic_adj : ∀ s, CheckerboardBlockProjections (restrictProbePassage emb (car.pass s))ᴴ
  self : Matrix (ι × ι) (ι × ι) ℂ
  self_keep₁ : MatrixPassNatural self self (emb * embᴴ)
  self_keep₂ : self * ((1 : Matrix ι ι ℂ) ⊗ₖ (emb * embᴴ)) = ((emb * embᴴ) ⊗ₖ (1 : Matrix ι ι ℂ)) * self
  self_braid : ∀ s, ProbeHalfBraid (car.pass s) (car.pass s) self
  cross_eq : G.cross () () = (emb ⊗ₖ emb)ᴴ * self * (emb ⊗ₖ emb)

namespace CarrierPoints

variable {F : CodeFamily σ} {G : CodeFamily Unit} {ι : Type} [Fintype ι] [DecidableEq ι]
  (Z : CarrierPoints F G ι)

/-- **The passage of a code through the points**: the restriction of its passage through `ι`. -/
abbrev mix (s : σ) : Matrix (G.X () × F.X s) (F.X s × G.X ()) ℂ :=
  restrictProbePassage Z.emb (Z.car.pass s)

theorem mix_block (s : σ) (a b : F.X s) :
    passageBlock (Z.car.pass s) a b * Z.emb = Z.emb * passageBlock (Z.mix s) a b :=
  restrictProbePassage_block_slide_of_projection (Z.car.pass s) Z.emb Z.emb_iso (Z.keep s) a b

theorem mix_unitary (s : σ) : (Z.mix s)ᴴ * Z.mix s = 1 ∧ Z.mix s * (Z.mix s)ᴴ = 1 :=
  restrictProbePassage_unitary_of_projection (Z.car.pass s) Z.emb Z.emb_iso (Z.car.unitary s).1 (Z.keep s)

theorem mix_magic (s : σ) : CheckerboardBlockProjections (Z.mix s) :=
  (Z.car.magic s).restrictProbe Z.emb Z.emb_iso fun a b v =>
    ⟨passageBlock (Z.mix s) a b *ᵥ v, by rw [Matrix.mulVec_mulVec, Z.mix_block, ← Matrix.mulVec_mulVec]⟩

theorem mix_unitFlip_adj (s : σ) (a b : G.X ()) :
    passageBlock (Z.mix s)ᴴ a b *ᵥ (fun _ : F.X s => (1 : ℂ)) =
      if a = b then (fun _ : F.X s => (1 : ℂ)) else 0 :=
  restrict_adjoint_unitFlip Z.emb_iso (Z.car.magic s) a b

/-- **A code and two copies of `G`**: the restricted half-braid with the self-crossing. -/
theorem braid_onn (s : σ) : ProbeHalfBraid (Z.mix s) (Z.mix s) (G.cross () ()) := by
  rw [Z.cross_eq]
  exact probeHalfBraid_restrictSelf (Z.self_braid s) Z.emb Z.emb_iso (Z.keep s) Z.self_keep₁ Z.self_keep₂

/-- **The passages of the codes of `F` through the code `G` on the points**: the restrictions of their passages
through `ι`. -/
def mixed : CodeFamily.MixedCrossing F G where
  mix s _ := Z.mix s
  unitary s _ := Z.mix_unitary s
  magic s _ := Z.mix_magic s
  magic_adj s _ := Z.magic_adj s
  unitFlip s _ := Z.unitFlip s
  unitFlip_adj s _ := Z.mix_unitFlip_adj s
  braid_oon s t _ := ProbeHalfBraid.restrict (Z.car.braid s t) Z.emb Z.emb_iso (Z.mix_block s) (Z.mix_block t)
  braid_ono s _ u := (ProbeHalfBraid.restrict (Z.car.braid s u) Z.emb Z.emb_iso (Z.mix_block s)
    (Z.mix_block u)).rotate (Z.mix_unitary u).1 (Z.mix_unitary u).2
  braid_noo _ t u := ((ProbeHalfBraid.restrict (Z.car.braid t u) Z.emb Z.emb_iso (Z.mix_block t)
    (Z.mix_block u)).rotate (Z.mix_unitary u).1 (Z.mix_unitary u).2).reversed (Z.mix_unitary t).1
    (Z.mix_unitary t).2
  braid_onn s _ _ := Z.braid_onn s
  braid_non _ t _ := (Z.braid_onn t).reversed (Z.mix_unitary t).1 (Z.mix_unitary t).2
  braid_nno _ _ u := ((Z.braid_onn u).reversed (Z.mix_unitary u).1 (Z.mix_unitary u).2).rotate
    (Z.mix_unitary u).1 (Z.mix_unitary u).2

theorem mixed_mix (s : σ) (u : Unit) : Z.mixed.mix s u = restrictProbePassage Z.emb (Z.car.pass s) := rfl

/-! ### The unit flip and the magic array from the product and the unit of the points -/

/-- The unit flip of the restrictions, from a vector `u` of `ι` fixed or killed by every block, whose multiple is
the sum of the points. -/
theorem unitFlip_of_unit (car : F.Carrier ι) (emb : Matrix ι (G.X ()) ℂ) (emb_iso : embᴴ * emb = 1)
    (u : ι → ℂ) (c : ℂ) (hc : c ≠ 0) (hu : emb *ᵥ (fun _ : G.X () => (1 : ℂ)) = c • u)
    (hPu : ∀ s (a b : F.X s), passageBlock (car.pass s) a b *ᵥ u = if a = b then u else 0) (s : σ)
    (a b : F.X s) :
    passageBlock (restrictProbePassage emb (car.pass s)) a b *ᵥ (fun _ : G.X () => (1 : ℂ)) =
      if a = b then (fun _ : G.X () => (1 : ℂ)) else 0 :=
  restrict_unitFlip emb_iso u c hc hu (hPu s) a b

end CarrierPoints

end Points

end SymPlGH.Paper.Section15
