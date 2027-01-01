module

public import SymPlGH.Paper.Section15CentreMixedPoints
public import SymPlGH.Evaluation.Odd.Codes.HalfBraidMoves

/-!
# The passages of the codes through the points, with the pairs of points charted in a second carrier

Let `car` be a carrier of a family `F` of codes on `ι` and `emb : ι ← I` an isometry whose range is kept by the
passages of the codes; the restrictions of the passages are then a carrier `pointCarrier` of `F` on `I`. Let the
pairs of points be charted by a map `J₂ : Y₂ ← I × I` into a second carrier `C₂` of `F`, natural for the codes
(a code passes a charted pair of points as the pair of its passages), and let `M` be a natural map of `C₂`. Then the
compression `J₂ᴴ M J₂` is a natural map of the tensor square of `pointCarrier`, that is, a half-braid of every code
with two copies of the points (`Carrier.hom_tensor_iff_braid`).

* `CarrierPairPoints`: the data: the carrier and its points, the unit flip and the magic array of the inverse
  restrictions, the chart of the pairs, the natural map `M`, and the code `G` on the points whose crossing is
  `J₂ᴴ M J₂`;
* `CarrierPairPoints.pointCarrier`: the points as a carrier of `F`;
* `CarrierPairPoints.cross_hom`: the crossing of `G` is a natural map of the tensor square of the points;
* `CarrierPairPoints.mixed`: **the passages of the codes of `F` through the code `G` on the points**, a mixed
  crossing of `F` and `G`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **The points of a code in a carrier, with a chart of their pairs in a second carrier**: a carrier `car` on
`ι` of the codes `F` and an isometry `emb : ι ← G.X ()` whose range the passages keep; the restrictions of the
passages flip the unit of the points and their inverses are magic arrays; the pairs of points are charted in a
carrier `C₂` by a natural map `J₂`, and the crossing of `G` is the compression `J₂ᴴ M J₂` of a natural map `M`
of `C₂`. -/
structure CarrierPairPoints (F : CodeFamily σ) (G : CodeFamily Unit) (ι : Type) [Fintype ι] [DecidableEq ι] where
  car : F.Carrier ι
  emb : Matrix ι (G.X ()) ℂ
  emb_iso : embᴴ * emb = 1
  keep : ∀ s, car.pass s * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (emb * embᴴ)) =
    ((emb * embᴴ) ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * car.pass s
  unitFlip : ∀ s (a b : F.X s), passageBlock (restrictProbePassage emb (car.pass s)) a b *ᵥ
    (fun _ : G.X () => (1 : ℂ)) = if a = b then (fun _ : G.X () => (1 : ℂ)) else 0
  magic_adj : ∀ s, CheckerboardBlockProjections (restrictProbePassage emb (car.pass s))ᴴ
  Y₂ : Type
  [fin₂ : Fintype Y₂]
  [dec₂ : DecidableEq Y₂]
  C₂ : F.Carrier Y₂
  J₂ : Matrix Y₂ (G.X () × G.X ()) ℂ
  M : Matrix Y₂ Y₂ ℂ
  M_hom : CodeFamily.Carrier.Hom C₂ C₂ M
  /-- A code passes a charted pair of points as the pair of its passages through the points. -/
  J₂_pass : ∀ s (a b : F.X s), passageBlock (C₂.pass s) a b * J₂ =
    J₂ * passageBlock (successiveCarrierPassage (restrictProbePassage emb (car.pass s))
      (restrictProbePassage emb (car.pass s))) a b
  cross_eq : G.cross () () = J₂ᴴ * M * J₂

namespace CarrierPairPoints

variable {F : CodeFamily σ} {G : CodeFamily Unit} {ι : Type} [Fintype ι] [DecidableEq ι]
  (Z : CarrierPairPoints F G ι)

attribute [instance] CarrierPairPoints.fin₂ CarrierPairPoints.dec₂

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

/-- **The points are a carrier of the codes**, by the restrictions of the passages. -/
def pointCarrier : F.Carrier (G.X ()) where
  pass s := Z.mix s
  unitary s := Z.mix_unitary s
  magic s := Z.mix_magic s
  braid s t := ProbeHalfBraid.restrict (Z.car.braid s t) Z.emb Z.emb_iso (Z.mix_block s) (Z.mix_block t)

/-- The chart of the pairs of points is natural for the codes. -/
theorem J₂_hom : CodeFamily.Carrier.Hom (Z.pointCarrier.tensor Z.pointCarrier) Z.C₂ Z.J₂ := fun s a b => by
  rw [CodeFamily.Carrier.tensor_pass]
  exact Z.J₂_pass s a b

/-- **The crossing of `G` is a natural map of the tensor square of the points.** -/
theorem cross_hom : CodeFamily.Carrier.Hom (Z.pointCarrier.tensor Z.pointCarrier)
    (Z.pointCarrier.tensor Z.pointCarrier) (G.cross () ()) := by
  rw [Z.cross_eq, Matrix.mul_assoc]
  exact (Z.J₂_hom.comp Z.M_hom).comp Z.J₂_hom.adjoint

/-- **A code and two copies of `G`.** -/
theorem braid_onn (s : σ) : ProbeHalfBraid (Z.mix s) (Z.mix s) (G.cross () ()) :=
  (CodeFamily.Carrier.hom_tensor_iff_braid Z.pointCarrier Z.pointCarrier (G.cross () ())).mp Z.cross_hom s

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

end CarrierPairPoints

end SymPlGH.Paper.Section15
