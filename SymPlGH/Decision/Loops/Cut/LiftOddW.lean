module

public import SymPlGH.Decision.Loops.Cut.OddW
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Wires

/-!
# The letters of the natural category of the lift detectors and their loop graphs (Section 44)

Theorem 44.3 and Section 44 at the detector data of the total-zero lifts
(`liftDetectorData`). The realized alphabet of the lift detectors contains the wires `W` and `Wᵛ`, so the letters
of Theorem 44.3 and the detectors of Section 44 live in one natural category, and its letter data (`OddW`) are:

* the letters `W`, `Wᵛ` with `W ⊣ Wᵛ`, the seed, the position projections and the passages of the chains through
  the wires (Section 44), all from the chain data (`Alpha/Wires.lean`);
* the full support of the wires between positions (Theorem 44.3), from the rank statement of Theorem 15.11
  at the chain data (`ChainData.FullSupport`);
* the embeddings of `z_c Y Yᵛ z_c` into two full chains (Section 44) and the line maps
  along the lines of positions (Theorem 44.3): `LiftChartMaps`.

`liftOddW` assembles them; `liftOddW_loops` gives, at the simple units of the natural category (with the faithful
positive states and finite-dimensional Hom spaces of the opened category), the checks of the loop graph at every
cutoff
`ℓ ≥ 4`, the retained graphs, the facts of Theorem 44.3 and the loop-letter facts (Section 44).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Compile.Bal SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- **The unit of the ambient of words is nonzero** when the unit of the opened category is. -/
theorem aAmbient_unit_ne_zero {L : Type} (f : L → C) (ne : 𝟙 (𝟙_ C) ≠ 0) : 𝟙 (𝟙_ (AAmbient f)) ≠ 0 := by
  intro h
  apply ne
  have := congrArg (fun g : 𝟙_ (AAmbient f) ⟶ 𝟙_ (AAmbient f) => ((g : Mat_.Hom _ _) () ()).hom) h
  rw [Mat_.id_apply_self] at this
  exact this

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (B : FamBridge D S)
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} [Fintype Ξ] [LinearOrder Ξ] {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (B.real b).word).Transparent
    ((S b).probe.unit ≫ (B.real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm B.real X) (hn : ∀ x, (X x).n = 2)
  (gram : Gram X hn)

local notation "Od" => liftDetectorData B ru X hru fix hut law symm hn gram

/-- **The maps `Ψ` and the line maps at the wires and positions of the lift detectors** (Section 44 and
Theorem 44.3): the isometric
embeddings of `z_c Y Yᵛ z_c` into two full chains and the line maps along the
horizontal and vertical lines of positions. -/
structure LiftChartMaps (τ : d.toComplexDagger.RowState (𝟙_ C)) where
  /-- Section 15: `z_c Y Yᵛ z_c` embeds into two full chains. -/
  pair : ∀ (c : Fin D.hL × Fin D.hR) (u : Bool), ∃ (p p' : (Od).Γ)
    (f : rng (naturalDagger (Od).Xs) (liftWireObj B.real ru X hru fix hut law u)
        (lact (liftWirePos B.real ru X hru fix hut law c) (liftWireObj B.real ru X hru fix hut law u))
        (lact_idem (liftWirePos_proj B.real ru X hru fix hut law τ c) _)
        (lact_sa (liftWirePos_proj B.real ru X hru fix hut law τ c) _) ⊗
      rng (naturalDagger (Od).Xs) (liftWireObj B.real ru X hru fix hut law (!u))
        (ract (liftWirePos B.real ru X hru fix hut law c) (liftWireObj B.real ru X hru fix hut law (!u)))
        (ract_idem (liftWirePos_proj B.real ru X hru fix hut law τ c) _)
        (ract_sa (liftWirePos_proj B.real ru X hru fix hut law τ c) _) ⟶
      rng (naturalDagger (Od).Xs) ((Od).chainTc p).obj.obj (𝟙 _) (Category.id_comp _)
          ((naturalDagger (Od).Xs).adjoint_id _) ⊗
        rng (naturalDagger (Od).Xs) ((Od).chainTc p').obj.obj (𝟙 _) (Category.id_comp _)
          ((naturalDagger (Od).Xs).adjoint_id _)),
    IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger (Od).Xs)) f
  /-- The corner embeddings along the horizontal lines (Theorem 44.3). -/
  hline : ChartLine (naturalDagger (Od).Xs) (liftWireObj B.real ru X hru fix hut law)
    (liftWirePos B.real ru X hru fix hut law) (liftWirePos_proj B.real ru X hru fix hut law τ)
    (Fin D.hL × Fin D.hR × Fin D.hR) (Fin D.hL) (Fin D.hR)
    (fun b => (b.1, b.2.2)) (fun b => (b.1, b.2.1)) (fun _ i j => (i, j))
  /-- The corner embeddings along the vertical lines (Theorem 44.3). -/
  vline : ChartLine (naturalDagger (Od).Xs) (liftWireObj B.real ru X hru fix hut law)
    (liftWirePos B.real ru X hru fix hut law) (liftWirePos_proj B.real ru X hru fix hut law τ)
    (Fin D.hL × Fin D.hL × Fin D.hR) (Fin D.hR) (Fin D.hL)
    (fun b => (b.2.1, b.2.2)) (fun b => (b.1, b.2.2)) (fun _ j i => (i, j))

/-- **The letters, positions, seed and line maps in the natural category of the lift detectors** (Section 44):
the wires `W`, `Wᵛ` of the realized alphabet with `W ⊣ Wᵛ` (cap and cup natural), the seed, the position
projections and the passages of the chains (`Alpha/Wires.lean`), the full support of the wires (Theorem 15.11), and
the maps `Ψ` and the line maps of Theorem 44.3. -/
def liftOddW (τ : d.toComplexDagger.RowState (𝟙_ C)) (hfs : D.FullSupport)
    (M : LiftChartMaps B ru X hru fix hut law symm hn gram τ) : OddW (Od) D.hL D.hR where
  U := liftWireObj B.real ru X hru fix hut law
  pairW := liftWirePairing B.real ru X hru fix hut law
  z := liftWirePos B.real ru X hru fix hut law
  z_proj := liftWirePos_proj B.real ru X hru fix hut law τ
  z_orth := liftWirePos_orth B.real ru X hru fix hut law
  z_sum := liftWirePos_sum B.real ru X hru fix hut law
  z_pos c := ⟨c, rfl⟩
  seed := liftWireSeed B.real ru X hru fix hut law
  seed_iso := liftWireSeed_iso B.real ru X hru fix hut law
  pass u p := ⟨liftWirePass B.real ru X hru fix hut law u p, liftWirePass_iso B.real ru X hru fix hut law u p⟩
  pair := M.pair
  full_right := liftWire_full_right B.real ru X hru fix hut law hfs
  full_left := liftWire_full_left B.real ru X hru fix hut law hfs
  hline := M.hline
  vline := M.vline

end SymPlGH.Decision.Loops.Cut
