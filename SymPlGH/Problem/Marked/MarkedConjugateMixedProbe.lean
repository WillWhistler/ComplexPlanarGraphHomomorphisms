module

public import SymPlGH.Problem.Marked.MarkedSupportedMixedProbe
public import SymPlGH.Problem.Marked.MarkedRectangularConjugation

/-!
# The conjugated placement of the mixed probe and its identity

The Choi cut uses coefficient conjugation on the mixed passage.
Conjugating the placed probe identity preserves its isometric
chart. Both read multipliers stay in the original coefficient
field with the exact conjugate labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool}

private theorem exists_neutralCut_of_currents
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (pZero : p = 0) (qZero : q = 0) :
    ∃ H : MarkedRectangularOperator R u v 0 0, H.table = G.table := by
  subst p q
  exact ⟨G,rfl⟩

/-- Use the same ordered cuts with the literal mirror marks and
edge bundles, and read coefficient conjugation across the field
embedding. -/
theorem exists_neutralCoefficientConjugate
    (G : MarkedRectangularOperator R u v 0 0)
    (mirror : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conjugate (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conjugate (P.leftFields.get m x))
    (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conjugate (P.rightFields.get m x)) :
    ∃ H : MarkedRectangularOperator R u v 0 0,
      H.table.map embed = (G.table.map embed).map (starRingEnd ℂ) := by
  obtain ⟨H,hRead⟩ := exists_neutralCut_of_currents (G.conjugate mirror) neg_zero neg_zero
  refine ⟨H,?_⟩
  rw [hRead,G.table_conjugate mirror conjugate edge left right]
  ext x y
  exact compatible _

private theorem orderedProductChart_star {X Y : Type}
    (F : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ) (G : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ) :
    (orderedProductChart F G).map (starRingEnd ℂ) =
      orderedProductChart (F.map (starRingEnd ℂ)) (G.map (starRingEnd ℂ)) := by
  ext p ⟨i,j⟩
  let assignments := (Fin.appendEquiv a b).symm p
  change (starRingEnd ℂ) (F assignments.1 i * G assignments.2 j) =
    (starRingEnd ℂ) (F assignments.1 i) * (starRingEnd ℂ) (G assignments.2 j)
  exact map_mul _ _ _

private theorem physicalPinChart_star {X Y : Type} [DecidableEq Y] (pins : X ↪ Y) :
    (physicalPinChart pins).map (starRingEnd ℂ) = physicalPinChart pins := by
  ext x y
  by_cases same : x = pins y <;> simp [physicalPinChart,same]

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D] {side : Bool} {probe : Fin b → Bool}
  (colour : I ↪ (Fin l ⊕ Fin r)) (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ)

local notation "host" => neutralChannelWord side
local notation "K" => physicalPinChart (physicalChannelNumbering colour)
local notation "Jbar" => Matrix.map J (starRingEnd ℂ)

/-- Starting with the original mixed passage and supported probe
identity, their literal mirrors give the chart and scalars used in
the normalized native Choi twirl. -/
theorem exists_conjugatedMixedProbeResources
    (jIso : Jᴴ*J = 1) (A B : Matrix (I×D) (D×I) ℂ)
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
    (E : MarkedRectangularOperator R probe probe 0 0)
    (mirror : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conjugate (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conjugate (P.leftFields.get m x))
    (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conjugate (P.rightFields.get m x))
    (e s : P.field.K) (eLive : e ≠ 0) (sLive : s ≠ 0)
    (readE : E.table.map embed = embed e • (J*Jᴴ))
    (readL : L.table.map embed = embed s •
      (orderedProductChart K J * mixedProbePassage A B * (orderedProductChart J K)ᴴ)) :
    Jbarᴴ*Jbar = 1 ∧ conjugate e ≠ 0 ∧ conjugate s ≠ 0 ∧
    ∃ (L' : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
      (E' : MarkedRectangularOperator R probe probe 0 0),
      E'.table.map embed = embed (conjugate e) • (Jbar*Jbarᴴ) ∧
      L'.table.map embed = embed (conjugate s) •
        (orderedProductChart K Jbar * (mixedProbePassage A B).map (starRingEnd ℂ) *
          (orderedProductChart Jbar K)ᴴ) := by
  let starMap := starRingEnd ℂ
  have commutes (X : Type) (Y : Type) (M : Matrix X Y ℂ) :
      Mᴴ.map starMap = (M.map starMap)ᴴ := Matrix.conjTranspose_map starMap (fun _ => rfl)
  have scaled {X Y : Type} (x : ℂ) (M : Matrix X Y ℂ) :
      (x • M).map starMap = star x • M.map starMap := by
    ext u v
    exact map_mul starMap _ _
  have jBarIso := congrArg (fun M : Matrix D D ℂ => M.map starMap) jIso
  rw [Matrix.map_mul,commutes,Matrix.map_one _ (map_zero _) (map_one _)] at jBarIso
  obtain ⟨L',hL⟩ := L.exists_neutralCoefficientConjugate mirror embed conjugate compatible edge left right
  obtain ⟨E',hE⟩ := E.exists_neutralCoefficientConjugate mirror embed conjugate compatible edge left right
  refine ⟨jBarIso,(map_ne_zero conjugate).mpr eLive,(map_ne_zero conjugate).mpr sLive,L',E',?_,?_⟩
  · rw [hE,readE,scaled,Matrix.map_mul,commutes,compatible]
  · rw [hL,readL,scaled,Matrix.map_mul,Matrix.map_mul,commutes,compatible,
      orderedProductChart_star,orderedProductChart_star,physicalPinChart_star]

end SymPlGH.TwoSorted.MarkedRectangularOperator
