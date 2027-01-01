module

public import SymPlGH.Source.Checkerboard.CheckerboardChartFaceWalks
public import SymPlGH.Source.Checkerboard.CheckerboardActiveTracks
public import SymPlGH.Source.Map.MapFaceSpokeSiteOrbits

/-!
# Exact faces of the contracted chart rotation

Each face orbit of the carrier has an original white face label or
an original black corner dart. The pairing gives one black corner
per physical edge, including when endpoints or faces repeat.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation

variable {code : MapCode} {well : code.WellFormed}
variable (C : (code.componentPermutationSystem well).CheckerboardColouring)

abbrev CheckerboardChartFaceOrbits.W := FaceDartOfColour C.faceColour false
open CheckerboardChartFaceOrbits
abbrev B_checkerboardChartFaceOrbits := FaceDartOfColour C.faceColour true
abbrev CheckerboardChartFaceOrbits.Q := checkerboardWhiteFaceTurn C

def doubledWhiteChart :
    ((W C) ⊕ FaceDartOfColour (fun _ : W C => true) true) ≃ W C × Bool where
  toFun
    | .inl d => (d,false)
    | .inr d => ((Q C).symm d.val,true)
  invFun
    | (d,false) => .inl d
    | (d,true) => .inr ⟨Q C d,rfl⟩
  left_inv := by
    rintro (d | d)
    · rfl
    · apply congrArg Sum.inr
      exact Subtype.ext ((Q C).apply_symm_apply d.val)
  right_inv := by
    rintro ⟨d,b⟩
    cases b
    · rfl
    · exact Prod.ext ((Q C).symm_apply_apply d) rfl

theorem doubledWhiteChart_turn (a : (W C) ⊕ FaceDartOfColour (fun _ : W C => true) true) :
    doubledWhiteChart C (siteSpokeTurn (fun _ => true) (Q C) a) =
      checkerboardWhiteHalfTurn C (doubledWhiteChart C a) := by
  rcases a with d | d
  · rw [siteSpokeTurn_old]
    change ((Q C).symm (Q C d),true) = (d,true)
    rw [Equiv.symm_apply_apply]
  · rw [siteSpokeTurn_new]
    change (d.val,false) = (Q C ((Q C).symm d.val),false)
    rw [Equiv.apply_symm_apply]

/-- The inserted half-steps do not change the original white face orbits. -/
def checkerboardWhiteHalfTurnOrbits :
    OrbitQuotient (checkerboardWhiteHalfTurn C) ≃ OrbitQuotient (Q C) :=
  (Quotient.congr (doubledWhiteChart C)
    (fun x y => sameCycle_congr (doubledWhiteChart C) (doubledWhiteChart_turn C) x y)).symm.trans
    (siteSpokeOrbitEquiv (fun _ => true) (Q C))

/-- Every four-step black face orbit is indexed by its own corner. -/
def checkerboardBlackCornerTurnOrbits :
    OrbitQuotient (checkerboardBlackCornerTurn C) ≃ B_checkerboardChartFaceOrbits C where
  toFun := Quotient.lift Prod.snd (fun a b same =>
    ((prodCongr_one_sameCycle_iff (finRotate 4) a b).mp same).2)
  invFun d := ⟦(0,d)⟧
  left_inv a := Quotient.inductionOn a (fun d => Quotient.sound
    ((prodCongr_one_sameCycle_iff (finRotate 4) (0,d.2) d).mpr ⟨finRotate_sameCycle _ _,rfl⟩))
  right_inv _ := rfl

/-- The exact orbit labelling for the rotation after retaining
the two primal tracks and one black host track of every chart. -/
def checkerboardChartFaceOrbits :
    OrbitQuotient (checkerboardChartFaceTurn C) ≃ (OrbitQuotient (Q C) ⊕ B_checkerboardChartFaceOrbits C) :=
  (Quotient.congr (checkerboardChartDartEquiv C)
    (fun x y => sameCycle_congr (checkerboardChartDartEquiv C) (checkerboardChartDartEquiv_turn C) x y)).symm.trans
    ((sumOrbitQuotientEquiv (checkerboardWhiteHalfTurn C) (checkerboardBlackCornerTurn C)).trans
      (Equiv.sumCongr (checkerboardWhiteHalfTurnOrbits C) (checkerboardBlackCornerTurnOrbits C)))

/-- White chart darts lie in the face orbit of their original dart. -/
@[simp] theorem checkerboardChartFaceOrbits_white (d : W C) :
    checkerboardChartFaceOrbits C ⟦checkerboardChartDartEquiv C (.inl (d,false))⟧ = .inl ⟦d⟧ := by
  change (Equiv.sumCongr (checkerboardWhiteHalfTurnOrbits C) (checkerboardBlackCornerTurnOrbits C))
    (sumOrbitQuotientEquiv (checkerboardWhiteHalfTurn C) (checkerboardBlackCornerTurn C)
      ⟦(checkerboardChartDartEquiv C).symm (checkerboardChartDartEquiv C (.inl (d,false)))⟧) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Black chart darts lie in the face of their black dart. -/
@[simp] theorem checkerboardChartFaceOrbits_black (d : B_checkerboardChartFaceOrbits C) (i : Fin 4) :
    checkerboardChartFaceOrbits C ⟦checkerboardChartDartEquiv C (.inr (i,d))⟧ = .inr d := by
  change (Equiv.sumCongr (checkerboardWhiteHalfTurnOrbits C) (checkerboardBlackCornerTurnOrbits C))
    (sumOrbitQuotientEquiv (checkerboardWhiteHalfTurn C) (checkerboardBlackCornerTurn C)
      ⟦(checkerboardChartDartEquiv C).symm (checkerboardChartDartEquiv C (.inr (i,d)))⟧) = _
  rw [Equiv.symm_apply_apply]
  rfl

end SymPlGH.Source.MapCode
