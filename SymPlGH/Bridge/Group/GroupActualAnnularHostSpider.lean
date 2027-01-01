module

public import SymPlGH.Bridge.Group.GroupActualAnnularHostSwap
public import SymPlGH.Bridge.Group.GroupActualPhysicalProductStep

/-!
# One actual host-spider identification beside an annular tail

The physical tail is moved to the start of the boundary, so the two
final host ports can be joined to a mixed equality tripod. Rotating
back leaves one host output followed by the unchanged tail.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {F : Type} [Field F] {d : ℕ}

/-- A supplied actual equality tripod, with two negative host inputs
and one positive host output. -/
structure ActualAnnularHostSpider (palette : Palette F d) where
  diagram : PaletteFormalBoundary palette productBoxWord
  table : ∀ x y z : Domain d,
    diagram.sourceValue ![x,y,z] =
      if x = z ∧ y = z then (1 : F) else 0

set_option backward.proofsInPublic true in
/-- Identify the last two host ports, leaving the physical tail as
the final exposed port. The tail is the nonempty planar predecessor
for the physical two-input contraction. -/
def actualAnnularLastHostIdentify
    {palette : Palette F d} (a : ℕ)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin ((a+2)+1) => true))
    (spider : ActualAnnularHostSpider palette) :
    PaletteFormalBoundary palette
      (fun _ : Fin ((a+1)+1) => true) := by
  let rotated := rotateAllPositiveBlocks (a+2) 1 palette host
  let shaped := (rotated.castPortCount (by omega :
    1+(a+2) = (a+1)+2)).relabelColour (by rfl)
  let joined := actualRightmostPhysicalProductStep
    (a+1) (by omega) palette shaped spider.diagram
  let aligned := (joined.castPortCount (by omega :
    (a+1)+1 = 1+(a+1))).relabelColour (by rfl)
  exact rotateAllPositiveBlocks 1 (a+1) palette aligned

/-- The host tripod contracts the two selected host labels and leaves
the physical tail untouched. The tripod reads those two labels in
reverse boundary order, as in the general physical product step. -/
theorem actualAnnularLastHostIdentify_sumValue
    {palette : Palette F d} (a : ℕ)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin ((a+2)+1) => true))
    (spider : ActualAnnularHostSpider palette)
    (earlier : Fin a → Domain d)
    (output tail : Domain d) :
    (actualAnnularLastHostIdentify a host spider).sourceValue
        (Fin.append (Fin.append earlier ![output]) ![tail]) =
      ∑ middle : Fin 2 → Domain d,
        host.sourceValue
          (Fin.append
            (Fin.append earlier (middle ∘ Fin.revPerm)) ![tail]) *
        spider.diagram.sourceValue
          (Fin.append middle ![output]) := by
  let rotated := rotateAllPositiveBlocks (a+2) 1 palette host
  let shaped := (rotated.castPortCount (by omega :
    1+(a+2) = (a+1)+2)).relabelColour (by rfl)
  let joined := actualRightmostPhysicalProductStep
    (a+1) (by omega) palette shaped spider.diagram
  let aligned := (joined.castPortCount (by omega :
    (a+1)+1 = 1+(a+1))).relabelColour (by rfl)
  let hostPrefix : Fin (a+1) → Domain d :=
    (Fin.append ![tail] earlier) ∘ Fin.cast (by omega :
      a+1 = 1+a)
  change (rotateAllPositiveBlocks 1 (a+1) palette aligned).sourceValue _ = _
  rw [rotateAllPositiveBlocks_value 1 (a+1) palette aligned
    ![tail] (Fin.append earlier ![output])]
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_castPortCount]
  have houtput :
      (Fin.append ![tail] (Fin.append earlier ![output])) ∘
        Fin.cast (by omega : (a+1)+1 = 1+(a+1)) =
      Fin.append hostPrefix ![output] := by
    funext i
    simp [hostPrefix, Fin.append_assoc, Fin.append_cast_left]
  change joined.sourceValue
    ((Fin.append ![tail] (Fin.append earlier ![output])) ∘
      Fin.cast (by omega : (a+1)+1 = 1+(a+1))) = _
  rw [houtput]
  rw [actualRightmostPhysicalProductStep_sumValue
    (a+1) (by omega) palette shaped spider.diagram hostPrefix output]
  apply Finset.sum_congr rfl
  intro middle _
  congr 1
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_castPortCount]
  have hshape :
      (Fin.append hostPrefix (middle ∘ Fin.revPerm)) ∘
        Fin.cast (by omega : 1+(a+2) = (a+1)+2) =
      Fin.append ![tail]
        (Fin.append earlier (middle ∘ Fin.revPerm)) := by
    funext i
    simp [hostPrefix, Fin.append_assoc, Fin.append_cast_left]
  change rotated.sourceValue
    ((Fin.append hostPrefix (middle ∘ Fin.revPerm)) ∘
      Fin.cast (by omega : 1+(a+2) = (a+1)+2)) = _
  rw [hshape]
  exact rotateAllPositiveBlocks_value (a+2) 1 palette host
    (Fin.append earlier (middle ∘ Fin.revPerm)) ![tail]

/-- The equality tripod replaces the two final host coordinates by
one free coordinate with coefficient one; the tail is unchanged. -/
theorem actualAnnularLastHostIdentify_copyValue
    {palette : Palette F d} (a : ℕ)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin ((a+2)+1) => true))
    (spider : ActualAnnularHostSpider palette)
    (earlier : Fin a → Domain d)
    (output tail : Domain d) :
    (actualAnnularLastHostIdentify a host spider).sourceValue
        (Fin.append (Fin.append earlier ![output]) ![tail]) =
      host.sourceValue
        (Fin.append (Fin.append earlier ![output,output]) ![tail]) := by
  rw [actualAnnularLastHostIdentify_sumValue]
  have hbox (middle : Fin 2 → Domain d) :
      spider.diagram.sourceValue (Fin.append middle ![output]) =
        if middle = ![output,output] then (1 : F) else 0 := by
    have htuple : Fin.append middle ![output] =
        ![middle 0,middle 1,output] := by
      funext i
      fin_cases i <;> rfl
    rw [htuple, spider.table]
    have hiff : (middle 0 = output ∧ middle 1 = output) ↔
        middle = ![output,output] := by
      constructor
      · rintro ⟨hfirst, hsecond⟩
        funext i
        fin_cases i <;> assumption
      · intro h
        subst middle
        simp
    exact if_congr hiff rfl rfl
  simp_rw [hbox]
  simp only [mul_ite, mul_one, mul_zero]
  simp
  have hconstant :
      (![output,output] : Fin 2 → Domain d) ∘ Fin.revPerm =
        ![output,output] := by
    funext i
    fin_cases i <;> rfl
  rw [hconstant]

end SymPlGH.Bridge
