module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualPureTensorTrace
public import SymPlGH.Bridge.Palette.PaletteOneNegativePortInversionTurn

/-!
# The odd minimum-support resource in Cai–Fu Lemma 2.36

One actual right delta-one port, joined to the first port of a named
left `EQᶜ₃`, leaves the latter's two remaining ports in their physical
outer-face order. Its exact table is scaled binary disequality.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.HalfEdge SymPlGH.Encoding.FinRemoval

variable {K : Type} [Field K] {palette : Palette K 2}

def onePinThreeWord : Fin 4 → Bool :=
  Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 3 => true)

theorem onePinThreeWord_deleted :
    PaletteFormalBoundary.deleteBoundaryWord onePinThreeWord
      (0 : Fin 4) (1 : Fin 4) (by decide) =
        (fun _ : Fin 2 => true) := by
  funext i
  fin_cases i <;> rfl

/-- Physical planar contraction of the right unary with the first
port of the left ternary parity corolla. -/
def caiFuActualOnePinDisequality
    (source : PaletteFormalBoundary palette (fun _ : Fin 1 => false))
    (gate : CaiFuEvenParityGateResource palette 2) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => true) :=
  let joined := (source.juxtapose gate.boundary).relabelColour
    (show Fin.append (fun _ : Fin 1 => false)
      (fun _ : Fin 3 => true) = onePinThreeWord from rfl)
  (joined.closeAdjacentCanonical
    (0 : Fin 4) (1 : Fin 4) (3 : Fin 4)
    (by decide) (by decide) (by decide)
    (by apply (finRotate 4).symm_apply_eq.mpr
        exact (finRotate_last' (n := 3)).symm)
    (by apply (finRotate 4).symm_apply_eq.mpr
        exact (finRotate_of_lt (n := 3) (k := 0) (by decide)).symm)
    (by decide)).relabelColour onePinThreeWord_deleted

/-- The ordered binary output is the one-label contraction. -/
theorem caiFuActualOnePinDisequality_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 1 => false))
    (gate : CaiFuEvenParityGateResource palette 2)
    (assignment : Fin 2 → Fin 2) :
    (caiFuActualOnePinDisequality source gate).sourceValue assignment =
      ∑ x : Fin 2, source.sourceValue (fun _ => x) *
        gate.boundary.sourceValue (Fin.cons x assignment) := by
  unfold caiFuActualOnePinDisequality
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro x _
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_juxtapose]
  have hassign :
      extendBoundaryAssignment (0 : Fin 4) (1 : Fin 4)
        (assignment ∘ removeTwoEquivOfDistinct
          (0 : Fin 4) (1 : Fin 4) (by decide)) x =
        Fin.append (fun _ : Fin 1 => x) (Fin.cons x assignment) := by
    funext i
    fin_cases i
    · simp [extendBoundaryAssignment, Fin.append,
        Fin.addCases]
    · simp [extendBoundaryAssignment, Fin.append, Fin.cons,
        Fin.addCases]
    · have hremove :
          removeTwoEquivOfDistinct (0 : Fin 4) (1 : Fin 4)
            (by decide) ⟨2, by decide⟩ = (0 : Fin 2) := Fin.ext rfl
      simp [extendBoundaryAssignment, Fin.append, Fin.cons,
        Fin.addCases, hremove]
      rfl
    · have hremove :
          removeTwoEquivOfDistinct (0 : Fin 4) (1 : Fin 4)
            (by decide) ⟨3, by decide⟩ = (1 : Fin 2) := Fin.ext rfl
      simp [extendBoundaryAssignment, Fin.append, Fin.cons,
        Fin.addCases, hremove]
      rfl
  rw [hassign]
  unfold juxtaposeBoundaryTensor
  have hleft :
      (Fin.append (fun _ : Fin 1 => x) (Fin.cons x assignment)) ∘
        Fin.castAdd 3 = (fun _ : Fin 1 => x) := by
    funext i
    simp
  have hright :
      (Fin.append (fun _ : Fin 1 => x) (Fin.cons x assignment)) ∘
        Fin.natAdd 1 = Fin.cons x assignment := by
    funext i
    simp
  rw [hleft, hright]

/-- The named ternary parity gate joined to a pure one-port
delta-one realizes scaled binary disequality, in the original two
outer-face output positions. -/
theorem caiFuActualOnePinDisequality_table
    (source : PaletteFormalBoundary palette (fun _ : Fin 1 => false))
    (gate : CaiFuEvenParityGateResource palette 2)
    (scalar : K)
    (hvalue : source.sourceValue (fun _ => 1) = scalar)
    (honly : ∀ bits, source.sourceValue bits ≠ 0 →
      bits = fun _ => 1)
    (y z : Fin 2) :
    (caiFuActualOnePinDisequality source gate).sourceValue ![y,z] =
      scalar * (if y ≠ z then 1 else 0) := by
  have hzero : source.sourceValue (fun _ : Fin 1 => 0) = 0 := by
    by_contra hn
    have h := honly _ hn
    have h0 := congrFun h (0 : Fin 1)
    simp at h0
  have hgate (x : Fin 2) :
      gate.boundary.sourceValue ![x,y,z] =
        if (x.val + y.val + z.val) % 2 = 0 then 1 else 0 := by
    have hword :
        Fin.append ![x] (![z,y] ∘ Fin.revPerm) = ![x,y,z] := by
      funext i
      fin_cases i <;> rfl
    rw [← hword, gate.boundary_table]
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp [booleanHammingWeight, Fin.sum_univ_succ]
  rw [caiFuActualOnePinDisequality_value]
  rw [Fin.sum_univ_two]
  have h0 : (fun _ : Fin 1 => (0 : Fin 2)) = ![0] := by
    funext i; fin_cases i; rfl
  have h1 : (fun _ : Fin 1 => (1 : Fin 2)) = ![1] := by
    funext i; fin_cases i; rfl
  simp only [hzero, hvalue]
  rw [show Fin.cons (0 : Fin 2) ![y,z] = ![0,y,z] from rfl,
      show Fin.cons (1 : Fin 2) ![y,z] = ![1,y,z] from rfl,
      hgate, hgate]
  fin_cases y <;> fin_cases z <;> norm_num

end SymPlGH.Bridge
