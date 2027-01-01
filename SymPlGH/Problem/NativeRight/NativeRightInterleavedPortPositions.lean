module

public import SymPlGH.Problem.NativeRight.NativeRightInterleavedBody
public import SymPlGH.Core.GaussianFiniteSigmaWord

/-!
# Name every fine lane of the signed right entrance

An original arm index names a block consisting of its actual old
ribbon and the two signed host rails of its black angle. The cut
position within this block gives the exact shore and current.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.RightCarryLabel
open scoped Classical BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod) (m : ℕ)

local notation "enc[" a "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) a
local notation "arm[" j "]" => rightTailArmLabel divides twoPower last m j
local notation "Port" => Bool × D.residuePalette.PortCurrent

private def blockPort (tag : RightCarryLabel period phasePeriod) :
    Fin ((enc[tag]).arity + 2) → Port :=
  Fin.append (fun j => ((enc[tag]).word j,(enc[tag]).currents j))
    ![(false,1),(false,-1)]

private theorem blockPort_list (tag : RightCarryLabel period phasePeriod) :
    List.ofFn (C.blockPort DL DR tag) = C.rightArmWithHostWord DL DR tag := by
  unfold blockPort rightArmWithHostWord
  rw [List.ofFn_fin_append]
  rfl

/-- The original arm and one lane in its old-and-host block. -/
abbrev InterleavedRightSitePort :=
  Σ j : Fin m, Fin ((enc[arm[j]]).arity + 2)

abbrev NativeRightInterleavedPortPositions.body (positive : 0 < m) := C.interleavedFullRightBody DL DR divides twoPower last m positive
open NativeRightInterleavedPortPositions

private theorem blockWord (positive : 0 < m) :
    (List.ofFn fun i => ((body DL DR C divides twoPower last m positive).word i,
      (body DL DR C divides twoPower last m positive).currents i)) =
      List.ofFn (fun i : Fin (∑ j : Fin m, ((enc[arm[j]]).arity + 2)) =>
        let port := finSigmaFinEquiv.symm i
        C.blockPort DL DR arm[port.1] port.2) := by
  let width (j : Fin m) := (enc[arm[j]]).arity + 2
  let port (p : Σ j : Fin m, Fin (width j)) := C.blockPort DL DR arm[p.1] p.2
  have expanded := SymPlGH.Core.Gaussian.ofFn_finSigmaFinEquiv_symm_eq_flatten width port
  have row : (fun j : Fin m => List.ofFn (fun mode : Fin (width j) => port ⟨j,mode⟩)) =
      (fun j => C.rightArmWithHostWord DL DR arm[j]) :=
    funext fun j => C.blockPort_list DL DR arm[j]
  rw [row] at expanded
  calc
    _ = (List.ofFn (rightTailArmLabel divides twoPower last m)).flatMap (C.rightArmWithHostWord DL DR) :=
      C.interleavedFullRightBody_portWord DL DR divides twoPower last m positive
    _ = _ := by
      simpa only [List.flatMap_def,List.map_ofFn,Function.comp_def] using expanded.symm

theorem blockWidth (positive : 0 < m) :
    (∑ j : Fin m, ((enc[arm[j]]).arity + 2)) = (body DL DR C divides twoPower last m positive).arity := by
  have length := congrArg List.length (C.blockWord DL DR divides twoPower last m positive)
  rw [List.length_ofFn,List.length_ofFn] at length
  exact length.symm

/-- Number the original fine port in the actual signed rim word. -/
def interleavedRightSitePortPosition (positive : 0 < m) :
    InterleavedRightSitePort DL DR C divides twoPower last m ≃
      Fin (body DL DR C divides twoPower last m positive).arity :=
  finSigmaFinEquiv.trans (finCongr (C.blockWidth DL DR divides twoPower last m positive))

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
