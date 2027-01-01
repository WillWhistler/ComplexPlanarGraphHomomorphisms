module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualRightDirectSign

/-!
# Sparse-cross sign correction with only a left equality

The two right sign boxes attach directly through the named left
EQᶜ₂ gate. No actual right EQ₂ is needed for this dressing.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The sparse cross dressed with a sign boundary, using only a left equality. -/
noncomputable def caiFuSparseCrossDirectDressed
    (eqTwo : CaiFuEvenParityGateResource palette 1)
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  caiFuActualRightDirectSigns 3 source eqTwo.boundary sign
    (caiFuSparseCrossSignPorts
      (source.sourceValue ![0,1,0,1])
      (source.sourceValue ![1,0,1,0]))

/-- The dressed sparse cross multiplies the source value by a power of the scale given by the sign
    pattern. -/
theorem caiFuSparseCrossDirectDressed_value
    (eqTwo : CaiFuEvenParityGateResource palette 1)
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (scale : K)
    (signValue : ∀ u v : Fin 2, sign.sourceValue ![u,v] =
      if u = v then (if u = 0 then scale else -scale) else 0)
    (betaSign : source.sourceValue ![0,1,0,1] = 1 ∨
      source.sourceValue ![0,1,0,1] = -1)
    (gammaSign : source.sourceValue ![1,0,1,0] = 1 ∨
      source.sourceValue ![1,0,1,0] = -1)
    (bits : Fin 4 → Fin 2) :
    (caiFuSparseCrossDirectDressed eqTwo sign source).sourceValue bits =
      scale ^ (caiFuSparseCrossSignPorts
        (source.sourceValue ![0,1,0,1])
        (source.sourceValue ![1,0,1,0])).length *
        caiFuSparseCrossNormalizedTable source.sourceValue bits := by
  classical
  have hcopy (u v : Fin 2) :
      eqTwo.boundary.sourceValue ![u,v] = if u = v then (1 : K) else 0 := by
    have h := congrFun (eqTwo.binary_cap_table palette) ![u,v]
    simpa using h
  rw [caiFuSparseCrossDirectDressed,
    caiFuActualRightDirectSigns_value 3 source eqTwo.boundary sign
      hcopy scale signValue]
  let beta := source.sourceValue ![0,1,0,1]
  let gamma := source.sourceValue ![1,0,1,0]
  change scale ^ (caiFuSparseCrossSignPorts beta gamma).length *
    ((caiFuSparseCrossSignPorts beta gamma).map
      (fun slot => caiFuRightPortSign (bits slot))).prod *
      source.sourceValue bits =
    scale ^ (caiFuSparseCrossSignPorts beta gamma).length *
      caiFuSparseCrossNormalizedTable source.sourceValue bits
  have hfactor :
      ((caiFuSparseCrossSignPorts beta gamma).map
        (fun slot => caiFuRightPortSign (bits slot))).prod =
      (if bits 0 = 0 then 1 else gamma) *
        (if bits 1 = 0 then 1 else beta) := by
    by_cases hg : gamma = 1
    · by_cases hb : beta = 1
      · have hports : caiFuSparseCrossSignPorts beta gamma = [] := by
          simp [caiFuSparseCrossSignPorts, hg, hb]
        rw [hports]
        simp [hg, hb]
      · have hbneg : beta = -1 := betaSign.resolve_left hb
        have hports : caiFuSparseCrossSignPorts beta gamma = [1] := by
          simp [caiFuSparseCrossSignPorts, hg, hb]
        rw [hports]
        simp [hg, hbneg, caiFuRightPortSign]
    · have hgneg : gamma = -1 := gammaSign.resolve_left hg
      by_cases hb : beta = 1
      · have hports : caiFuSparseCrossSignPorts beta gamma = [0] := by
          simp [caiFuSparseCrossSignPorts, hg, hb]
        rw [hports]
        simp [hgneg, hb, caiFuRightPortSign]
      · have hbneg : beta = -1 := betaSign.resolve_left hb
        have hports : caiFuSparseCrossSignPorts beta gamma = [0,1] := by
          simp [caiFuSparseCrossSignPorts, hg, hb]
        rw [hports]
        simp [hgneg, hbneg, caiFuRightPortSign]
  rw [hfactor]
  simp only [caiFuSparseCrossNormalizedTable]
  ring

/-- The complete direct-dressed table, with its exact sign scalar. -/
theorem caiFuSparseCrossDirectDressed_topTable
    (eqTwo : CaiFuEvenParityGateResource palette 1)
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (scale : K)
    (signValue : ∀ u v : Fin 2, sign.sourceValue ![u,v] =
      if u = v then (if u = 0 then scale else -scale) else 0)
    (shape : CaiFuSparseCrossSignSource source) :
    (caiFuSparseCrossDirectDressed eqTwo sign source).sourceValue =
      fun bits => scale ^ (caiFuSparseCrossSignPorts
        (source.sourceValue ![0,1,0,1])
        (source.sourceValue ![1,0,1,0])).length *
        caiFuSparseCrossTopTable (caiFuSparseCrossTop source) bits := by
  have betaSquare : (source.sourceValue ![0,1,0,1]) ^ 2 = 1 := by
    rcases shape.betaSign with h | h <;> rw [h] <;> ring
  have gammaSquare : (source.sourceValue ![1,0,1,0]) ^ 2 = 1 := by
    rcases shape.gammaSign with h | h <;> rw [h] <;> ring
  funext bits
  rw [caiFuSparseCrossDirectDressed_value eqTwo sign source scale signValue
    shape.betaSign shape.gammaSign bits]
  rw [congrFun (caiFuSparseCrossNormalizedTable_eq source.sourceValue
    shape.even shape.vacuum shape.outerRight shape.innerLeft
    shape.innerRight shape.outerLeft
    betaSquare gammaSquare) bits]
  rfl

end SymPlGH.Bridge
