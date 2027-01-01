/-
Extracted from `planar-homomorphisms-lean/PlanarHom/MixedEvaluationPromises.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.MixedPlanarCode
public import PlanarHom.MixedEvaluationSemantics

@[expose] public section

namespace PlanarHom.Complexity.MixedCode

noncomputable section
open Classical
variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {dimension binaryTypes unaryTypes : ℕ}

/-- Invalid decoding/ranges have an explicit total fallback, irrelevant to the
promise. No planarity decision or arbitrary invalid oracle advice is used. -/
def evaluationValue (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin binaryTypes→Matrix C C K) (U : Fin unaryTypes→C→K) (w : C→K) (bits : Bits) : Bits:=
  match encoding.decode bits with
  | none=>[]
  | some g=>if hg:g.Valid binaryTypes unaryTypes then
      (numberFieldEncoding basis).encode (g.evaluate hg M U w) else []

def evaluationProblem (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin binaryTypes→Matrix C C K) (U : Fin unaryTypes→C→K) (w : C→K) : PromiseProblem:=
  ⟨PlanarInput binaryTypes unaryTypes,evaluationValue basis M U w⟩

theorem evaluationValue_decode (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin binaryTypes→Matrix C C K) (U : Fin unaryTypes→C→K) (w : C→K)
    (bits : Bits) (g : MixedCode) (hd : encoding.decode bits=some g) (hg : g.Valid binaryTypes unaryTypes) :
    evaluationValue basis M U w bits=(numberFieldEncoding basis).encode (g.evaluate hg M U w):=by
  simp only [evaluationValue,hd,dite_eq_left hg]

@[simp] theorem evaluationValue_encode (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin binaryTypes→Matrix C C K) (U : Fin unaryTypes→C→K) (w : C→K)
    (g : MixedCode) (hg : g.Valid binaryTypes unaryTypes) :
    evaluationValue basis M U w (encoding.encode g)=(numberFieldEncoding basis).encode (g.evaluate hg M U w):=
  evaluationValue_decode basis M U w _ g (encoding.decode_encode g) hg

end
end PlanarHom.Complexity.MixedCode
