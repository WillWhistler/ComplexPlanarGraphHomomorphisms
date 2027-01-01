module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayers
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerTemplateProgram

/-!
# The template layers of the compiled expression as a fold over layer codes

See Lemma 17.27. The template layers on strands (`layersS` with the rule
`stdConfig`) are computed by one pass over the layer codes, each annotated with the number of
readers before it (`annotS`): the state holds the strand counts of the positions of the current
word, the references of its positions and the layers printed so far (`stepS`, `foldl_stepS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  {m R : ℕ} [NeZero R] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-- The state of the pass: strand counts and references of the positions of the current word, and the
layers printed so far. -/
abbrev LState (m R : ℕ) := List ℕ × List TagRef × List (LayerT m R)

/-- The strand counts of the positions of a word. -/
def strandsOf (w : List (CompiledLetter N)) : List ℕ := w.map fun a => s (ρ.letter a)

/-- The strands before a position are the strands of the prefix. -/
theorem sum_take_strandsOf (w : List (CompiledLetter N)) (pos : ℕ) :
    ((strandsOf ρ s w).take pos).sum = letterStrands ρ s (w.take pos) := by
  simp [strandsOf, letterStrands, strandLen, List.map_take, List.map_map, Function.comp_def]

/-- **One step of the pass** at a layer code annotated with the number of readers before it. -/
def stepS (x : LState m R) (c : LayerCode T.letters M × ℕ) : LState m R :=
  if c.1.2.1 then
    (x.1, x.2.1.set c.1.1 (false, c.2), x.2.2 ++ [((x.1.take c.1.1).sum, s c.1.2.2.1,
      (readerL c.1.2.2.1).map (placeEntry (readerRefs c.2)), none)])
  else
    (x.1.take c.1.1 ++ strandsOf ρ s ((roleCode.symm c.1.2.2.2).output ρ.words) ++
        x.1.drop (c.1.1 + (roleCode.symm c.1.2.2.2).input.length),
      x.2.1.take c.1.1 ++ (stdConfig ρ.words).out (roleCode.symm c.1.2.2.2)
          (inRefs c.1.1 (roleCode.symm c.1.2.2.2).input.length x.2.1) c.2 ++
        x.2.1.drop (c.1.1 + (roleCode.symm c.1.2.2.2).input.length),
      x.2.2 ++ [((x.1.take c.1.1).sum, letterStrands ρ s (roleCode.symm c.1.2.2.2).input,
        (couponL (ρ.coupon (roleCode.symm c.1.2.2.2))).map (placeEntry ((stdConfig ρ.words).refs
          (roleCode.symm c.1.2.2.2) (inRefs c.1.1 (roleCode.symm c.1.2.2.2).input.length x.2.1) c.2)), none)])

/-- The layer codes annotated with the number of readers before each. -/
def annotS : List (Layer N W) → ℕ → List (LayerCode T.letters M × ℕ)
  | [], _ => []
  | ℓ :: rest, t => (layerCode ρ roleCode (fun a : Fin T.letters => a) ℓ, t) ::
      annotS rest (match ℓ.op with | .read _ => t + 1 | .role _ => t)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
