module

public import SymPlGH.Evaluation.Ordinary.Record.StrandCompare

/-!
# The product start of a layered strand program and its caps

A layered strand program applies, in order, programs `P_ℓ` on `k_ℓ` slots at positions `pos_ℓ` of
the current word (`layersProg`). Bending every layer into a state (`bent`: `k` nested identity cups,
then `P_ℓ` on the right halves) and inserting the bent states into each other, the layer `ℓ` right
after the slot `pos_ℓ + k_ℓ - 1` of the word it acts on (`startBlocks`), gives a product state. Capping,
layer after layer, the `k_ℓ` slots of the word against the bent inputs, innermost first (`capsProg`),
gives back the layered program (`run_witness`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- A layer: a program on `k` slots at the position `pos`. -/
structure LayerSpec (K : Type) (d : ℕ) where
  pos : ℕ
  k : ℕ
  P : List (Move K d)

/-- The layered program. -/
def layersProg (Ls : List (LayerSpec K d)) : List (Move K d) := Ls.flatMap fun ℓ => ℓ.P.map (shiftMove ℓ.pos)

/-- Valid layers from the width `n`. -/
def ValidLayers : List (LayerSpec K d) → ℕ → Prop
  | [], _ => True
  | ℓ :: rest, n => ℓ.pos + ℓ.k ≤ n ∧ InRange ℓ.P ℓ.k ∧ ValidLayers rest (n - ℓ.k + widthOut ℓ.P ℓ.k)

/-- **The bent state of a layer**: `k` nested identity cups, then the program on the right halves. -/
def bent (ℓ : LayerSpec K d) : List (Move K d) := cupsAt 0 ℓ.k ++ ℓ.P.map (shiftMove ℓ.k)

/-- The program of a list of inserted states (insertion position, state). -/
def blocksProg (bs : List (ℕ × List (Move K d))) : List (Move K d) := bs.flatMap fun b => b.2.map (shiftMove b.1)

/-- Insert a block of `k2` slots at the position `o` among inserted states: the states inserted
before it keep their position and push it, the later ones move by `k2`. Returns the moved
insertions and the final position of the block. -/
def liftBlocks (k2 : ℕ) : ℕ → List (ℕ × List (Move K d)) → List (ℕ × List (Move K d)) × ℕ
  | o, [] => ([], o)
  | o, (q, B) :: R =>
      if q ≤ o then ((q, B) :: (liftBlocks k2 (o + widthOut B 0) R).1, (liftBlocks k2 (o + widthOut B 0) R).2)
      else ((q + k2, B) :: (liftBlocks k2 o R).1, (liftBlocks k2 o R).2)

/-- **The insertions of the product start.** -/
def startBlocks : List (LayerSpec K d) → List (ℕ × List (Move K d))
  | [] => []
  | ℓ :: rest => (ℓ.pos + ℓ.k, bent ℓ) :: (liftBlocks (2 * ℓ.k) ℓ.pos (startBlocks rest)).1

/-- The program of a list of blocks starts with the shifted first block. -/
theorem blocksProg_cons (q : ℕ) (B : List (Move K d)) (R : List (ℕ × List (Move K d))) :
    blocksProg ((q, B) :: R) = B.map (shiftMove q) ++ blocksProg R := rfl

/-- Nested cups within the width are in range. -/
theorem cupsAt_range : ∀ (k q L : ℕ), q ≤ L → InRange (cupsAt (K := K) (d := d) q k) L
  | 0, _, _, _ => trivial
  | k + 1, q, L, h => by
    rw [cupsAt_succ]
    exact ⟨by simp only [MoveInRange]; exact h, cupsAt_range k (q + 1) (L + 2) (by omega)⟩

/-! ## The squared norm of the product start -/

variable (σ : K →+* K)

/-- The squared norm of a state supported on the width `L`. -/
def normSq (L : ℕ) (Ψ : List (Fin d) → K) : K := ∑ v : Fin L → Fin d, σ (Ψ (List.ofFn v)) * Ψ (List.ofFn v)

/-- Insertions at positions within the current width, of states. -/
def ValidBlocks : List (ℕ × List (Move K d)) → ℕ → Prop
  | [], _ => True
  | (q, B) :: R, L => q ≤ L ∧ InRange B 0 ∧ ValidBlocks R (L + widthOut B 0)

/-- The total width of inserted states. -/
def blocksWidth (bs : List (ℕ × List (Move K d))) : ℕ := (bs.map fun b => widthOut b.2 0).sum

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
