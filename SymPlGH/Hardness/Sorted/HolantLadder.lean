module

public import SymPlGH.Bridge.Palette.PaletteOppositeParallelCircleFree
public import SymPlGH.Bridge.Palette.PaletteFormalBoundaryPairAction
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxContraction
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity
public import SymPlGH.Bridge.OuterPairContractionKernel

/-!
# The plane ladder of parallel binary rows

Lemma 21.2, at the level of plane Holant codes. For a palette with the
ternary equality `eq3` on the left, the identity on the right and a binary
left label `B`, the two-terminal gadget whose value is the Hadamard power
`B^{∘(n+1)}` is drawn as a ladder: two rails of `eq3` vertices, joined by
`n + 1` rungs labelled `B`, each rung and each rail edge passing through a
right identity. The ladder is built from a single rung `B` by repeating one
four-port block (`rungBlock`): the block carries the two rails through one
more `eq3` each, with one rung between them; its value is
`[x = u] [y = v] B(x, y)` at ports `x, y, v, u` in boundary order, so
closing its last two ports against a two-port boundary multiplies that
boundary entrywise by `B`. Every step is a plane gluing of adjacent
boundary ports (`applyLastPair`), so the ladder is a plane one-shore
boundary with both ports on the left shore, no free circle and every
exposed wire ending at a vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.HolantLadder

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Diagram.HalfEdge SymPlGH.Diagram.OrderedGadget
open scoped BigOperators

variable {K : Type} [Field K] {d : ℕ}

/-- The palette data drawn by the ladder: the ternary equality and a binary
label `B` on the left, the identity binary on the right. -/
structure LadderData (palette : Palette K d) (B : Fin d → Fin d → K) where
  eqIndex : Fin (paletteSide palette false).length
  eqArity : ((paletteSide palette false).get eqIndex).arity = 3
  eqTable : ∀ x : Fin 3 → Fin d,
    ((paletteSide palette false).get eqIndex).table (x ∘ Fin.cast eqArity) =
      if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0
  idIndex : Fin (paletteSide palette true).length
  idArity : ((paletteSide palette true).get idIndex).arity = 2
  idTable : ∀ x : Fin 2 → Fin d,
    ((paletteSide palette true).get idIndex).table (x ∘ Fin.cast idArity) =
      if x 0 = x 1 then 1 else 0
  bIndex : Fin (paletteSide palette false).length
  bArity : ((paletteSide palette false).get bIndex).arity = 2
  bTable : ∀ x : Fin 2 → Fin d,
    ((paletteSide palette false).get bIndex).table (x ∘ Fin.cast bArity) = B (x 0) (x 1)

variable {palette : Palette K d} {B : Fin d → Fin d → K}

namespace LadderData

variable (L : LadderData palette B)

/-- The `eq3` vertex with its three ports. -/
def equality : PaletteFormalBoundary palette (fun _ : Fin 3 => !false) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity palette false L.eqIndex 3 L.eqArity

/-- The right identity with its two ports. -/
def identity : PaletteFormalBoundary palette (fun _ : Fin 2 => !true) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity palette true L.idIndex 2 L.idArity

/-- The rung `B` with its two ports. -/
def rung : PaletteFormalBoundary palette (fun _ : Fin 2 => !false) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity palette false L.bIndex 2 L.bArity

/-- The equality boundary has value one on equal triples and zero otherwise. -/
theorem equality_value (x : Fin 3 → Fin d) :
    L.equality.sourceValue x = if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0 := by
  rw [equality, PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue]
  exact L.eqTable x

/-- The identity boundary has value one on equal pairs and zero otherwise. -/
theorem identity_value (x : Fin 2 → Fin d) :
    L.identity.sourceValue x = if x 0 = x 1 then 1 else 0 := by
  rw [identity, PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue]
  exact L.idTable x

/-- The rung boundary has value `B`. -/
theorem rung_value (x : Fin 2 → Fin d) : L.rung.sourceValue x = B (x 0) (x 1) := by
  rw [rung, PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue]
  exact L.bTable x

/-- A corolla boundary without circles is circle free. -/
theorem corolla_safe {n : ℕ} {side : Bool} (D : PaletteFormalBoundary palette (fun _ : Fin n => side))
    (circles : D.gadget.shape.circles = 0) : CircleFreeVertexBoundary D :=
  ⟨D.uniform_boundaryVertexEnded, circles⟩

/-- The equality boundary is circle free. -/
theorem equality_safe : CircleFreeVertexBoundary L.equality :=
  corolla_safe _ (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _)

/-- The identity boundary is circle free. -/
theorem identity_safe : CircleFreeVertexBoundary L.identity :=
  corolla_safe _ (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _)

/-- The rung boundary is circle free. -/
theorem rung_safe : CircleFreeVertexBoundary L.rung :=
  corolla_safe _ (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _)

/-- A rail vertex: `eq3` with its last leg passed through a right identity.
Its ports are the identity's free end, then the two other legs of `eq3`. -/
def rail := L.equality.attachTwoPortAtLast L.identity (by decide)

/-- The rung with both ends passed through right identities. -/
def paddedRung :=
  (L.rung.attachTwoPortAtLast L.identity (by decide)).attachTwoPortAtLast L.identity (by decide)

/-- Summing against the indicator of `y` evaluates at `y`. -/
theorem sum_delta (f : Fin d → K) (y : Fin d) :
    ∑ x : Fin d, f x * (if x = y then 1 else 0) = f y := by
  simp

/-- The rail has value one on equal triples and zero otherwise. -/
theorem rail_value (x : Fin 3 → Fin d) :
    L.rail.sourceValue x = if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0 := by
  rw [rail, PaletteFormalBoundary.sourceValue_attachTwoPortAtLast]
  simp only [PaletteFormalBoundary.twoPortLastContract, equality_value, identity_value]
  simp only [Fin.cons_zero, Fin.cons_one]
  rw [show (fun z : Fin d => (if (Fin.snoc (Fin.tail x) z : Fin 3 → Fin d) 0 = (Fin.snoc (Fin.tail x) z : Fin 3 → Fin d) 1 ∧
      (Fin.snoc (Fin.tail x) z : Fin 3 → Fin d) 1 = (Fin.snoc (Fin.tail x) z : Fin 3 → Fin d) 2 then (1 : K) else 0) *
      (if z = x 0 then 1 else 0)) = fun z => (if x 1 = x 2 ∧ x 2 = z then (1 : K) else 0) * (if z = x 0 then 1 else 0) from
    funext fun z => rfl]
  rw [sum_delta]
  split_ifs <;> grind

/-- The rung with one identity attached has the transposed value of `B`. -/
theorem rungOnce_value (x : Fin 2 → Fin d) :
    (L.rung.attachTwoPortAtLast L.identity (by decide)).sourceValue x = B (x 1) (x 0) := by
  rw [PaletteFormalBoundary.sourceValue_attachTwoPortAtLast]
  simp only [PaletteFormalBoundary.twoPortLastContract, identity_value, rung_value, Fin.cons_zero,
    Fin.cons_one]
  simp [Fin.snoc, Fin.tail]

/-- The padded rung has value `B`. -/
theorem paddedRung_value (x : Fin 2 → Fin d) : L.paddedRung.sourceValue x = B (x 0) (x 1) := by
  rw [paddedRung, PaletteFormalBoundary.sourceValue_attachTwoPortAtLast]
  simp only [PaletteFormalBoundary.twoPortLastContract, identity_value, rungOnce_value, Fin.cons_zero,
    Fin.cons_one]
  simp [Fin.snoc, Fin.tail]

/-- One rail vertex carrying the padded rung on its rail leg. Ports: the
rung's free end, then the rail's identity end and its free `eq3` leg. -/
def railRung := L.rail.attachTwoPortAtLast L.paddedRung (by decide)

/-- The rail with a rung has value `B (x 2) (x 0)` when `x 1 = x 2`, and zero otherwise. -/
theorem railRung_value (x : Fin 3 → Fin d) :
    L.railRung.sourceValue x = (if x 1 = x 2 then B (x 2) (x 0) else 0) := by
  rw [railRung, PaletteFormalBoundary.sourceValue_attachTwoPortAtLast]
  simp only [PaletteFormalBoundary.twoPortLastContract, rail_value, paddedRung_value]
  simp [Fin.snoc, Fin.tail]
  by_cases h : x 1 = x 2 <;> simp [h]

/-- The rotated rail has value one on equal triples and zero otherwise. -/
theorem rail_rotate_value (x : Fin 3 → Fin d) :
    L.rail.rotate.sourceValue x = if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0 := by
  rw [PaletteFormalBoundary.sourceValue_rotate]
  simp only [rotateBoundaryTensorLinear, LinearMap.coe_mk, AddHom.coe_mk, rail_value,
    Function.comp_apply]
  have r0 : finRotate (2 + 1) 0 = 1 := rfl
  have r1 : finRotate (2 + 1) 1 = 2 := rfl
  have r2 : finRotate (2 + 1) 2 = 0 := rfl
  simp only [r0, r1, r2]
  split_ifs <;> grind

/-- The two rails joined by one rung. -/
def joined := (L.railRung.juxtapose L.rail.rotate).closeAdjacentCanonical
  (5 : Fin 6) (0 : Fin 6) (4 : Fin 6) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)

/-- The joined boundary has value `B (o 1) (o 2)` when `o 0 = o 1` and `o 2 = o 3`, and zero
    otherwise. -/
theorem joined_value (o : Fin (6 - 2) → Fin d) :
    L.joined.sourceValue o = if o 0 = o 1 ∧ o 2 = o 3 then B (o 1) (o 2) else 0 := by
  rw [joined, PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  change contractBoundaryPair (L.railRung.juxtapose L.rail.rotate).sourceValue
    (wrapPairFirst 4) (wrapPairSecond 4)
    (o ∘ SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      (wrapPairFirst 4) (wrapPairSecond 4) (wrapPair_distinct 4)) = _
  rw [wrapPair_contract_value]
  simp only [PaletteFormalBoundary.sourceValue_juxtapose, juxtaposeBoundaryTensor]
  have hleft (z : Fin d) : (Fin.cons z (Fin.snoc o z) ∘ Fin.castAdd 3 : Fin 3 → Fin d) =
      ![z, o 0, o 1] := by
    funext i
    fin_cases i <;> rfl
  have hright (z : Fin d) : (Fin.cons z (Fin.snoc o z) ∘ Fin.natAdd 3 : Fin 3 → Fin d) =
      ![o 2, o 3, z] := by
    funext i
    fin_cases i <;> rfl
  simp only [hleft, hright, railRung_value, rail_rotate_value]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  by_cases h1 : o 0 = o 1 <;> by_cases h2 : o 2 = o 3 <;> simp [h1, h2]

/-- **The rung block**: ports `x, y` on the left shore and `v, u` on the
right shore, in boundary order; value `[u = x] [y = v] B(x, y)`. -/
def rungBlock : PaletteFormalBoundary palette ![true, true, !true, !true] :=
  L.joined.rotate.rotate.rotate.relabelColour (by
    funext i
    fin_cases i <;> rfl)

/-- The rung block has value `B (a 0) (a 1)` when `a 3 = a 0` and `a 1 = a 2`, and zero otherwise. -/
theorem rungBlock_value (a : Fin 4 → Fin d) :
    L.rungBlock.sourceValue a = if a 3 = a 0 ∧ a 1 = a 2 then B (a 0) (a 1) else 0 := by
  rw [rungBlock, PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotate]
  simp only [rotateBoundaryTensorLinear, LinearMap.coe_mk, AddHom.coe_mk,
    PaletteFormalBoundary.sourceValue_rotate]
  rw [joined_value]
  rfl

/-- The rung block is circle free. -/
theorem rungBlock_safe : CircleFreeVertexBoundary L.rungBlock := by
  have rail : CircleFreeVertexBoundary L.rail :=
    CircleFreeVertexBoundary.attachTwoPortAtLast _ _ _ L.equality_safe L.identity_safe
  have padded : CircleFreeVertexBoundary L.paddedRung :=
    CircleFreeVertexBoundary.attachTwoPortAtLast _ _ _
      (CircleFreeVertexBoundary.attachTwoPortAtLast _ _ _ L.rung_safe L.identity_safe) L.identity_safe
  have railRung : CircleFreeVertexBoundary L.railRung :=
    CircleFreeVertexBoundary.attachTwoPortAtLast _ _ _ rail padded
  have joined : CircleFreeVertexBoundary L.joined :=
    CircleFreeVertexBoundary.closeAdjacentCanonical _ _ _ _ _ _ _ _ _ _
      (CircleFreeVertexBoundary.juxtapose _ _ railRung (CircleFreeVertexBoundary.rotate _ rail))
  exact CircleFreeVertexBoundary.relabelColour _ _
    (CircleFreeVertexBoundary.rotate _ (CircleFreeVertexBoundary.rotate _
      (CircleFreeVertexBoundary.rotate _ joined)))

/-- A single rung with both ports on the left shore. -/
def start : PaletteFormalBoundary palette (fun _ : Fin 2 => true) :=
  L.rung.relabelColour rfl

/-- **The ladder** with `n + 1` rungs. -/
def ladder : ℕ → PaletteFormalBoundary palette (fun _ : Fin 2 => true)
  | 0 => L.start
  | n + 1 => L.rungBlock.applyLastPair (ladder n)

/-- The ladder of `n + 1` parallel rows has value `B(a₀, a₁) ^ (n + 1)`. -/
theorem ladder_value (n : ℕ) (a : Fin 2 → Fin d) :
    (L.ladder n).sourceValue a = B (a 0) (a 1) ^ (n + 1) := by
  induction n generalizing a with
  | zero =>
    simp only [ladder, start, PaletteFormalBoundary.sourceValue_relabelColour, rung_value, zero_add,
      pow_one]
  | succ n ih =>
    have split : a = ![a 0, a 1] := by
      funext i
      fin_cases i <;> rfl
    rw [split, ladder, PaletteFormalBoundary.sourceValue_applyLastPair]
    have block (u v : Fin d) : L.rungBlock.sourceValue ![a 0, a 1, v, u] =
        if u = a 0 ∧ a 1 = v then B (a 0) (a 1) else 0 := by
      rw [rungBlock_value]
      rfl
    simp only [block, ih]
    have inner (u : Fin d) : ∑ v : Fin d, B (![u, v] 0) (![u, v] 1) ^ (n + 1) *
        (if u = a 0 ∧ a 1 = v then B (a 0) (a 1) else 0) =
        if u = a 0 then B (a 0) (a 1) ^ (n + 1) * B (a 0) (a 1) else 0 := by
      by_cases hu : u = a 0
      · subst hu
        simp
      · simp [hu]
    simp only [inner]
    simp [pow_succ]

/-- The ladder has no closed circles. -/
theorem ladder_circles (n : ℕ) : (L.ladder n).gadget.shape.circles = 0 := by
  induction n with
  | zero => exact L.rung_safe.2
  | succ n ih =>
    rw [ladder, PaletteFormalBoundary.applyLastPair_circles _ _ L.rungBlock_safe.1, ih, L.rungBlock_safe.2]

end LadderData




end SymPlGH.Hardness.Sorted.HolantLadder
