module

public import SymPlGH.Paper.Section14PlusDiscRotSidesHalfGen
public import SymPlGH.Paper.Section14PlusDiscFamilyRotEntries

/-!
# The letter entries of the sides and the seams of the map of a rotated form (Section 14.10, Lemma 14.47)

Every letter of the identities of the sources of the sides and of the layer of the sides of the expansion of the map of
a rotated form has one entry of one letter (`LetterPart.ext rotOneTag`): its image in the disc with the seams, read by
`extMapOne`, is given by a path to a part of the disc and a letter there (`rotSidesSym`):

* the letter `u` of the dual port `t`: the letter `u` of the cup of the wrap `t` (as `rotCupKey`);
* the source of a side and the current after all the ports: the reader variable of the inclusion of the side;
* the current after the ports from the `m`-th on, `1 ≤ m < n`: the reader variable of the inclusion of the seam `m`;
* the current entering the transport and the target of the side: the output leg of the adjoint of the side.

`rotSidesEntries` lists them (through `idxEntries`, the letter `(ℓ, p)` numbered by `Nat.pair ℓ p`); they are apart
in the leaves of the expansion (`rotSidesEntries_inv`), covering the leaves of the identities of the sources of the
sides and of the layer of the sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝑊" => Cat.plusProgram ws

/-! ## The images in the disc -/

/-- A target in the disc: a path to a part, a leaf in it and a letter there. -/
abbrev DiscTarget := List Step × ℕ × ℕ

/-- **The image of the letter `u` of the dual port `t`**: the letter `u` of the cup of the wrap `t` (the last wrap for a
number past the ports). -/
def rotSidesPI {α β : Type} (oR : Option α) (oL : Option β) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (n : ℕ) (t u : ℕ) : DiscTarget :=
  (rotWrapPath oR oL ss (min t (n - 1)) ++ [Step.compL, Step.tens_r], 2 * u, 0)

/-- The path to the disc inside the wrap `m - 1`, the seam `m`. -/
def rotSeamPath {α β : Type} (oR : Option α) (oL : Option β) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (m : ℕ) : List Step :=
  rotWrapPath oR oL ss (m - 1) ++ [Step.compR, Step.compR, Step.tens_r, Step.tens_l]

/-- The path to the disc inside all the wraps. -/
def rotBottomPath {α β : Type} (oR : Option α) (oL : Option β) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (n : ℕ) : List Step :=
  [Step.compL] ++ inclPre oR ++ inclPre oL ++ seamInnerSteps ss n

/-- **The image of the segment `m` of the current of the right side**: the reader variable of its inclusion (`m = 0`),
of the inclusion of the seam `m` (`1 ≤ m < n`), the output leg of its adjoint (`m ≥ n`); without a right side, the
first cup letter. -/
def rotSideSIR {α : Type} (oR : Option α) (oL : Option (RotSide P))
    (ss : List (Option (RotSide P) × Option (RotSide P))) (n m : ℕ) : DiscTarget :=
  match oR with
  | none => (rotWrapPath oR oL ss 0 ++ [Step.compL, Step.tens_r], 0, 0)
  | some _ =>
      if m = 0 then ([Step.compL, Step.compL, Step.tens_l], 0, 1)
      else if m < n then
        (rotSeamPath oR oL ss m ++ inclPre (ss.getD (m - 1) (none, none)).2 ++
          inclPre (ss.getD (m - 1) (none, none)).2 ++ inclPre (ss.getD (m - 1) (none, none)).1 ++
          [Step.compL, Step.tens_l], 0, 1)
      else (rotBottomPath oR oL ss n ++ inclPre oL ++ [Step.compL, Step.tens_l], 4, 0)

/-- **The image of the segment `m` of the current of the left side**, as `rotSideSIR`. -/
def rotSideSIL {β : Type} (oR : Option (RotSide P)) (oL : Option β)
    (ss : List (Option (RotSide P) × Option (RotSide P))) (n m : ℕ) : DiscTarget :=
  match oL with
  | none => (rotWrapPath oR oL ss 0 ++ [Step.compL, Step.tens_r], 0, 0)
  | some _ =>
      if m = 0 then ([Step.compL] ++ inclPre oR ++ [Step.compL, Step.tens_r], 0, 1)
      else if m < n then
        (rotSeamPath oR oL ss m ++ inclPre (ss.getD (m - 1) (none, none)).2 ++ [Step.compL, Step.tens_r], 0, 1)
      else (rotBottomPath oR oL ss n ++ [Step.compL, Step.tens_r], 4, 0)

/-- The currents of a side: the current of the wire of its source and of the wire of its target. -/
def sideCurs (o : Option (RotSide P)) : Option (ℕ × ℕ) :=
  o.map fun sp => ((sp.incl.src.headD (0, false)).1, (sp.adj.tgt.headD (0, false)).1)

/-- **The entries of the letters of a part**, the letter `(ℓ, p)` numbered `Nat.pair ℓ p`, with the target `tgt`. -/
def sidePartEntries (W : WordProgram) (s : CExpr P.R.signature) (o : ℕ) (tgt : ℕ × ℕ → DiscTarget) :
    List LetterEntry :=
  idxEntries o (leafCount s) (((leavesFrom s o).map fun e => pieceLets W e.2).sum)
    (fun x => if x.2 < lettersOfLeaf W s o x.1 then some (Nat.pair x.1 x.2) else none)
    (fun j => tgt (Nat.unpair j))

/-- The dual ports of the map of a rotated form. -/
def rotQp (cJ : List Item × List Item) : List (ℕ × Bool) := dualPorts (Cat.ports ws cJ.1)

/-- The leaf of the layer of the sides, the expansion standing at the leaf `o`. -/
def rotSidesLeafB (oR oL : Option (RotSide P)) (cJ : List Item × List Item) (o : ℕ) : ℕ :=
  o + leafCount (CExpr.tensor (sidesSrcE Cat ws (sideCurs oR) (sideCurs oL)) (Cat.cupPorts ws (rotQp Cat ws cJ)))

/-- **The targets of the letters of the sides and the seams.** -/
def rotSidesSym (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (cJ : List Item × List Item) (o : ℕ) : ℕ × ℕ → DiscTarget :=
  rotSidesImg Cat ws (rotSidesPI oR oL ss (rotQp Cat ws cJ).length)
    (rotSideSIR oR oL ss (rotQp Cat ws cJ).length) (rotSideSIL oR oL ss (rotQp Cat ws cJ).length)
    (rotQp Cat ws cJ) (sideCurs oR) (sideCurs oL) o (rotSidesLeafB Cat ws oR oL cJ o)

/-- **The letter entries of the sides and the seams of the map of a rotated form**, its expansion standing at the leaf
`o`: one entry for every letter of the identities of the sources of the sides and of the layer of the sides. -/
def rotSidesEntries : Option (RotSide P) → Option (RotSide P) → List (Option (RotSide P) × Option (RotSide P)) →
    (List Item × List Item) → (List Item × List Item) → (List Item × List Item) → (List Item × List Item) →
    (List Item × List Item) → ℕ → List LetterEntry := fun oR oL ss cJ _cR _cL _cLt _cRt o =>
  sidePartEntries (𝑊) (sidesSrcE Cat ws (sideCurs oR) (sideCurs oL)) o (rotSidesSym Cat ws oR oL ss cJ o) ++
    sidePartEntries (𝑊) (layerE Cat ws (rotQp Cat ws cJ) (sideCurs oR) (sideCurs oL)) (rotSidesLeafB Cat ws oR oL cJ o)
      (rotSidesSym Cat ws oR oL ss cJ o)

/-! ## The entries and their targets -/

theorem sidePartEntries_one {W : WordProgram} {s : CExpr P.R.signature} {o : ℕ} {tgt : ℕ × ℕ → DiscTarget}
    {e : LetterEntry} (he : e ∈ sidePartEntries W s o tgt) :
    ∃ x : ℕ × ℕ, x.2 < lettersOfLeaf W s o x.1 ∧
      e = partL (tgt x).1 x.1 (.ext rotOneTag [x.2, (tgt x).2.1, (tgt x).2.2]) := by
  obtain ⟨x, j, hj, rfl⟩ := idxEntries_one he
  split_ifs at hj with h
  obtain rfl := Option.some.inj hj
  exact ⟨x, h, by rw [Nat.unpair_pair]⟩

theorem sidePartEntries_mem {W : WordProgram} {s : CExpr P.R.signature} {o : ℕ} {tgt : ℕ × ℕ → DiscTarget}
    {x : ℕ × ℕ} (hlo : o ≤ x.1) (hhi : x.1 < o + leafCount s) (hx : x.2 < lettersOfLeaf W s o x.1) :
    partL (tgt x).1 x.1 (.ext rotOneTag [x.2, (tgt x).2.1, (tgt x).2.2]) ∈ sidePartEntries W s o tgt := by
  have hb : x.2 < ((leavesFrom s o).map fun e => pieceLets W e.2).sum := by
    refine lt_of_lt_of_le hx ?_
    unfold lettersOfLeaf
    cases hf : (leavesFrom s o).find? (fun e => e.1 = x.1) with
    | none => simp
    | some e =>
        simp only [Option.map_some, Option.getD_some]
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some hf, rfl⟩)
  have := idxEntries_mem (o := o) (nLeaves := leafCount s) (bound := ((leavesFrom s o).map fun e => pieceLets W e.2).sum)
    (idx := fun x => if x.2 < lettersOfLeaf W s o x.1 then some (Nat.pair x.1 x.2) else none)
    (tgt := fun j => tgt (Nat.unpair j)) (x := x) (j := Nat.pair x.1 x.2) (by simp [hx]) hlo hhi hb
  unfold sidePartEntries
  rw [Nat.unpair_pair] at this
  exact this

variable {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

theorem sidePartEntries_inv (hext : ∀ o p dl dp x, extCov o rotOneTag [p, dl, dp] x → x = (o, p))
    (W : WordProgram) (s : CExpr P.R.signature) (o : ℕ) (tgt : ℕ × ℕ → DiscTarget) :
    InvL extCov (sidePartEntries W s o tgt) o (leafCount s) :=
  idxEntries_apart hext _ _ _ _ _

/-- **The entries of the sides and the seams are apart** in the leaves of the identities of the sources of the sides
and of the layer of the sides. -/
theorem rotSidesEntries_inv (hext : ∀ o p dl dp x, extCov o rotOneTag [p, dl, dp] x → x = (o, p))
    (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (cJ cR cL cLt cRt : List Item × List Item) (o : ℕ) :
    InvL extCov (rotSidesEntries Cat ws oR oL ss cJ cR cL cLt cRt o) o
        (leafCount (CExpr.tensor (sidesSrcE Cat ws (sideCurs oR) (sideCurs oL)) (Cat.cupPorts ws (rotQp Cat ws cJ))) +
          leafCount (layerE Cat ws (rotQp Cat ws cJ) (sideCurs oR) (sideCurs oL))) ∧
      ∀ e ∈ rotSidesEntries Cat ws oR oL ss cJ cR cL cLt cRt o, ∀ y, entryCovers extCov e y →
        (o ≤ y.1 ∧ y.1 < o + leafCount (sidesSrcE Cat ws (sideCurs oR) (sideCurs oL))) ∨
        (rotSidesLeafB Cat ws oR oL cJ o ≤ y.1 ∧
          y.1 < rotSidesLeafB Cat ws oR oL cJ o + leafCount (layerE Cat ws (rotQp Cat ws cJ) (sideCurs oR) (sideCurs oL))) := by
  have h1 := sidePartEntries_inv hext (𝑊) (sidesSrcE Cat ws (sideCurs oR) (sideCurs oL)) o
    (rotSidesSym Cat ws oR oL ss cJ o)
  have h2 := sidePartEntries_inv hext (𝑊) (layerE Cat ws (rotQp Cat ws cJ) (sideCurs oR) (sideCurs oL))
    (rotSidesLeafB Cat ws oR oL cJ o) (rotSidesSym Cat ws oR oL ss cJ o)
  have hB : o + leafCount (sidesSrcE Cat ws (sideCurs oR) (sideCurs oL)) ≤ rotSidesLeafB Cat ws oR oL cJ o := by
    simp only [rotSidesLeafB, lc_tensor]; omega
  refine ⟨InvL.append h1 h2 (Or.inl hB) ⟨le_rfl, by simp only [lc_tensor]; omega⟩
    ⟨by omega, by simp only [rotSidesLeafB, lc_tensor]; omega⟩, fun e he y hy => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact Or.inl (h1.2 e he y hy)
  · exact Or.inr (h2.2 e he y hy)

end SymPlGH.Paper.Section14Composite
