module

public import SymPlGH.Paper.Section14StepsSquareRange
public import SymPlGH.Paper.Section14StepsOtherColour
public import SymPlGH.Paper.Section14StepsRealisable
public import SymPlGH.Paper.Section14StepsFiveWireCharged

/-!
# Wire systems for a Hadamard matrix and their entrance identities (Section 14.4, printed form)

The colours of both sides are indexed by `ι`. An **auxiliary wire type** (`WireType`) is a finite set `X` of
basis vectors with the passage `L z x` of the left colour and the passage `R ŷ y` of the right colour, both
arrays of orthogonal projections with sum `I` in every row and column (`WireType.IsPassed`, (W2)). Its
**dual** (`WireType.dual`) has the transposed arrays; two wire types side by side form a **string**
(`WireType.join`, the colour passes the first wire and then the second); the empty string is `WireType.empty`.

A **readout** of the left side on a wire `Z` is a family of linear forms `k_x` (`k x : Z.X → ℂ`) that absorbs
the passage of its own colour and lets the other colour slide (14.readout) (`IsReadoutL`); a readout of the
right side is defined with the sides exchanged (`IsReadoutR`). The passage of the right colour through the
left colour wire is `P'_{ŷy} = StepsOtherColour.Pp C 1 1 ŷ y`, that of the left colour through the right colour
wire is `P_{zx} = StepsSquareRange.Pab C 1 1 z x`.

* `WireSystem C`: finitely many wire types, closed under duals, each passed by both colours (W2) and running
  from `1` to `1` (W3, `StepsRuns.RunsFrom C L R 1 1`), and listed readouts of each side on strings (W4),
  with the unit readouts; `C` is a complex Hadamard matrix of order `n ≥ 1` (W1).
* `HoldsWeights`: class wires with forms `v_{j,x}`, the strings `𝕏_f` of the weights with their readouts
  `k_f`, and boxes `s_j`, `w_f`, `e` satisfying the entrance identities (E1)–(E4).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns
open scoped Kronecker ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **An auxiliary wire type**: a finite basis with the passages of the two colours. -/
structure WireType (ι : Type) where
  X : Type
  [fin : Fintype X]
  [dec : DecidableEq X]
  /-- The passage of the left colour, `L z x`. -/
  L : ι → ι → Matrix X X ℂ
  /-- The passage of the right colour, `R ŷ y`. -/
  R : ι → ι → Matrix X X ℂ

attribute [instance] WireType.fin WireType.dec

namespace WireType

/-- (W2) for one wire type: both passages are arrays of orthogonal projections with sum `I` in every row
and column. -/
def IsPassed (W : WireType ι) : Prop :=
  SymPlGH.Paper.StepsSquareRange.PassageArray W.L ∧ SymPlGH.Paper.StepsSquareRange.PassageArray W.R

/-- **The dual wire type**, with the transposed arrays: `P_{zx}[𝕏^∨] λ = λ ∘ P_{xz}[𝕏]`. -/
def dual (W : WireType ι) : WireType ι where
  X := W.X
  L z x := (W.L x z)ᵀ
  R yh y := (W.R y yh)ᵀ

/-- **Two wire types side by side**: the colour passes the first and then the second. -/
def join (W₁ W₂ : WireType ι) : WireType ι where
  X := W₁.X × W₂.X
  L z x := ∑ x₁, W₁.L x₁ x ⊗ₖ W₂.L z x₁
  R yh y := ∑ y₁, W₁.R y₁ y ⊗ₖ W₂.R yh y₁

/-- **The empty string**, passed by doing nothing. -/
def empty : WireType ι where
  X := Unit
  L z x := if z = x then 1 else 0
  R yh y := if yh = y then 1 else 0

/-- **A string** of wire types, as one wire type: the wires side by side, the empty string for `[]`. -/
def string : List (WireType ι) → WireType ι
  | [] => empty
  | [W] => W
  | W :: V :: Ws => join W (string (V :: Ws))

/-- **The dual string**: the dual space of the string with the transposed arrays (the reversed list of the
duals, its tensor factors read in the order of the string). -/
def dualString (Ws : List (WireType ι)) : WireType ι := (string Ws).dual

end WireType

variable (C : Matrix ι ι ℂ)

/-- **A readout of the left side** on a wire `Z` (14.readout): `k_z ∘ P_{zx}[Z] = [x = z] k_x` and
`P'_{ŷy} ∘ k = k ∘ P'_{ŷy}[Z]`. The form `k_x` is `ζ ↦ ∑_μ k x μ ζ μ`. -/
def IsReadoutL (Z : WireType ι) (k : ι → Z.X → ℂ) : Prop :=
  (∀ z x, k z ᵥ* Z.L z x = if x = z then k x else 0) ∧
  ∀ yh y, StepsOtherColour.Pp C 1 1 yh y * Matrix.of k = Matrix.of k * Z.R yh y

/-- **A readout of the right side** on a wire `Z`: `l_ŷ ∘ P'_{ŷy}[Z] = [y = ŷ] l_y` and
`P_{zx} ∘ l = l ∘ P_{zx}[Z]`. -/
def IsReadoutR (Z : WireType ι) (l : ι → Z.X → ℂ) : Prop :=
  (∀ yh y, l yh ᵥ* Z.R yh y = if y = yh then l y else 0) ∧
  ∀ z x, SymPlGH.Paper.StepsSquareRange.Pab C 1 1 z x * Matrix.of l = Matrix.of l * Z.L z x

/-- **A wire system** for `C` (Section 14.4): finitely many wire types (the base types `type t` and their duals,
so that the set is closed under duals) with listed readouts of each side on strings of them, subject to
(W1)–(W4). A wire type of the system is indexed by `(t, b)`, `b = true` for the dual. -/
structure WireSystem where
  /-- The index set of the base wire types. -/
  T : Type
  [finT : Fintype T]
  /-- The base wire types. -/
  type : T → WireType ι
  /-- The listed readouts of the left side, on strings of wire types. -/
  RL : Type
  [finRL : Fintype RL]
  stringL : RL → List (T × Bool)
  readL : ∀ i, ι → (WireType.string ((stringL i).map fun p => if p.2 then (type p.1).dual else type p.1)).X → ℂ
  /-- The listed readouts of the right side. -/
  RR : Type
  [finRR : Fintype RR]
  stringR : RR → List (T × Bool)
  readR : ∀ i, ι → (WireType.string ((stringR i).map fun p => if p.2 then (type p.1).dual else type p.1)).X → ℂ
  /-- (W1) `C` is a complex Hadamard matrix of order `n ≥ 1`. -/
  W1 : C.IsHadamard ∧ 0 < Fintype.card ι
  /-- (W2) every base wire type is passed by both colours (the duals follow, `WireType.isPassed_dual`). -/
  W2 : ∀ t, (type t).IsPassed
  /-- (W3) every base wire type runs from `1` to `1` (the duals follow, `WireType.runsFrom_dual'`). -/
  W3 : ∀ t, RunsFrom C (type t).L (type t).R 1 1
  /-- (W4) the listed readouts satisfy (14.readout). -/
  W4L : ∀ i, IsReadoutL C _ (readL i)
  W4R : ∀ i, IsReadoutR C _ (readR i)
  /-- The unit readouts are listed. -/
  unitL : ∃ i, stringL i = [] ∧ ∀ x u, readL i x u = 1
  unitR : ∃ i, stringR i = [] ∧ ∀ y u, readR i y u = 1

/-- The half-degree before `j`: `p(1) = h`, `p(j) = j - 1` otherwise. -/
def prevHalf (h j : ℕ) : ℕ := if j = 1 then h else j - 1

variable {C}

/-- The wire type of an index `(t, b)`: the base type, or its dual. -/
def WireSystem.wt (S : WireSystem C) (p : S.T × Bool) : WireType ι :=
  if p.2 then (S.type p.1).dual else S.type p.1

/-- The wire of a list of indices of wire types. -/
abbrev WireSystem.wire (S : WireSystem C) (l : List (S.T × Bool)) : WireType ι := WireType.string (l.map S.wt)

/-- The dual of the wire of a list. -/
abbrev WireSystem.dualWire (S : WireSystem C) (l : List (S.T × Bool)) : WireType ι := (S.wire l).dual

open SymPlGH.Paper.StepsFiveWire SymPlGH.TwoSorted in
/-- **A framing of a wire system** at a framed product datum `D`: every base wire type is a wire of `D` with
charged legs (the range of a projection realisable at the currents of its legs, with its isometric chart). -/
structure WireSystem.Framing {l r₀ : ℕ} {P : Presentation l r₀} {Rp : ResiduePalette P} (S : WireSystem C)
    (D : FramedProductData P Rp) where
  frame : ∀ t, ChargedWire D (S.type t).X

open SymPlGH.Paper.StepsFiveWire SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator in
/-- **Two charged wires side by side**: the strings and the currents one after the other, the ordered product
chart. -/
def prodC {l r₀ : ℕ} {P : Presentation l r₀} {Rp : ResiduePalette P} {D : FramedProductData P Rp}
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (V : ChargedWire D X)
    (W : ChargedWire D Y) : ChargedWire D (X × Y) where
  len := V.len + W.len
  word := Fin.append V.word W.word
  cur := Fin.append V.cur W.cur
  chart := orderedProductChart V.chart W.chart
  iso := orderedProductChart_isometry V.chart W.chart V.iso W.iso
  unit := by
    have h := D.residuePalette.currentCodeMapBank_parallel V.unit W.unit
    rwa [one_kronecker_one] at h

namespace WireSystem.Framing

open SymPlGH.Paper.StepsFiveWire SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r₀ : ℕ} {P : Presentation l r₀} {Rp : ResiduePalette P} {S : WireSystem C}
  {D : FramedProductData P Rp} (F : S.Framing D)

/-- The frame of a wire type of the system: that of the base type, or its dual. -/
def frameOf : ∀ p : S.T × Bool, ChargedWire D (S.wt p).X
  | (t, false) => F.frame t
  | (t, true) => (F.frame t).dual

/-- **The frame of a nonempty string**: the frames of its wires side by side. -/
def stringFrame : ∀ l : List (S.T × Bool), l ≠ [] → ChargedWire D (S.wire l).X
  | [p], _ => F.frameOf p
  | p :: q :: ps, _ => prodC (F.frameOf p) (stringFrame (q :: ps) (List.cons_ne_nil _ _))

end WireSystem.Framing

open SymPlGH.Paper.StepsFiveWire SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator in
/-- **A realisable vector** on a charged wire: up to a nonzero scalar, the column of the vector is realisable
from the empty string at the currents of the wire (boxes and their multiples are boxes, (B5)). -/
def RealisableVector {l r₀ : ℕ} {P : Presentation l r₀} {Rp : ResiduePalette P} {D : FramedProductData P Rp}
    {X : Type} [Fintype X] [DecidableEq X] (F : ChargedWire D X) (v : X → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ (Matrix.of fun μ (_ : Unit) => c * v μ) ∈
    D.residuePalette.currentCodeMapBank (Fin.elim0 : Fin 0 → Bool) F.word Fin.elim0 F.cur emptyPacketChart F.chart

open SymPlGH.Paper.StepsFiveWire SymPlGH.TwoSorted in
/-- **A wire system that holds the weights** (Section 14.4, `Holding a weighted Hadamard matrix'), at a framing
`Fr` of the system: the weights of the left side are `fL w` at the degrees `2 jL w`, those of the right side
`fR w` at `2 jR w`; `h` is half the period. The class wires `classL j`, `classR j` (nonempty for
`1 ≤ j ≤ h`) carry the forms `v_{j,x}`, `v'_{j,y}`; the weights are read by listed readouts on their strings
`𝕏_f`; the boxes `s_j`, `w_f`, `e` are realisable vectors on the framed wires and satisfy the entrance identities
(E1)–(E4). The dual components of a box share the space `X` of the wire, so the boxes are typed over the wires;
duality enters through the dual frames of their realisability. -/
structure HoldsWeights {l r₀ : ℕ} {P : Presentation l r₀} {Rp : ResiduePalette P} {D : FramedProductData P Rp}
    (S : WireSystem C) (Fr : S.Framing D) (h : ℕ) {WL WR : Type} (fL : WL → ι → ℂ) (jL : WL → ℕ)
    (fR : WR → ι → ℂ) (jR : WR → ℕ) where
  /-- The class wires of the two sides, by half-degree. -/
  classL : ℕ → List (S.T × Bool)
  classR : ℕ → List (S.T × Bool)
  classL_ne : ∀ j, 1 ≤ j → classL j ≠ []
  classR_ne : ∀ j, 1 ≤ j → classR j ≠ []
  /-- Their forms `v_{j,x}`, `v'_{j,y}`. -/
  formL : ∀ j, ι → (S.wire (classL j)).X → ℂ
  formR : ∀ j, ι → (S.wire (classR j)).X → ℂ
  /-- The listed readouts of the weights (their strings are the strings `𝕏_f`), on nonempty strings. -/
  readWL : WL → S.RL
  readWR : WR → S.RR
  readWL_ne : ∀ w, S.stringL (readWL w) ≠ []
  readWR_ne : ∀ w, S.stringR (readWR w) ≠ []
  /-- The weights are at half-degrees `1 ≤ j ≤ h`. -/
  jL_mem : ∀ w, 1 ≤ jL w ∧ jL w ≤ h
  jR_mem : ∀ w, 1 ≤ jR w ∧ jR w ≤ h
  h_pos : 1 ≤ h
  /-- The boxes `s_j` on `𝕐_j 𝕐_1^∨ 𝕐_{p(j)}^∨`. -/
  splitL : ∀ j, (WireType.join (S.wire (classL j))
    (WireType.join (S.wire (classL 1)) (S.wire (classL (prevHalf h j))))).X → ℂ
  splitR : ∀ j, (WireType.join (S.wire (classR j))
    (WireType.join (S.wire (classR 1)) (S.wire (classR (prevHalf h j))))).X → ℂ
  /-- The boxes `w_f` on `𝕐_j^∨ 𝕏_f`. -/
  boxWL : ∀ w, (WireType.join (S.wire (classL (jL w))) (S.wire (S.stringL (readWL w)))).X → ℂ
  boxWR : ∀ w, (WireType.join (S.wire (classR (jR w))) (S.wire (S.stringR (readWR w)))).X → ℂ
  /-- The box `e` on `𝕐'_1 𝕐_1`. -/
  boxE : (WireType.join (S.wire (classR 1)) (S.wire (classL 1))).X → ℂ
  /-- The boxes are realisable vectors on the framed wires. -/
  real_splitL : ∀ j (hj : 1 ≤ j) (hj' : j ≤ h), RealisableVector
    (prodC (Fr.stringFrame (classL j) (classL_ne j hj))
      (prodC (Fr.stringFrame (classL 1) (classL_ne 1 le_rfl)).dual
        (Fr.stringFrame (classL (prevHalf h j)) (classL_ne _ (by
          unfold prevHalf; split_ifs <;> omega))).dual)) (splitL j)
  real_splitR : ∀ j (hj : 1 ≤ j) (hj' : j ≤ h), RealisableVector
    (prodC (Fr.stringFrame (classR j) (classR_ne j hj))
      (prodC (Fr.stringFrame (classR 1) (classR_ne 1 le_rfl)).dual
        (Fr.stringFrame (classR (prevHalf h j)) (classR_ne _ (by
          unfold prevHalf; split_ifs <;> omega))).dual)) (splitR j)
  real_boxWL : ∀ w, RealisableVector
    (prodC (Fr.stringFrame (classL (jL w)) (classL_ne _ (jL_mem w).1)).dual
      (Fr.stringFrame _ (readWL_ne w))) (boxWL w)
  real_boxWR : ∀ w, RealisableVector
    (prodC (Fr.stringFrame (classR (jR w)) (classR_ne _ (jR_mem w).1)).dual
      (Fr.stringFrame _ (readWR_ne w))) (boxWR w)
  real_boxE : RealisableVector
    (prodC (Fr.stringFrame (classR 1) (classR_ne 1 le_rfl)) (Fr.stringFrame (classL 1) (classL_ne 1 le_rfl)))
    boxE
  /-- (E1) `v_{j,x} ∘ P_{xx}[𝕐_j] = v_{j,x}`. -/
  E1L : ∀ j, 1 ≤ j → j ≤ h → ∀ x, formL j x ᵥ* (S.wire (classL j)).L x x = formL j x
  E1R : ∀ j, 1 ≤ j → j ≤ h → ∀ y, formR j y ᵥ* (S.wire (classR j)).R y y = formR j y
  /-- (E2) `(v_{j,x} ⊗ 1 ⊗ 1) s_j = v_{1,x} ⊗ v_{p(j),x}`. -/
  E2L : ∀ j, 1 ≤ j → j ≤ h → ∀ x μ ν,
    ∑ ξ, formL j x ξ * splitL j (ξ, μ, ν) = formL 1 x μ * formL (prevHalf h j) x ν
  E2R : ∀ j, 1 ≤ j → j ≤ h → ∀ y μ ν,
    ∑ ξ, formR j y ξ * splitR j (ξ, μ, ν) = formR 1 y μ * formR (prevHalf h j) y ν
  /-- (E3) `(1 ⊗ k_{f,x}) w_f = f(x) v_{j,x}`. -/
  E3L : ∀ w x μ, ∑ ζ, boxWL w (μ, ζ) * S.readL (readWL w) x ζ = fL w x * formL (jL w) x μ
  E3R : ∀ w y μ, ∑ ζ, boxWR w (μ, ζ) * S.readR (readWR w) y ζ = fR w y * formR (jR w) y μ
  /-- (E4) `(v'_{1,y} ⊗ v_{1,x}) e = C(x, y)^2`. -/
  E4 : ∀ x y, ∑ μ, ∑ ν, formR 1 y μ * formL 1 x ν * boxE (μ, ν) = C x y ^ 2

end SymPlGH.Paper.StepsWireSystem
