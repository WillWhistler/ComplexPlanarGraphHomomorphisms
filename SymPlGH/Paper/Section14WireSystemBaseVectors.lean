module

public import SymPlGH.Paper.Section14StepsSystemHoldsWeights
public import SymPlGH.Paper.Section14StepsRealisableLabels
public import SymPlGH.Paper.Section14StepsSquareClassWire
public import SymPlGH.Evaluation.Odd.Fine.PlacedFrameBank

/-!
# Wire systems with base vectors (Section 14.4)

A wire system `S` for the matrix of the datum, framed at the datum (`S.Framing D`), is completed to a *wire system
with base vectors* by these data and laws.

* **Strings** (`Str`): the empty string, the string of a list of wire types of the system (`lst`), two strings side
  by side (`cat`), and the dual of a string (`dual`, with the transposed arrays and the dual frame). A string has its
  wire type (`Str.wt`: the space and the passages of the two colours) and its frame (`Str.frame`), a wire of the
  datum with charged legs; the empty string is framed by the empty wire (`emptyCWire`).
* **Boxes** (`IsBox`): the zero vectors and the realisable vectors on a string. **Maps of the system** (`IsMap`):
  the zero maps and the realisable maps between strings that commute with the passages of both colours.
* **Base vectors** (`BaseVectors`): on each side a finite list of displacement wires among the wire types, each
  with a base vector; a **base-vector form** (`IsForm`) is `J(β_{N'} ⊗ β_N)` for a map `J` of the system, with
  `N'` a displacement wire of the right side and `N` one of the left, either of which may be absent.
* **Trees** (`Tree`) of a side: readout leaves, equality nodes and crossings by a string; the contour of a tree
  (`Tree.contour`), its value at the colour of its root (`Tree.value`), and the value of a closed tree, summed over
  the colour of the root (`Tree.closedValue`).
* **The laws** (B1)–(B6) (`BaseVectors.Laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsRuns
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

theorem sysEmptyChart_isometry :
    (emptyPacketChart : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ)ᴴ *
      (emptyPacketChart : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ) = 1 := by
  ext u v
  simp [emptyPacketChart, Matrix.mul_apply]

/-- **The identity of the empty string is realisable**: `𝟙^* 𝟙 = n` on the colour wire of a side. -/
theorem empty_unit [Nonempty (Fin q)] {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    (1 : Matrix Unit Unit ℂ) ∈ D.residuePalette.currentCodeMapBank (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → Bool) 0 0 emptyPacketChart emptyPacketChart := by
  have ones := controlWire_ones_current D c
  have adj := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible ones
  have s := D.residuePalette.currentCodeMapBank_series
    (StepsSquareClassWire.cIso (controlWire D c).iso _) ones adj
  have e : (Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ))ᴴ * Matrix.of (fun (_ : Fin q) (_ : Unit) => (1 : ℂ)) =
      ((q : ℕ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply]
  rw [e] at s
  exact SymPlGH.Evaluation.Odd.Fine.bank_of_natCast_smul (Nat.pos_iff_ne_zero.mp Fin.pos') s

/-- **The empty wire**: no legs, the space `ℂ`. -/
def emptyCWire [Nonempty (Fin q)] (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) :
    ChargedWire D Unit where
  len := 0
  word := Fin.elim0
  cur := 0
  chart := emptyPacketChart
  iso := sysEmptyChart_isometry
  unit := empty_unit D lc

variable {D}

/-- **A string of the system**: empty, a list of wire types, two strings side by side, or the dual of a string. -/
inductive Str (T : Type) : Type where
  | nil : Str T
  | lst : List (T × Bool) → Str T
  | cat : Str T → Str T → Str T
  | dual : Str T → Str T

variable {S : WireSystem (blockMatrix D)}

namespace Str

/-- The wire type of a string. -/
def wt : Str S.T → WireType (Fin q)
  | nil => WireType.empty
  | lst l => S.wire l
  | cat a b => WireType.join a.wt b.wt
  | dual a => a.wt.dual

end Str

variable (Fr : S.Framing D) [Nonempty (Fin q)]
  (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)

/-- The frame of a list of wire types: the empty wire for the empty list. -/
def listFrame (Fr : S.Framing D)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) :
    ∀ l : List (S.T × Bool), ChargedWire D (S.wire l).X
  | [] => emptyCWire D lc
  | [p] => Fr.frameOf p
  | p :: q' :: ps => prodC (Fr.frameOf p) (listFrame Fr lc (q' :: ps))

/-- **The frame of a string**: a wire of the datum with charged legs. -/
def Str.frame (Fr : S.Framing D)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) :
    ∀ s : Str S.T, ChargedWire D s.wt.X
  | .nil => emptyCWire D lc
  | .lst l => listFrame Fr lc l
  | .cat a b => prodC (Str.frame Fr lc a) (Str.frame Fr lc b)
  | .dual a => (Str.frame Fr lc a).dual

/-- **A box of the system** on a string: the zero vector or a realisable vector. -/
def IsBox (Fr : S.Framing D)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) (s : Str S.T) (v : s.wt.X → ℂ) : Prop := v = 0 ∨ RealisableVector (Str.frame Fr lc s) v

/-- **A realisable map** between strings, up to a nonzero scalar. -/
def RealisableMap (Fr : S.Framing D)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) (s s' : Str S.T) (J : Matrix s'.wt.X s.wt.X ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ c • J ∈ D.residuePalette.currentCodeMapBank (Str.frame Fr lc s).word (Str.frame Fr lc s').word
    (Str.frame Fr lc s).cur (Str.frame Fr lc s').cur (Str.frame Fr lc s).chart (Str.frame Fr lc s').chart

/-- **A map of the system**: the zero map or a realisable map between strings commuting with the passages of both
colours. -/
def IsMap (Fr : S.Framing D)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) (s s' : Str S.T) (J : Matrix s'.wt.X s.wt.X ℂ) : Prop :=
  (J = 0 ∨ RealisableMap Fr lc s s' J) ∧ (∀ z x, s'.wt.L z x * J = J * s.wt.L z x) ∧
    ∀ yh y, s'.wt.R yh y * J = J * s.wt.R yh y

/-- **The base vectors**: on each side a finite list of displacement wires among the wire types of the system, each
with a base vector. -/
structure BaseVectors (S : WireSystem (blockMatrix D)) where
  KL : Type
  KR : Type
  [finKL : Fintype KL]
  [finKR : Fintype KR]
  dispL : KL → S.T
  dispR : KR → S.T
  baseL : ∀ i, (S.type (dispL i)).X → ℂ
  baseR : ∀ j, (S.type (dispR j)).X → ℂ

namespace BaseVectors

variable (B : BaseVectors S)

/-- The string of an optional displacement wire of the left side. -/
def strL : Option B.KL → Str S.T
  | none => .nil
  | some i => .lst [(B.dispL i, false)]

/-- The string of an optional displacement wire of the right side. -/
def strR : Option B.KR → Str S.T
  | none => .nil
  | some j => .lst [(B.dispR j, false)]

/-- The base vector of an optional displacement wire of the left side (`1` when it is absent). -/
def vecL : ∀ o : Option B.KL, (B.strL o).wt.X → ℂ
  | none => fun _ => 1
  | some i => B.baseL i

/-- The base vector of an optional displacement wire of the right side. -/
def vecR : ∀ o : Option B.KR, (B.strR o).wt.X → ℂ
  | none => fun _ => 1
  | some j => B.baseR j

/-- The string `𝕅' 𝕅` of a base-vector form. -/
def baseStr (oR : Option B.KR) (oL : Option B.KL) : Str S.T := .cat (B.strR oR) (B.strL oL)

/-- The vector `β_{𝕅'} ⊗ β_𝕅` on it. -/
def baseVec (oR : Option B.KR) (oL : Option B.KL) : (B.baseStr oR oL).wt.X → ℂ :=
  fun p => B.vecR oR p.1 * B.vecL oL p.2

/-- **A base-vector form** on a string: `J(β_{𝕅'} ⊗ β_𝕅)` for a map `J` of the system. -/
def IsForm (Fr : S.Framing D)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) (s : Str S.T) (v : s.wt.X → ℂ) : Prop :=
  ∃ (oR : Option B.KR) (oL : Option B.KL) (J : Matrix s.wt.X (B.baseStr oR oL).wt.X ℂ),
    IsMap Fr lc (B.baseStr oR oL) s J ∧ v = J *ᵥ B.baseVec oR oL

/-- **The emitted vector of the left side** of the form `J(β_{𝕅'} ⊗ β_𝕅)`: the base vector `β_𝕅` taken out and its
leg bent to the end of the string by the cup of `𝕅`, a vector on `𝕐 𝕅^∨`. -/
def emittedL (oR : Option B.KR) (i : B.KL) (s : Str S.T) (J : Matrix s.wt.X (B.baseStr oR (some i)).wt.X ℂ) :
    (Str.cat s (Str.dual (B.strL (some i)))).wt.X → ℂ :=
  fun p => ∑ a, J p.1 (a, p.2) * B.vecR oR a

/-- **The emitted vector of the right side**: the base vector `β_{𝕅'}` taken out and its leg bent to the end of the
string, a vector on `𝕐 𝕅'^∨`. -/
def emittedR (j : B.KR) (oL : Option B.KL) (s : Str S.T) (J : Matrix s.wt.X (B.baseStr (some j) oL).wt.X ℂ) :
    (Str.cat s (Str.dual (B.strR (some j)))).wt.X → ℂ :=
  fun p => ∑ b, J p.1 (p.2, b) * B.vecL oL b

end BaseVectors

/-! ## Trees -/

/-- **A tree of one side**: a readout leaf, an equality node joining two trees, or a crossing of the colour wire by
a string, towards a tree. Equality tensors with more legs are nested equality nodes. -/
inductive Tree (K : Type) (T : Type) : Type where
  | read : K → Tree K T
  | node : Tree K T → Tree K T → Tree K T
  | cross : Str T → Tree K T → Tree K T

/-- **The readouts and the passage of a side**: the listed readouts on their strings, and the array by which the
colour of the side passes a string. -/
structure SideData (S : WireSystem (blockMatrix D)) where
  K : Type
  str : K → List (S.T × Bool)
  read : ∀ k, Fin q → (S.wire (str k)).X → ℂ
  pass : ∀ s : Str S.T, Fin q → Fin q → Matrix s.wt.X s.wt.X ℂ

/-- The left side: the listed readouts of the left side and the passages of the left colour. -/
def leftSide (S : WireSystem (blockMatrix D)) : SideData S where
  K := S.RL
  str := S.stringL
  read := S.readL
  pass := fun s => s.wt.L

/-- The right side. -/
def rightSide (S : WireSystem (blockMatrix D)) : SideData S where
  K := S.RR
  str := S.stringR
  read := S.readR
  pass := fun s => s.wt.R

namespace Tree

variable (Sd : SideData S)

/-- **The contour of a tree**: the ends of auxiliary wires met going round it, as a string; a readout leaf on `ℤ`
contributes `ℤ^∨`, its readout being a linear form on `ℤ`; a crossing by `𝕐` contributes the ends of `𝕐` on the near side, the contour of the tree beyond, and the ends of `𝕐` on the far side,
read as `𝕐^∨`. -/
def contour : Tree Sd.K S.T → Str S.T
  | read k => .dual (.lst (Sd.str k))
  | node a b => .cat a.contour b.contour
  | cross s t => .cat s (.cat t.contour (.dual s))

/-- **The value of a tree** at the colour of its root: at a readout leaf the readout at that colour, at an
equality node the product of the two values at the same colour, at a crossing, where the colour changes from `z` on
the side of the root to `x` beyond, the sum over `x` of the entry of `P_{xz}[𝕐]` (`P'_{ŷy}[𝕐]` on the right side)
between the ends on the two sides times the value beyond. -/
def value : ∀ t : Tree Sd.K S.T, Fin q → (t.contour Sd).wt.X → ℂ
  | read k => Sd.read k
  | node a b => fun x p => a.value x p.1 * b.value x p.2
  | cross s t => fun z p => ∑ x, Sd.pass s x z p.1 p.2.2 * t.value x p.2.1

/-- **The value of a closed tree**: the sum over all colours, a vector on its contour. -/
def closedValue (t : Tree Sd.K S.T) : (t.contour Sd).wt.X → ℂ := fun p => ∑ x, t.value Sd x p

end Tree

namespace BaseVectors

variable (B : BaseVectors S)

/-- **(B4)**: every box on a string is a finite sum of base-vector forms. -/
def FormSums (Fr : S.Framing D)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) : Prop :=
  ∀ (s : Str S.T) (v : s.wt.X → ℂ), IsBox Fr lc s v →
    ∃ forms : List (s.wt.X → ℂ), (∀ φ ∈ forms, B.IsForm Fr lc s φ) ∧ v = forms.sum

/-- **The laws (B1)–(B6) of a wire system with base vectors.** -/
structure Laws (Fr : S.Framing D)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) : Prop where
  /-- (B1) every base vector is transparent to the colour of the other side. -/
  B1L : ∀ i yh y, (S.type (B.dispL i)).R yh y *ᵥ B.baseL i = if yh = y then B.baseL i else 0
  B1R : ∀ j z x, (S.type (B.dispR j)).L z x *ᵥ B.baseR j = if z = x then B.baseR j else 0
  /-- (B2) the diagonal block of the own colour sends a base vector to a nonzero constant times a listed readout of
  that side on the dual of its wire. -/
  B2L : ∀ i, ∃ (k : S.RL) (h : S.stringL k = [(B.dispL i, true)]) (c : ℂ), c ≠ 0 ∧ ∀ x,
    (S.type (B.dispL i)).L x x *ᵥ B.baseL i =
      c • cast (congrArg (fun l => (S.wire l).X → ℂ) h) (S.readL k x)
  B2R : ∀ j, ∃ (k : S.RR) (h : S.stringR k = [(B.dispR j, true)]) (c : ℂ), c ≠ 0 ∧ ∀ y,
    (S.type (B.dispR j)).R y y *ᵥ B.baseR j =
      c • cast (congrArg (fun l => (S.wire l).X → ℂ) h) (S.readR k y)
  /-- (B3) every base vector is a box. -/
  B3L : ∀ i, IsBox Fr lc (.lst [(B.dispL i, false)]) (B.baseL i)
  B3R : ∀ j, IsBox Fr lc (.lst [(B.dispR j, false)]) (B.baseR j)
  /-- (B4) every box is a finite sum of base-vector forms. -/
  B4 : B.FormSums Fr lc
  /-- (B5) the emitted vectors of every base-vector form, and their multiples, are boxes. -/
  B5L : ∀ (oR : Option B.KR) (i : B.KL) (s : Str S.T) (J : Matrix s.wt.X (B.baseStr oR (some i)).wt.X ℂ),
    IsMap Fr lc (B.baseStr oR (some i)) s J → ∀ c : ℂ,
      IsBox Fr lc (.cat s (.dual (B.strL (some i)))) (c • B.emittedL oR i s J)
  B5R : ∀ (j : B.KR) (oL : Option B.KL) (s : Str S.T) (J : Matrix s.wt.X (B.baseStr (some j) oL).wt.X ℂ),
    IsMap Fr lc (B.baseStr (some j) oL) s J → ∀ c : ℂ,
      IsBox Fr lc (.cat s (.dual (B.strR (some j)))) (c • B.emittedR j oL s J)
  /-- (B6) the value of a closed tree of either side is a box. -/
  B6L : ∀ t : Tree S.RL S.T, IsBox Fr lc (t.contour (leftSide S)) (t.closedValue (leftSide S))
  B6R : ∀ t : Tree S.RR S.T, IsBox Fr lc (t.contour (rightSide S)) (t.closedValue (rightSide S))

end BaseVectors

end SymPlGH.Paper.StepsSystemBV
