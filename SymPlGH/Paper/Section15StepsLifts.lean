module

public import SymPlGH.Paper.Section15StepsLiftsBase

/-!
# Section 15.11, groups D5 and D6: the strings returning to a place, the padding, the host and the lift

With lists adjoined (`KindCharts`, `KindCharts.Realisable`), `𝒩 = F.Tup sort` is the list algebra,
`c` a place with its projection `p_c` (`place`), and a string `T` of legs (`List Bool`) has the space
`𝒩 ⊗ T` with the two actions `adjLeft`, `adjRight` of `𝒩` through the passages of the coarse label
wires (`KindCharts.strCarrier`).

* `returning`: the projection `l(p_c) r(p_c)` onto the string `T^c` returning to the place.
* `PassageOnRange`: a passage of a label wire `D` through the range of a projection `Π`: a unitary
  from `D ⊗ Π` onto `Π ⊗ D` that is natural for the copying of `D` and carries its unit `𝟙`.
* `FinePasses`: **a wire that the fine classes pass** (Lemma 15.39): realisable passages of the
  fine wires of both sides through `T^c`, commuting with the two actions, with the Yang–Baxter
  relation with the passage of Lemma 15.26, and a nonzero transparent vector (the seed).
* `strAppendEquiv`, `padded`, `padMap`: the padded string `T⁺ = (V T Vᵛ)^c` and the padding
  `f⁺ = 1 ⊗ f ⊗ 1` of a map between strings with lists adjoined, the list being carried past the
  first leg by its passage.
* `legM`, `legH`, `hostAt`: the legs `M = l(p_c)(𝒩 ⊗ V)`, `H = r(p_c)(𝒩 ⊗ Vᵛ)` and the host
  `E = (V Vᵛ)^c` at the place.
* `bothSides_statement`: the statement of Lemma 15.39 at these objects; `placesFull_statement`,
  `paddingFaithful_statement`: the two parts of Lemma 15.40.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-! ### Strings returning to a place -/

/-- **The projection onto the string `T^c` returning to the place**: `l(p_c) r(p_c)` on `𝒩 ⊗ T`. -/
abbrev returning (pc : G → ℂ) (T : List Bool) : Matrix (G × strType q T) (G × strType q T) ℂ :=
  returnProj F sort (K.strCarrier T) pc

/-- The string returning to the place is cut by a projection of `𝒩 ⊗ T`: `(l(p) r(p))² = l(p) r(p)`
when `p p = p`. -/
theorem returning_idem (pc : G → ℂ) (T : List Bool) (hp : F.frameProd sort pc pc = pc) :
    returning K sort pc T * returning K sort pc T = returning K sort pc T := by
  unfold returning returnProj
  calc adjLeft F sort pc * adjRight F sort (K.strCarrier T) pc * (adjLeft F sort pc * adjRight F sort (K.strCarrier T) pc)
      = adjLeft F sort pc * (adjRight F sort (K.strCarrier T) pc * adjLeft F sort pc) *
          adjRight F sort (K.strCarrier T) pc := by simp only [Matrix.mul_assoc]
    _ = adjLeft F sort pc * (adjLeft F sort pc * adjRight F sort (K.strCarrier T) pc) *
          adjRight F sort (K.strCarrier T) pc := by rw [adjLeft_adjRight_comm]
    _ = adjLeft F sort (F.frameProd sort pc pc) * adjRight F sort (K.strCarrier T) (F.frameProd sort pc pc) := by
        rw [adjLeft_mul, adjRight_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hp]

/-- The projection of a string returning to a central place commutes with the two actions. -/
theorem returning_comm (pc : G → ℂ) (T : List Bool)
    (central : ∀ η, F.frameProd sort pc η = F.frameProd sort η pc) (η : G → ℂ) :
    returning K sort pc T * adjLeft F sort η = adjLeft F sort η * returning K sort pc T ∧
      returning K sort pc T * adjRight F sort (K.strCarrier T) η =
        adjRight F sort (K.strCarrier T) η * returning K sort pc T := by
  unfold returning returnProj
  constructor
  · rw [Matrix.mul_assoc, ← adjLeft_adjRight_comm, ← Matrix.mul_assoc, ← adjLeft_mul, central, adjLeft_mul,
      Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← adjRight_mul, ← central, adjRight_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      adjLeft_adjRight_comm]

/-- **A passage of a label wire `D` through the range of a projection `Π`**: it maps `D ⊗ Π` onto
`Π ⊗ D` unitarily, vanishes off `D ⊗ Π`, is natural for the copying of `D` (its blocks restricted to
the range form a magic array) and carries the unit of `D` across. -/
def PassageOnRange {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    (Q : Matrix X X ℂ) (c : Matrix (X × D) (D × X) ℂ) : Prop :=
  cᴴ * c = (1 : Matrix D D ℂ) ⊗ₖ Q ∧ c * cᴴ = Q ⊗ₖ (1 : Matrix D D ℂ) ∧
    (∀ a b, passageBlock c a b * Q = passageBlock c a b ∧ Q * passageBlock c a b = passageBlock c a b) ∧
    (∀ x a b, passageBlock c a x * passageBlock c b x = if a = b then passageBlock c a x else 0) ∧
    (∀ a, ∑ x, passageBlock c a x = Q) ∧ (∀ x, ∑ a, passageBlock c a x = Q)

/-- The fine wires of the two sides, with their charts on the boundary of the palette and the
passage of the fine classes of rows through those of columns (Lemma 15.26). -/
structure FineWires (R : ResiduePalette Pr) where
  SL : Type
  SR : Type
  [fL : Fintype SL]
  [dL : DecidableEq SL]
  [fR : Fintype SR]
  [dR : DecidableEq SR]
  wordL : WordChart R SL
  wordR : WordChart R SR
  /-- The passage of the fine classes of rows through those of columns. -/
  cross : Matrix (SR × SL) (SL × SR) ℂ

attribute [instance] FineWires.fL FineWires.dL FineWires.fR FineWires.dR

variable (Fw : FineWires R)

/-- **The left action of the list algebra as a map** `𝒩 ⊗ (𝒩 ⊗ Y) → 𝒩 ⊗ Y`. -/
def leftActMap (Y : Type) [Fintype Y] [DecidableEq Y] : Matrix (G × Y) (G × (G × Y)) ℂ :=
  Matrix.of fun x w => adjLeft F sort (Pi.single w.1 1) x w.2

/-- **The right action of the list algebra as a map** `(𝒩 ⊗ Y) ⊗ 𝒩 → 𝒩 ⊗ Y`, through the passage `P` of the
list wire through `Y`. -/
def rightActMap {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) : Matrix (G × Y) ((G × Y) × G) ℂ :=
  Matrix.of fun x w => adjRight F sort P (Pi.single w.2 1) x w.1

/-- **A wire that the fine classes pass**, at the string `T` returning to the place `p_c`
(Lemma 15.39): realisable passages `c_L`, `c_R` of the fine wires of rows and of columns through
`T^c`, passages on the range that commute with the two actions of the list algebra, satisfy the
Yang–Baxter relation with the passage of the fine classes of rows through those of columns, and
have a nonzero transparent vector in `T^c`. -/
structure FinePasses (pc : G → ℂ) (T : List Bool) where
  cL : Matrix ((G × strType q T) × Fw.SL) (Fw.SL × (G × strType q T)) ℂ
  cR : Matrix ((G × strType q T) × Fw.SR) (Fw.SR × (G × strType q T)) ℂ
  realL : ((K.listChart sort).tensor (K.legString T)).tensor Fw.wordL |>.Realisable
    (Fw.wordL.tensor ((K.listChart sort).tensor (K.legString T))) cLᴴ
  realR : ((K.listChart sort).tensor (K.legString T)).tensor Fw.wordR |>.Realisable
    (Fw.wordR.tensor ((K.listChart sort).tensor (K.legString T))) cRᴴ
  onRangeL : PassageOnRange (returning K sort pc T) cL
  onRangeR : PassageOnRange (returning K sort pc T) cR
  /-- The blocks of the passages are self-adjoint: their entries are orthogonal projections (15.g). -/
  blocks_hermL : ∀ a b, (passageBlock cL a b)ᴴ = passageBlock cL a b
  blocks_hermR : ∀ a b, (passageBlock cR a b)ᴴ = passageBlock cR a b
  /-- The passages of the fine wires of rows and of columns through the list wire (the inverse of the
  passages of the lists through the fine wires). -/
  ρL : Matrix (G × Fw.SL) (Fw.SL × G) ℂ
  ρR : Matrix (G × Fw.SR) (Fw.SR × G) ℂ
  /-- The two actions of the list algebra commute with the passages, the fine classes passing the list by `ρ`. -/
  actionsL : CommutesPass (successiveCarrierPassage ρL cL) cL (leftActMap sort (strType q T)) ∧
    CommutesPass (successiveCarrierPassage cL ρL) cL (rightActMap sort (K.strCarrier T))
  actionsR : CommutesPass (successiveCarrierPassage ρR cR) cR (leftActMap sort (strType q T)) ∧
    CommutesPass (successiveCarrierPassage cR ρR) cR (rightActMap sort (K.strCarrier T))
  /-- The Yang–Baxter relation with the passage of the fine classes through each other. -/
  braid : ProbeHalfBraid Fw.cross cL cR
  seed : G × strType q T → ℂ
  seed_mem : returning K sort pc T *ᵥ seed = seed
  seed_ne : seed ≠ 0
  seed_transparentL : Transparent cL seed
  seed_transparentR : Transparent cR seed

/-! ### The padding, the legs and the host at a place -/

/-- The space of two strings side by side is the space of their concatenation. -/
def strAppendEquiv : (T T' : List Bool) → strType q (T ++ T') ≃ strType q T × strType q T'
  | [], _ => (Equiv.punitProd _).symm
  | _ :: T, T' => (Equiv.prodCongr (Equiv.refl _) (strAppendEquiv T T')).trans (Equiv.prodAssoc _ _ _).symm

/-- The padded string `V T Vᵛ`. -/
abbrev padded (T : List Bool) : List Bool := true :: (T ++ [false])

/-- The coordinates of the padded string: `V ⊗ T ⊗ Vᵛ`. -/
def paddedEquiv (T : List Bool) : strType q (padded T) ≃ Fin q × (strType q T × Fin q) :=
  Equiv.prodCongr (Equiv.refl _) ((strAppendEquiv T [false]).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _)))

/-- **The padding `f⁺ = 1 ⊗ f ⊗ 1`** of a map `f : 𝒩 ⊗ T → 𝒩 ⊗ T'` that commutes with the two
actions: the list is carried past the first leg `V` by its passage, `f` acts on `𝒩 ⊗ T`, the list is
carried back, and the result is cut to the padded strings returning to the place. -/
def padMap (pc : G → ℂ) {T T' : List Bool} (f : Matrix (G × strType q T') (G × strType q T) ℂ) :
    Matrix (G × strType q (padded T')) (G × strType q (padded T)) ℂ :=
  let P := F.framePassage (K.legCarrier true) sort
  let core : Matrix (G × (Fin q × (strType q T' × Fin q))) (G × (Fin q × (strType q T × Fin q))) ℂ :=
    Matrix.of fun a b => ∑ v, ∑ v', ∑ z, ∑ z', star (P (v, z) (a.1, a.2.1)) *
      f (z, a.2.2.1) (z', b.2.2.1) * (if a.2.2.2 = b.2.2.2 then 1 else 0) * P (v', z') (b.1, b.2.1) *
        (if v = v' then 1 else 0)
  returning K sort pc (padded T') *
    (core.submatrix (fun a : G × strType q (padded T') => (a.1, paddedEquiv T' a.2))
      (fun b : G × strType q (padded T) => (b.1, paddedEquiv T b.2))) *
      returning K sort pc (padded T)

/-- **The leg `M = l(p_c)(𝒩 ⊗ V)`** at the place, as a projection. -/
abbrev legM (pc : G → ℂ) : Matrix (G × Fin q) (G × Fin q) ℂ := adjLeft F sort pc

/-- **The leg `H = r(p_c)(𝒩 ⊗ Vᵛ)`** at the place, as a projection. -/
abbrev legH (pc : G → ℂ) : Matrix (G × Fin q) (G × Fin q) ℂ := adjRight F sort (K.legCarrier false) pc

/-- **The host `E = (V Vᵛ)^c`** at the place, as a projection. -/
abbrev hostAt (pc : G → ℂ) : Matrix (G × strType q [true, false]) (G × strType q [true, false]) ℂ :=
  returning K sort pc [true, false]

/-! ### The statements of Lemmas 15.39 and 15.40 -/

/-- **Lemma 15.39 (the other numbering, the other side, and both sides)**: with the lists of both
coarse label wires adjoined, at every place `c = (𝔩, 𝔯)` (the place projection of the distinguished
classes at the two numbers) every string returning to the place is a wire that the fine classes
pass. -/
def bothSides_statement (rsup : F.X false) (csup : F.X true) : Prop :=
  ∀ (lnum rnum : Fin N) (_ : sort lnum = false) (_ : sort rnum = true) (T : List Bool),
    ∀ (a : F.X (sort lnum)) (b : F.X (sort rnum)), HEq a rsup → HEq b csup →
      Nonempty (FinePasses K sort Fw (place F sort lnum rnum a b) T)

/-- **Lemma 15.40, first part (every place of a list is full)**: on `𝒩 ⊗ V` and on `𝒩 ⊗ Vᵛ`,
`tr(l(p_c) r(k)) = m τ(k)` and `tr(r(p_c) l(k)) = m τ(k)` for every `k`, `τ(k)` the trace of the left
multiplication by `k` on the list algebra and `m` the size of a fine class pair. -/
def placesFull_statement (pc : G → ℂ) (m : ℂ) : Prop :=
  ∀ (b : Bool) (k : G → ℂ),
    (adjLeft (Y := Fin q) F sort pc * adjRight F sort (K.legCarrier b) k).trace =
        m * (listLeft F sort k).trace ∧
      (adjRight F sort (K.legCarrier b) pc * adjLeft (Y := Fin q) F sort k).trace = m * (listLeft F sort k).trace

/-- **Lemma 15.40, second part (the padding is faithful)**: a map between strings with lists
adjoined that commutes with the two actions and whose padding at the place vanishes is zero. -/
def paddingFaithful_statement (pc : G → ℂ) : Prop :=
  ∀ (T T' : List Bool) (f : Matrix (G × strType q T') (G × strType q T) ℂ),
    (∀ η, f * adjLeft F sort η = adjLeft F sort η * f) →
    (∀ η, f * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T') η * f) →
    padMap K sort pc f = 0 → f = 0

end SymPlGH.Paper.Section15Steps
