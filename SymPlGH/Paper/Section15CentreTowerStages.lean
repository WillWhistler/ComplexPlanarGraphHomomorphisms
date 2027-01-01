module

public import SymPlGH.Paper.Section15CentreTowerBase
public import SymPlGH.Paper.Section15ReferenceExtension
public import SymPlGH.Evaluation.Frames.CableBraid
public import SymPlGH.Core.ProbeHalfBraidCableNaturality

/-!
# The tower of a reference extended by copies of a passed algebra

Let `(X₀, m₀, η₀)` be a special dagger Frobenius reference in the standard form, `E₀` a passed
algebra of it with a passage `s` of the algebra through itself (`CentreTowerData.self`), and a family
of letters `ℓ₀ a` of the reference, each with a passage `t a` through the passed algebra. If `s`
satisfies the Yang–Baxter relation, and each `t a` braids with `s`, the reference can be extended by
the passed algebra any number of times (`CentreTowerData.stage`): the stage `n + 1` is the extension
of the stage `n` by the algebra (`CentreStage.succ`), the letters pass the new copy by `t a`, and the
algebra passes it by `s`. The Yang–Baxter relations move up the tower because a half-braid of two
passages through a joint code is the product of the two half-braids (`ProbeHalfBraid.jointPass`).

Each stage carries
* the column chain from the base reference (`CentreStage.chain`), the composite of the column maps
  `x ↦ x ⊗ ηN` of the extensions;
* for each copy `i` of the algebra, the **summand column** `summand i`: the cup of the algebra, with
  one leg at the copy `i` and the other leg sent into a host `H` by a fixed map `emb : H ← N`, and the
  unit of the reference elsewhere (`CentreStage.mark` at the stage where the copy is added);
* for each copy `i`, the **wire column** `wire i`: the cup with one leg at the copy `i` and the other
  leg free (the next copy, once the stage is extended);
* for two copies `i ≠ j`, the **equality element** `equal i j`: the cup with its legs at the copies
  `i` and `j`, the unit elsewhere;
* the **numbering projection** `numbering`: the product over all pairs `i < j` of `1 - L(equal i j)`,
  the left multiplications of the reference.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

/-- The passage of a passed algebra through itself, as a square matrix on `N × N`. -/
def selfMat {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    {E : PassedAlgebra m η} (P : LetterPassage E E.toLetter) : Matrix (E.N × E.N) (E.N × E.N) ℂ := P.cN

/-- **The data of a tower of extensions of a reference by a passed algebra**: a reference in the
standard form, a passed algebra `E₀` with a passage `self` through itself satisfying the Yang–Baxter
relation, letters `ℓ₀ a` with passages `pass a` through the algebra braiding with `self`, and a map
`emb` of the algebra into a host `H`. -/
structure CentreTowerData where
  X₀ : Type
  [fin₀ : Fintype X₀]
  [dec₀ : DecidableEq X₀]
  m₀ : Matrix X₀ (X₀ × X₀) ℂ
  η₀ : Matrix X₀ Unit ℂ
  laws₀ : SpecialDaggerFrobeniusMatrix m₀ η₀ 1
  std₀ : ∀ a, (η₀ᴴ * a) () () = (frobeniusLeftAction m₀ a).trace
  /-- The passed algebra and its passage through the reference. -/
  E₀ : PassedAlgebra m₀ η₀
  [nonempty : Nonempty E₀.N]
  /-- The passage of the algebra through itself. -/
  self : LetterPassage E₀ E₀.toLetter
  /-- The Yang–Baxter relation of the passage of the algebra through itself. -/
  selfYB : MatrixPassNatural (successiveCablePassage self.cN self.cN)
    (successiveCablePassage self.cN self.cN) self.cN
  /-- The letters. -/
  L : Type
  ℓ₀ : L → ReferenceLetter m₀ η₀
  /-- The passages of the letters through the algebra. -/
  pass : ∀ a, LetterPassage E₀ (ℓ₀ a)
  /-- The passages of a letter through two copies of the algebra braid with `self`. -/
  passYB : ∀ a, MatrixPassNatural (successiveCablePassage (pass a).cN (pass a).cN)
    (successiveCablePassage (pass a).cN (pass a).cN) self.cN
  /-- The passage of the algebra through itself is symmetric. -/
  self_sq : selfMat self * selfMat self = 1
  /-- The product of the algebra is commutative for its passage through itself. -/
  mul_self : E₀.mN * selfMat self = E₀.mN
  /-- The host: a designated letter, and the map of the algebra into it. -/
  host : L
  emb : Matrix (ℓ₀ host).Y E₀.N ℂ

attribute [instance] CentreTowerData.fin₀ CentreTowerData.dec₀ CentreTowerData.nonempty

namespace CentreTowerData

variable (D : CentreTowerData)

/-- The coordinates of the passed algebra. -/
abbrev N : Type := D.E₀.N

/-- The coordinates of the host. -/
abbrev H : Type := (D.ℓ₀ D.host).Y

/-- The cup of the passed algebra, `mNᴴ ηN`. -/
def cup : Matrix (D.N × D.N) Unit ℂ := D.E₀.mNᴴ * D.E₀.ηN

/-- The cup with its second leg in the host, `(1 ⊗ emb) mNᴴ ηN`. -/
def hostCup : Matrix (D.N × D.H) Unit ℂ := ((1 : Matrix D.N D.N ℂ) ⊗ₖ D.emb) * D.cup

end CentreTowerData

/-- **A stage of the tower with `n` copies of the algebra**: a reference in the standard form with
the column chain from the base reference, the passage of the algebra through it with the laws of a
passed algebra and the Yang–Baxter relation with `self`, the passages of the letters with the laws
of letters and the Yang–Baxter relation with their passages through the algebra, and for every
copy the summand column, the wire column and the equality elements. -/
structure CentreStage (D : CentreTowerData) (n : ℕ) where
  X : Type
  [fin : Fintype X]
  [dec : DecidableEq X]
  m : Matrix X (X × X) ℂ
  η : Matrix X Unit ℂ
  laws : SpecialDaggerFrobeniusMatrix m η 1
  std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace
  chain : ColChain D.m₀ D.η₀ m η
  /-- The passage of the algebra through the reference. -/
  ρ : Matrix (D.N × X) (X × D.N) ℂ
  ρu : ρᴴ * ρ = 1
  ρu' : ρ * ρᴴ = 1
  passMul : MatrixPassNatural ρ (successiveCablePassage ρ ρ) mᴴ
  natMul : MatrixPassNatural ρᴴ (successiveCablePassage ρᴴ ρᴴ) D.E₀.mNᴴ
  natUnit : MatrixPassNatural unitCarrierPassage ρᴴ D.E₀.ηN
  refUnit : MatrixPassNatural unitCarrierPassage ρ η
  selfBraid : MatrixPassNatural (successiveCablePassage ρ D.self.cN) (successiveCablePassage D.self.cN ρ) ρ
  /-- The passages of the letters through the reference. -/
  c : ∀ a, Matrix ((D.ℓ₀ a).Y × X) (X × (D.ℓ₀ a).Y) ℂ
  cu : ∀ a, (c a)ᴴ * c a = 1
  cu' : ∀ a, c a * (c a)ᴴ = 1
  natRef : ∀ a, MatrixPassNatural (c a) (successiveCablePassage (c a) (c a)) mᴴ
  unitRef : ∀ a, MatrixPassNatural unitCarrierPassage (c a) η
  natLetter : ∀ a, MatrixPassNatural (c a)ᴴ (successiveCablePassage (c a)ᴴ (c a)ᴴ) (D.ℓ₀ a).μᴴ
  unitLetter : ∀ a, MatrixPassNatural unitCarrierPassage (c a)ᴴ (D.ℓ₀ a).v
  letterBraid : ∀ a, MatrixPassNatural (successiveCablePassage (c a) (D.pass a).cN)
    (successiveCablePassage (D.pass a).cN (c a)) ρ
  /-- The summand columns: the cup with one leg at a copy and the other leg in the host. -/
  summand : Fin n → Matrix (X × D.H) Unit ℂ
  /-- The wire columns: the cup with one leg at a copy and the other leg free. -/
  wire : Fin n → Matrix (X × D.N) Unit ℂ
  /-- The equality elements: the cup with its legs at two copies. -/
  equal : Fin n → Fin n → Matrix X Unit ℂ

attribute [instance] CentreStage.fin CentreStage.dec

namespace CentreStage

variable {D : CentreTowerData} {n : ℕ} (A : CentreStage D n)

/-- The passed algebra of the stage. -/
abbrev E : PassedAlgebra A.m A.η where
  N := D.N
  mN := D.E₀.mN
  ηN := D.E₀.ηN
  lawsN := D.E₀.lawsN
  stdN := D.E₀.stdN
  ρ := A.ρ
  ρu := A.ρu
  ρu' := A.ρu'
  passMul := A.passMul
  natMul := A.natMul
  natUnit := A.natUnit
  refUnit := A.refUnit

/-- The letters of the stage. -/
def letter (a : D.L) : ReferenceLetter A.m A.η where
  Y := (D.ℓ₀ a).Y
  c := A.c a
  cu := A.cu a
  cu' := A.cu' a
  natRef := A.natRef a
  unitRef := A.unitRef a
  μ := (D.ℓ₀ a).μ
  v := (D.ℓ₀ a).v
  laws := (D.ℓ₀ a).laws
  natLetter := A.natLetter a
  unitLetter := A.unitLetter a

/-- The passage of the algebra through its copy at the stage. -/
def selfPass : LetterPassage A.E A.E.toLetter where
  cN := D.self.cN
  cu := D.self.cu
  cu' := D.self.cu'
  natMul := D.self.natMul
  natUnit := D.self.natUnit
  natLetter := D.self.natLetter
  unitLetter := D.self.unitLetter
  braid := A.selfBraid

/-- The passages of the letters through the copy of the algebra at the stage. -/
def letterPass (a : D.L) : LetterPassage A.E (A.letter a) where
  cN := (D.pass a).cN
  cu := (D.pass a).cu
  cu' := (D.pass a).cu'
  natMul := (D.pass a).natMul
  natUnit := (D.pass a).natUnit
  natLetter := (D.pass a).natLetter
  unitLetter := (D.pass a).unitLetter
  braid := A.letterBraid a

/-- The column chain of an extension, `x ↦ x ⊗ ηN`. -/
def extChain : ColChain A.m A.η A.E.extMul A.E.extUnit where
  K := A.E.extK
  mul := A.E.extK_mul
  unit := A.E.extK_unit
  star := A.E.extK_star
  c := Fintype.card D.N
  c_ne := haveI : Nonempty A.E.N := D.nonempty; A.E.card_ne_zero
  iso := A.E.extK_iso

/-- **The half-braid of a successive passage**: if two passages satisfy the cable form of the
Yang–Baxter relation with a third, so does their successive passage. -/
theorem successive_braid {Y P₁ P₂ Q : Type} [Fintype Y] [DecidableEq Y] [Fintype P₁] [DecidableEq P₁]
    [Fintype P₂] [DecidableEq P₂] [Fintype Q] [DecidableEq Q]
    {C₁ : Matrix (Q × P₁) (P₁ × Q) ℂ} {C₂ : Matrix (Q × P₂) (P₂ × Q) ℂ}
    {R₁ : Matrix (Y × P₁) (P₁ × Y) ℂ} {R₂ : Matrix (Y × P₂) (P₂ × Y) ℂ} {S : Matrix (Y × Q) (Q × Y) ℂ}
    (h₁ : MatrixPassNatural (successiveCablePassage R₁ S) (successiveCablePassage S R₁) C₁)
    (h₂ : MatrixPassNatural (successiveCablePassage R₂ S) (successiveCablePassage S R₂) C₂) :
    MatrixPassNatural (successiveCablePassage (successiveCablePassage R₁ R₂) S)
      (successiveCablePassage S (successiveCablePassage R₁ R₂)) (successiveCablePassage C₁ C₂) :=
  (probeHalfBraid_iff_cableNatural _ _ _).mp
    (SymPlGH.Evaluation.Frames.ProbeHalfBraid.jointPass
      ((probeHalfBraid_iff_cableNatural _ _ _).mpr h₁) ((probeHalfBraid_iff_cableNatural _ _ _).mpr h₂))

/-- The summand column of the copy added at a stage: the unit of the stage, with the cup of the
algebra on the new copy and the host. -/
def mark : Matrix ((A.X × D.N) × D.H) Unit ℂ :=
  Matrix.of fun xah _ => A.η xah.1.1 () * D.hostCup (xah.1.2, xah.2) ()

/-- The wire column of the copy added at a stage: the unit of the stage, with the cup of the
algebra on the new copy and the free leg. -/
def newWire : Matrix ((A.X × D.N) × D.N) Unit ℂ :=
  Matrix.of fun xab _ => A.η xab.1.1 () * D.cup (xab.1.2, xab.2) ()

/-- **The algebra of the marks**: the stage opened by the host, the product
`(m ⊗ μ_host)(1 ⊗ c_hostᴴ ⊗ 1)` on `X × H`. -/
def markMul : Matrix (A.X × D.H) ((A.X × D.H) × (A.X × D.H)) ℂ :=
  openedMul A.m (A.c D.host)ᴴ (D.ℓ₀ D.host).μ

/-- The unit of the algebra of the marks, `η ⊗ v_host`. -/
def markUnit : Matrix (A.X × D.H) Unit ℂ := columnTensor A.η (D.ℓ₀ D.host).v

/-- **The algebra of the marks is a special dagger Frobenius algebra.** -/
theorem markMul_laws : SpecialDaggerFrobeniusMatrix A.markMul A.markUnit 1 :=
  (A.letter D.host).opened_laws A.laws

/-- **The algebra of the marks is in the standard form** when the host algebra is. -/
theorem markMul_std (stdH : ∀ a, ((D.ℓ₀ D.host).vᴴ * a) () () = (frobeniusLeftAction (D.ℓ₀ D.host).μ a).trace)
    (a : Matrix (A.X × D.H) Unit ℂ) :
    (A.markUnitᴴ * a) () () = (frobeniusLeftAction A.markMul a).trace :=
  (A.letter D.host).opened_std A.laws A.std stdH a

/-- **The next stage**: the extension by the algebra, with the letters passing the new copy by their
passages through the algebra and the algebra passing it by `self`. -/
def succ : CentreStage D (n + 1) where
  X := A.X × D.N
  m := A.E.extMul
  η := A.E.extUnit
  laws := A.E.ext_laws A.laws
  std := A.E.ext_std A.laws A.std
  chain := A.chain.comp A.extChain
  ρ := extLetterPass A.ρ D.self.cN
  ρu := (A.E.extend A.E A.selfPass).ρu
  ρu' := (A.E.extend A.E A.selfPass).ρu'
  passMul := (A.E.extend A.E A.selfPass).passMul
  natMul := (A.E.extend A.E A.selfPass).natMul
  natUnit := (A.E.extend A.E A.selfPass).natUnit
  refUnit := (A.E.extend A.E A.selfPass).refUnit
  selfBraid := successive_braid A.selfBraid D.selfYB
  c a := extLetterPass (A.c a) (D.pass a).cN
  cu a := ((A.letter a).extend (A.letterPass a)).cu
  cu' a := ((A.letter a).extend (A.letterPass a)).cu'
  natRef a := ((A.letter a).extend (A.letterPass a)).natRef
  unitRef a := ((A.letter a).extend (A.letterPass a)).unitRef
  natLetter a := ((A.letter a).extend (A.letterPass a)).natLetter
  unitLetter a := ((A.letter a).extend (A.letterPass a)).unitLetter
  letterBraid a := successive_braid (A.letterBraid a) (D.passYB a)
  summand := Fin.lastCases A.mark fun i => (A.E.extK ⊗ₖ (1 : Matrix D.H D.H ℂ)) * A.summand i
  wire := Fin.lastCases A.newWire fun i => (A.E.extK ⊗ₖ (1 : Matrix D.N D.N ℂ)) * A.wire i
  equal := Fin.lastCases (Fin.lastCases A.E.extUnit A.wire)
    fun i => Fin.lastCases (A.wire i) fun j => A.E.extK * A.equal i j

variable (D) in
/-- **The base stage**: the base reference with no copy of the algebra. -/
def zero : CentreStage D 0 where
  X := D.X₀
  m := D.m₀
  η := D.η₀
  laws := D.laws₀
  std := D.std₀
  chain := ColChain.refl D.m₀ D.η₀
  ρ := D.E₀.ρ
  ρu := D.E₀.ρu
  ρu' := D.E₀.ρu'
  passMul := D.E₀.passMul
  natMul := D.E₀.natMul
  natUnit := D.E₀.natUnit
  refUnit := D.E₀.refUnit
  selfBraid := D.self.braid
  c a := (D.ℓ₀ a).c
  cu a := (D.ℓ₀ a).cu
  cu' a := (D.ℓ₀ a).cu'
  natRef a := (D.ℓ₀ a).natRef
  unitRef a := (D.ℓ₀ a).unitRef
  natLetter a := (D.ℓ₀ a).natLetter
  unitLetter a := (D.ℓ₀ a).unitLetter
  letterBraid a := (D.pass a).braid
  summand := Fin.elim0
  wire := Fin.elim0
  equal := Fin.elim0

/-- **The numbering projection of a stage**: the product over all pairs `i < j` of copies of
`1 - L(equal i j)`, in the left multiplications of the stage. -/
def numbering : Matrix A.X A.X ℂ :=
  (((List.finRange n).product (List.finRange n)).filter fun ij => decide (ij.1 < ij.2)).map
    (fun ij => 1 - frobeniusLeftAction A.m (A.equal ij.1 ij.2)) |>.prod

@[simp] theorem succ_X : (A.succ).X = (A.X × D.N) := rfl
@[simp] theorem succ_m : (A.succ).m = A.E.extMul := rfl
@[simp] theorem succ_η : (A.succ).η = A.E.extUnit := rfl
@[simp] theorem succ_ρ : (A.succ).ρ = extLetterPass A.ρ D.self.cN := rfl
@[simp] theorem succ_c (a : D.L) : (A.succ).c a = extLetterPass (A.c a) (D.pass a).cN := rfl
@[simp] theorem succ_chain_K : (A.succ).chain.K = A.E.extK * A.chain.K := rfl

@[simp] theorem succ_summand_last : (A.succ).summand (Fin.last n) = A.mark := by
  simp only [succ, Fin.lastCases_last]

@[simp] theorem succ_summand_castSucc (i : Fin n) :
    (A.succ).summand i.castSucc = (A.E.extK ⊗ₖ (1 : Matrix D.H D.H ℂ)) * A.summand i := by
  simp only [succ, Fin.lastCases_castSucc]

@[simp] theorem succ_wire_last : (A.succ).wire (Fin.last n) = A.newWire := by
  simp only [succ, Fin.lastCases_last]

@[simp] theorem succ_wire_castSucc (i : Fin n) :
    (A.succ).wire i.castSucc = (A.E.extK ⊗ₖ (1 : Matrix D.N D.N ℂ)) * A.wire i := by
  simp only [succ, Fin.lastCases_castSucc]

@[simp] theorem succ_equal_castSucc_castSucc (i j : Fin n) :
    (A.succ).equal i.castSucc j.castSucc = A.E.extK * A.equal i j := by
  simp only [succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]

@[simp] theorem succ_equal_castSucc_last (i : Fin n) :
    (A.succ).equal i.castSucc (Fin.last n) = A.wire i := by
  simp only [succ, Fin.lastCases_castSucc, Fin.lastCases_last]

@[simp] theorem succ_equal_last_castSucc (j : Fin n) :
    (A.succ).equal (Fin.last n) j.castSucc = A.wire j := by
  simp only [succ, Fin.lastCases_last, Fin.lastCases_castSucc]

@[simp] theorem succ_equal_last_last : (A.succ).equal (Fin.last n) (Fin.last n) = A.E.extUnit := by
  simp only [succ, Fin.lastCases_last, Fin.lastCases_last]

end CentreStage

namespace CentreTowerData

variable (D : CentreTowerData)

/-- **The stage with `n` copies of the algebra**: the base reference extended `n` times. -/
def stage : (n : ℕ) → CentreStage D n
  | 0 => CentreStage.zero D
  | n + 1 => (stage n).succ

@[simp] theorem stage_zero : D.stage 0 = CentreStage.zero D := rfl
@[simp] theorem stage_succ (n : ℕ) : D.stage (n + 1) = (D.stage n).succ := rfl

end CentreTowerData

end SymPlGH.Paper.Section15
