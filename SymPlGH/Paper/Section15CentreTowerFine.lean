module

public import SymPlGH.Paper.Section15CentreTowerStages
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCut
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Odd.Fine.FrameCopy
public import SymPlGH.Evaluation.Odd.Fine.RegularStandard

/-!
# The tower of the fine reference extended by copies of the centre

At a component `c` of the fine opening, the fine reference `(Fin c.k, m₀, η₀)` (the compressed
product of the slot resolution with its unit column) is a reference in the standard form, and each
fine strand is a letter of it (`fineStrandLetter`): its compressed passage is unitary, natural
for the coproduct and the unit of the reference, and its inverse is natural for the coordinate
product of the strand and its vector of ones.

A **centre wire** at `c` (`FineCentreWire`) is the native centre read in numbered coordinates
`Fin z`: a special dagger Frobenius algebra in the standard form, its passage through the fine
reference, through itself and the passages of the two strands through it, with the laws of a passed
algebra and the Yang–Baxter relations, and its map into the host of the cut. From a centre wire:

* `FineCentreWire.towerData`: the data of the tower of the fine reference extended by copies of the
  centre;
* `FineCentreWire.centreRef`: the stage with `z` copies, the fine reference extended by `Z^{⊗z}`;
* `FineCentreWire.centreChain`: the column chain of the fine reference into it, read through the
  numbering of its coordinates, a `RefChain` of the slot resolution;
* `FineCentreWire.summandCol i`, `FineCentreWire.equalElt i j`, `FineCentreWire.numbering`: the
  summand column of the copy `i`, the equality element of the copies `i`, `j`, and the numbering
  projection, the product of `1 - L(equalElt i j)` over the pairs `i < j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL}

section FineRef

variable (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- The fine reference of a component: the compressed product of the slot resolution. -/
abbrev fineRefMul : Matrix (Fin c.k) (Fin c.k × Fin c.k) ℂ := d.codeFamily.compMulOf c.sort c.R.ι

/-- The coordinates of the host of the cut: a label of each fine strand. -/
abbrev fineHost (_c : SymPlGH.Evaluation.Odd.Fine.FineCut d) : Type := FineProbeLabel S T true × FineProbeLabel S T false

/-- **A fine strand is a letter of the fine reference**: its compressed passage is unitary and
natural for the coproduct and the unit of the reference, and its inverse is natural for the
coordinate product of the strand and its vector of ones. -/
def fineStrandLetter (p : Bool) : ReferenceLetter (fineRefMul c) c.R.unitCol where
  Y := FineProbeLabel S T p
  c := d.strandPassages c.R p
  cu := (d.codeFamily.compPass_unitary (d.strandCarrier p) c.sort c.R.ι c.R.iso (c.R.comm _)).1
  cu' := (d.codeFamily.compPass_unitary (d.strandCarrier p) c.sort c.R.ι c.R.iso (c.R.comm _)).2
  natRef := compPass_natK c.R _
  unitRef := compPass_unitK c.R _
  μ := (coordinateCopy (C := FineProbeLabel S T p))ᴴ
  v := onesCol (FineProbeLabel S T p)
  laws := coordinateCopy_specialDaggerFrobenius
  natLetter := by
    have h := d.strandCarrier_copyNatural c.R p
    rwa [← conjTranspose_conjTranspose (coordinateCopy (C := FineProbeLabel S T p))] at h
  unitLetter := compPass_unitA c.R _ (d.strandCarrier_rowUnit p)

theorem fineStrandLetter_c (p : Bool) : (fineStrandLetter c p).c = d.strandPassages c.R p := rfl

end FineRef

/-- **A centre wire at a component of the fine opening**: an algebra `(Fin z, mul, unit)` in the
standard form with `z > 0`; its passage `ref` through the fine reference, with the laws of a passed
algebra; its passage `self` through itself, with the laws of a passage of a letter through the
algebra, the Yang–Baxter relation with `ref` and with itself; the passages `strand p` of the fine
strands through it, with the laws of a passage of a letter, the Yang–Baxter relation with the
strand passages and `ref`, and with `self`; and the map `emb` of the algebra into the host. -/
structure FineCentreWire (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) where
  z : ℕ
  z_pos : 0 < z
  mul : Matrix (Fin z) (Fin z × Fin z) ℂ
  unit : Matrix (Fin z) Unit ℂ
  laws : SpecialDaggerFrobeniusMatrix mul unit 1
  std : ∀ a, (unitᴴ * a) () () = (frobeniusLeftAction mul a).trace
  /-- The passage of the centre through the fine reference. -/
  ref : Matrix (Fin z × Fin c.k) (Fin c.k × Fin z) ℂ
  ref_u : refᴴ * ref = 1
  ref_u' : ref * refᴴ = 1
  ref_passMul : MatrixPassNatural ref (successiveCablePassage ref ref) (fineRefMul c)ᴴ
  ref_natMul : MatrixPassNatural refᴴ (successiveCablePassage refᴴ refᴴ) mulᴴ
  ref_natUnit : MatrixPassNatural unitCarrierPassage refᴴ unit
  ref_refUnit : MatrixPassNatural unitCarrierPassage ref c.R.unitCol
  /-- The passage of the centre through itself. -/
  self : Matrix (Fin z × Fin z) (Fin z × Fin z) ℂ
  self_u : selfᴴ * self = 1
  self_u' : self * selfᴴ = 1
  self_natMul : MatrixPassNatural self (successiveCablePassage self self) mulᴴ
  self_natUnit : MatrixPassNatural unitCarrierPassage self unit
  self_natLetter : MatrixPassNatural selfᴴ (successiveCablePassage selfᴴ selfᴴ) mulᴴ
  self_unitLetter : MatrixPassNatural unitCarrierPassage selfᴴ unit
  self_braid : MatrixPassNatural (successiveCablePassage ref self) (successiveCablePassage self ref) ref
  self_YB : MatrixPassNatural (successiveCablePassage self self) (successiveCablePassage self self) self
  self_sq : self * self = 1
  mul_self : mul * self = mul
  /-- The passages of the fine strands through the centre. -/
  strand : ∀ p : Bool, Matrix (FineProbeLabel S T p × Fin z) (Fin z × FineProbeLabel S T p) ℂ
  strand_u : ∀ p, (strand p)ᴴ * strand p = 1
  strand_u' : ∀ p, strand p * (strand p)ᴴ = 1
  strand_natMul : ∀ p, MatrixPassNatural (strand p) (successiveCablePassage (strand p) (strand p)) mulᴴ
  strand_natUnit : ∀ p, MatrixPassNatural unitCarrierPassage (strand p) unit
  strand_natLetter : ∀ p, MatrixPassNatural (strand p)ᴴ
    (successiveCablePassage (strand p)ᴴ (strand p)ᴴ) (coordinateCopy (C := FineProbeLabel S T p))
  strand_unitLetter : ∀ p, MatrixPassNatural unitCarrierPassage (strand p)ᴴ (onesCol (FineProbeLabel S T p))
  strand_braid : ∀ p, MatrixPassNatural (successiveCablePassage (d.strandPassages c.R p) (strand p))
    (successiveCablePassage (strand p) (d.strandPassages c.R p)) ref
  strand_YB : ∀ p, MatrixPassNatural (successiveCablePassage (strand p) (strand p))
    (successiveCablePassage (strand p) (strand p)) self
  /-- The host: a letter of the fine reference, its passage through the centre, and the map of the
  centre into it. -/
  host : ReferenceLetter (fineRefMul c) c.R.unitCol
  hostStrand : Matrix (host.Y × Fin z) (Fin z × host.Y) ℂ
  hostStrand_u : hostStrandᴴ * hostStrand = 1
  hostStrand_u' : hostStrand * hostStrandᴴ = 1
  hostStrand_natMul : MatrixPassNatural hostStrand (successiveCablePassage hostStrand hostStrand) mulᴴ
  hostStrand_natUnit : MatrixPassNatural unitCarrierPassage hostStrand unit
  hostStrand_natLetter : MatrixPassNatural hostStrandᴴ (successiveCablePassage hostStrandᴴ hostStrandᴴ) host.μᴴ
  hostStrand_unitLetter : MatrixPassNatural unitCarrierPassage hostStrandᴴ host.v
  hostStrand_braid : MatrixPassNatural (successiveCablePassage host.c hostStrand)
    (successiveCablePassage hostStrand host.c) ref
  hostStrand_YB : MatrixPassNatural (successiveCablePassage hostStrand hostStrand)
    (successiveCablePassage hostStrand hostStrand) self
  emb : Matrix host.Y (Fin z) ℂ

namespace FineCentreWire

variable {c : SymPlGH.Evaluation.Odd.Fine.FineCut d} (W : FineCentreWire c)

/-- The centre, a passed algebra of the fine reference. -/
def passed : PassedAlgebra (fineRefMul c) c.R.unitCol where
  N := Fin W.z
  mN := W.mul
  ηN := W.unit
  lawsN := W.laws
  stdN := W.std
  ρ := W.ref
  ρu := W.ref_u
  ρu' := W.ref_u'
  passMul := W.ref_passMul
  natMul := W.ref_natMul
  natUnit := W.ref_natUnit
  refUnit := W.ref_refUnit

/-- The passage of the centre through its copy. -/
def selfPass : LetterPassage W.passed W.passed.toLetter where
  cN := W.self
  cu := W.self_u
  cu' := W.self_u'
  natMul := W.self_natMul
  natUnit := W.self_natUnit
  natLetter := W.self_natLetter
  unitLetter := W.self_unitLetter
  braid := W.self_braid

/-- The passages of the fine strands through the centre. -/
def strandPass (p : Bool) : LetterPassage W.passed (fineStrandLetter c p) where
  cN := W.strand p
  cu := W.strand_u p
  cu' := W.strand_u' p
  natMul := W.strand_natMul p
  natUnit := W.strand_natUnit p
  natLetter := by
    have h := W.strand_natLetter p
    rwa [← conjTranspose_conjTranspose (coordinateCopy (C := FineProbeLabel S T p))] at h
  unitLetter := W.strand_unitLetter p
  braid := W.strand_braid p

/-- The passage of the host through the centre. -/
def hostPass : LetterPassage W.passed W.host where
  cN := W.hostStrand
  cu := W.hostStrand_u
  cu' := W.hostStrand_u'
  natMul := W.hostStrand_natMul
  natUnit := W.hostStrand_natUnit
  natLetter := W.hostStrand_natLetter
  unitLetter := W.hostStrand_unitLetter
  braid := W.hostStrand_braid

/-- The letters of the tower: the host (`none`) and the two fine strands. -/
def letters : Option Bool → ReferenceLetter (fineRefMul c) c.R.unitCol
  | none => W.host
  | some p => fineStrandLetter c p

/-- The passages of the letters of the tower through the centre. -/
def letterPasses : ∀ a, LetterPassage W.passed (W.letters a)
  | none => W.hostPass
  | some p => W.strandPass p

theorem letterPasses_YB : ∀ a, MatrixPassNatural (successiveCablePassage (W.letterPasses a).cN (W.letterPasses a).cN)
    (successiveCablePassage (W.letterPasses a).cN (W.letterPasses a).cN) W.self
  | none => W.hostStrand_YB
  | some p => W.strand_YB p

/-- **The data of the tower of the fine reference extended by copies of the centre.** -/
def towerData : CentreTowerData where
  X₀ := Fin c.k
  m₀ := (fineRefMul c)
  η₀ := c.R.unitCol
  laws₀ := c.R.specialDaggerFrobenius
  std₀ := c.R.unitValue_eq_leftTrace
  E₀ := W.passed
  nonempty := ⟨⟨0, W.z_pos⟩⟩
  self := W.selfPass
  selfYB := W.self_YB
  L := Option Bool
  ℓ₀ := W.letters
  pass := W.letterPasses
  passYB := W.letterPasses_YB
  self_sq := W.self_sq
  mul_self := W.mul_self
  host := none
  emb := W.emb

/-- **The centre-refined reference**: the fine reference extended by one copy of the centre for each
of its `z` coordinates. -/
def centreRef : CentreStage W.towerData W.z := W.towerData.stage W.z

/-- The dimension of the centre-refined reference. -/
abbrev refDim : ℕ := Fintype.card W.centreRef.X

/-- The numbering of the coordinates of the centre-refined reference. -/
abbrev refNumbering : Matrix W.centreRef.X (Fin W.refDim) ℂ := finNumbering W.centreRef.X

/-- The product of the centre-refined reference in numbered coordinates. -/
abbrev refMul : Matrix (Fin W.refDim) (Fin W.refDim × Fin W.refDim) ℂ :=
  numberedMul W.refNumbering W.centreRef.m

/-- The unit of the centre-refined reference in numbered coordinates. -/
abbrev refUnit : Matrix (Fin W.refDim) Unit ℂ := numberedUnit W.refNumbering W.centreRef.η

/-- **The column chain of the fine reference into the centre-refined reference**, in numbered
coordinates. -/
def centreChain : RefChain c.R W.refMul W.refUnit :=
  W.centreRef.chain.toRefChain c.R W.centreRef.laws W.centreRef.std finNumbering_iso finNumbering_iso'

/-- **The summand column of the copy `i` of the centre**: the cup of the centre with one leg at the
copy `i` and the other in the host, the unit of the fine reference elsewhere. -/
def summandCol (i : Fin W.z) : Matrix (W.centreRef.X × W.host.Y) Unit ℂ := W.centreRef.summand i

/-- **The equality element of the copies `i` and `j` of the centre**: the cup of the centre with its
legs at the copies `i` and `j`, the unit of the fine reference elsewhere. -/
def equalElt (i j : Fin W.z) : Matrix W.centreRef.X Unit ℂ := W.centreRef.equal i j

/-- **The algebra of the marks**: the centre-refined reference opened by the host. -/
def markMul : Matrix (W.centreRef.X × W.host.Y) ((W.centreRef.X × W.host.Y) × (W.centreRef.X × W.host.Y)) ℂ :=
  W.centreRef.markMul

/-- The unit of the algebra of the marks. -/
def markUnit : Matrix (W.centreRef.X × W.host.Y) Unit ℂ := W.centreRef.markUnit

theorem markMul_laws : SpecialDaggerFrobeniusMatrix W.markMul W.markUnit 1 := W.centreRef.markMul_laws

/-- **The numbering projection**: the product of `1 - L(equalElt i j)` over the pairs `i < j`. -/
def numbering : Matrix W.centreRef.X W.centreRef.X ℂ := W.centreRef.numbering

theorem numbering_eq : W.numbering =
    ((((List.finRange W.z).product (List.finRange W.z)).filter fun ij : Fin W.z × Fin W.z =>
      decide (ij.1 < ij.2)).map
      (fun ij : Fin W.z × Fin W.z => 1 - frobeniusLeftAction W.centreRef.m (W.equalElt ij.1 ij.2))).prod := rfl

end FineCentreWire

end SymPlGH.Paper.Section15
