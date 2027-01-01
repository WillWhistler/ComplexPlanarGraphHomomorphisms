module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeExists
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MultResolution
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitSchurSign
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coherent matrix-unit gauge at the cut with a multiplicity on the strand

Lemma 17.27 (a pure cup has entry
$[c\in S][J(a)=\operatorname{rev}c]$), Lemma 17.19.

On a block of type Q the corner of a tag of `A` is `μ` copies of a corner acted on by the two matrix algebras. A
**coherent matrix-unit gauge with multiplicity** (`CutGaugeMult`) is a coherent matrix-unit gauge at the cut in which a
coordinate of `A` is a tag, a multiplicity number in `Fin μ`, a row and a column index: the units keep the tag and the
multiplicity number, and the cup of `A` matches a coordinate with the coordinate of the partner tag, the same
multiplicity number and the two indices exchanged. It exists (`exists_cutGaugeMult`) when a resolution of the
multiplicity (`MultResolution`) is carried by the cup of `A` to its transpose: the tags cut by the resolution are tags
of rank at most `B * B` over the pairs of a tag and a multiplicity number, so the coherent matrix-unit gauge of these
refined tags (`exists_cutGaugeM`) is one, its tag the pair of a tag and a multiplicity number.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (LB : LetterBends ρ F σ') {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  {G' : Type} [Fintype G'] [DecidableEq G']
  (TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
  (ιg : G' → G') (blkOf : G' → Blk × Blk) {K μ : ℕ}
  (PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ)

open scoped Notation.LA_strands

open Classical in
/-- **The sector of a tag of `A` in a gauge** (Lemma 17.27, Clifford summands at a unit): one when the cup of `A` from
the reversed labels has the entry `-1` at a coordinate of the tag, else zero. In a gauge of type Q it is the sector `σ`
of the tag, the cup carrying the sign `(-1)^(σ c)` and the right multiplication by the odd generator the sign
`(-1)^σ`. -/
def gaugeSgA (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G') (l m : J₀) (g : G') : Fin 2 :=
  if ∃ x y, famA l m y = g ∧ (V LA m l * cupKBA ρ P.fibre σ' LB m l * (V LA l m)ᵀ) x y = -1 then 1 else 0

/-- **A gauge whose cup of `A` has only the entries zero and one has the sectors zero.** -/
theorem gaugeSgA_eq_zero {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
    {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} (l m : J₀)
    (h : ∀ x y, (V LA m l * cupKBA ρ P.fibre σ' LB m l * (V LA l m)ᵀ) x y = 0 ∨
      (V LA m l * cupKBA ρ P.fibre σ' LB m l * (V LA l m)ᵀ) x y = 1) (g : G') :
    gaugeSgA ρ P σ' LB V famA l m g = 0 := by
  unfold gaugeSgA
  refine ite_eq_right ?_
  rintro ⟨x, y, -, hxy⟩
  rcases h x y with h0 | h1
  · rw [h0] at hxy
    exact neg_ne_zero.mpr one_ne_zero hxy.symm
  · rw [h1] at hxy
    exact complex_neg_one_ne_one hxy.symm

/-- The sector of a tag depends on the gauge only through its part on `A`. -/
theorem gaugeSgA_congr {V V' : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
    (famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G') (h : ∀ l m, V' LA l m = V LA l m) :
    gaugeSgA ρ P σ' LB V' famA = gaugeSgA ρ P σ' LB V famA := by
  funext l m g
  simp only [gaugeSgA, h]

/-- **The sector read from a signed cup is the sign of the cup** at a tag with a coordinate of multiplicity number
one: if the cup is the partner matching with the sign `(-1)^(σ c)`, the sector of the tag is `σ`. -/
theorem gaugeSgA_eq_of_cup {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
    {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin μ}
    {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B} (l m : J₀) (sg : G' → Fin 2)
    (hC : ∀ x y, (V LA m l * cupKBA ρ P.fibre σ' LB m l * (V LA l m)ᵀ) x y =
      if famA m l x = ιg (famA l m y) ∧ multA m l x = multA l m y ∧ rowA m l x = colA l m y ∧
        colA m l x = rowA l m y then (-1 : ℂ) ^ ((sg (famA l m y)).val * (multA l m y).val) else 0)
    (hpart : ∀ y, ∃ x, famA m l x = ιg (famA l m y) ∧ multA m l x = multA l m y ∧ rowA m l x = colA l m y ∧
      colA m l x = rowA l m y)
    (y : R.Idx (.letter LA) l m) (hy : (multA l m y).val = 1) :
    gaugeSgA ρ P σ' LB V famA l m (famA l m y) = sg (famA l m y) := by
  classical
  unfold gaugeSgA
  rcases Fin.exists_fin_two.mp ⟨sg (famA l m y), rfl⟩ with h0 | h1
  · rw [h0]
    refine ite_eq_right ?_
    rintro ⟨x', y', hf, he⟩
    rw [hC] at he
    split_ifs at he
    · rw [hf, h0, Fin.val_zero, zero_mul, pow_zero] at he
      exact complex_neg_one_ne_one he.symm
    · exact neg_ne_zero.mpr one_ne_zero he.symm
  · rw [h1]
    obtain ⟨x, hx⟩ := hpart y
    refine ite_eq_left ⟨x, y, rfl, ?_⟩
    rw [hC, ite_eq_left hx, h1, hy]
    simp

/-- **A coherent matrix-unit gauge at the cut with a multiplicity on `A`** (Lemma 17.27, type Q): `CutGaugeM` with
a multiplicity number `multA` beside the tag, the row and the column index of a coordinate of `A`, kept by the units and
by the cup; the cup carries the sign `(-1)^(σ c)` of the sector `σ` of the tag of its second coordinate
(`gaugeSgA`) and of the multiplicity number `c` of that coordinate. -/
structure CutGaugeMult (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G') (multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin μ)
    (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B)
    (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
    (rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
    (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K)
    (liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool)
    (πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l) :
    Prop where
  unitary : ∀ y l m, (V y l m)ᴴ * V y l m = 1 ∧ V y l m * (V y l m)ᴴ = 1
  alg : ∀ y l m i j, V y l m i j ∈ algNum
  diag_a : ∀ g l m, V LA l m * TA g l m * (V LA l m)ᴴ = diagonal fun c => if famA l m c = g then 1 else 0
  injA : ∀ l m c c', famA l m c = famA l m c' → multA l m c = multA l m c' → rowA l m c = rowA l m c' →
    colA l m c = colA l m c' → c = c'
  rowsA : ∀ l m c r, ∃ c', famA l m c' = famA l m c ∧ multA l m c' = multA l m c ∧ rowA l m c' = r ∧
    colA l m c' = colA l m c
  colsA : ∀ l m c q, ∃ c', famA l m c' = famA l m c ∧ multA l m c' = multA l m c ∧ rowA l m c' = rowA l m c ∧
    colA l m c' = q
  leftA : ∀ i r s l m, V LA l m * ML LA i r s l m * (V LA l m)ᴴ = Matrix.of fun c' c =>
    if (blkOf (famA l m c)).1 = i ∧ rowA l m c = s ∧ famA l m c' = famA l m c ∧ multA l m c' = multA l m c ∧
      rowA l m c' = r ∧ colA l m c' = colA l m c then 1 else 0
  rightA : ∀ i r s l m, V LA l m * MR LA i r s l m * (V LA l m)ᴴ = Matrix.of fun c' c =>
    if (blkOf (famA l m c)).2 = i ∧ colA l m c = r ∧ famA l m c' = famA l m c ∧ multA l m c' = multA l m c ∧
      rowA l m c' = rowA l m c ∧ colA l m c' = s then 1 else 0
  cupA : ∀ l m c' c, (V LA l m * cupKBA ρ P.fibre σ' LB l m * (V LA m l)ᵀ) c' c =
    if famA l m c' = ιg (famA m l c) ∧ multA l m c' = multA m l c ∧ rowA l m c' = colA m l c ∧
      colA l m c' = rowA m l c then (-1 : ℂ) ^ ((gaugeSgA ρ P σ' LB V famA m l (famA m l c)).val * (multA m l c).val)
    else 0
  partnerA : ∀ l m c, ∃ c', famA l m c' = ιg (famA m l c) ∧ multA l m c' = multA m l c ∧ rowA l m c' = colA m l c ∧
    colA l m c' = rowA m l c
  injX : ∀ b l m c c', blkX b l m c = blkX b l m c' → rowX b l m c = rowX b l m c' → colX b l m c = colX b l m c' →
    multX b l m c = multX b l m c' → c = c'
  rowsX : ∀ b l m c r, liveX b l m c = true → ∃ c', liveX b l m c' = true ∧ blkX b l m c' = blkX b l m c ∧
    rowX b l m c' = r ∧ colX b l m c' = colX b l m c ∧ multX b l m c' = multX b l m c
  colsX : ∀ b l m c q, liveX b l m c = true → ∃ c', liveX b l m c' = true ∧ blkX b l m c' = blkX b l m c ∧
    rowX b l m c' = rowX b l m c ∧ colX b l m c' = q ∧ multX b l m c' = multX b l m c
  leftX : ∀ b i r s l m, V (letterX ρ σ' b) l m * ML (letterX ρ σ' b) i r s l m * (V (letterX ρ σ' b) l m)ᴴ =
    Matrix.of fun c' c =>
    if liveX b l m c = true ∧ (blkX b l m c).1 = i ∧ rowX b l m c = s ∧ liveX b l m c' = true ∧
      blkX b l m c' = blkX b l m c ∧ rowX b l m c' = r ∧ colX b l m c' = colX b l m c ∧
      multX b l m c' = multX b l m c then 1 else 0
  rightX : ∀ b i r s l m, V (letterX ρ σ' b) l m * MR (letterX ρ σ' b) i r s l m * (V (letterX ρ σ' b) l m)ᴴ =
    Matrix.of fun c' c =>
    if liveX b l m c = true ∧ (blkX b l m c).2 = i ∧ colX b l m c = r ∧ liveX b l m c' = true ∧
      blkX b l m c' = blkX b l m c ∧ rowX b l m c' = rowX b l m c ∧ colX b l m c' = s ∧
      multX b l m c' = multX b l m c then 1 else 0
  projX : ∀ b l m, V (letterX ρ σ' b) l m * PX b l m * (V (letterX ρ σ' b) l m)ᴴ =
    Matrix.diagonal fun c => if liveX b l m c = true then 1 else 0
  partnerX : ∀ l m c, blkX false m l (πX l m c) = (blkX true l m c).swap ∧
    rowX false m l (πX l m c) = colX true l m c ∧ colX false m l (πX l m c) = rowX true l m c ∧
    multX false m l (πX l m c) = multX true l m c
  livePartnerX : ∀ l m c, liveX false m l (πX l m c) = liveX true l m c
  cupX1 : ∀ l m, V (letterX ρ σ' false) m l * cupKBX1 ρ P.fibre σ' LB m l * (V (letterX ρ σ' true) l m)ᵀ =
    (matchMat (πX l m).symm)ᵀ
  cupX0 : ∀ l m, V (letterX ρ σ' true) l m * cupKBX0 ρ P.fibre σ' LB l m * (V (letterX ρ σ' false) m l)ᵀ =
    matchMat (πX l m).symm
  lines : ∀ (r : Fin N) (o : Bool) (l m : J₀) j' j, (V (someL σ' (ρ.letter (.line (-r) (!o)))) l m *
    cupKBL ρ P.fibre σ' LB r o l m * (V (someL σ' (ρ.letter (.line r o))) m l)ᵀ) j' j = 1

/-- The tags cut by a resolution of the multiplicity, over the pairs of a tag and a multiplicity number. -/
def multTags (Pm : Fin μ → ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
    (g : G' × Fin μ) (l m : J₀) : Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ :=
  TA g.1 l m * Pm g.2 l m

/-- **The existence of a coherent matrix-unit gauge of the tags cut by a resolution of the multiplicity** (the
statement): the hypotheses of `CutGaugeMultStatement`, and a coherent matrix-unit gauge (`CutGaugeM`) of the tags
`multTags` over the pairs of a tag and a multiplicity number. -/
def CutGaugeMultTagsStatement [NeZero B] [Nonempty Blk]
    (Pm : Fin μ → ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ) : Prop :=
  Function.Injective σ' →
  (∀ g l m, (TA g l m)ᴴ = TA g l m) → (∀ g l m, TA g l m * TA g l m = TA g l m) →
  (∀ g h l m, g ≠ h → TA g l m * TA h l m = 0) → (∀ l m, ∑ g, TA g l m = 1) →
  MultResolution TA (ML LA) (MR LA) Pm →
  (∀ k l m, Pm k l m * cupKBA ρ P.fibre σ' LB l m = cupKBA ρ P.fibre σ' LB l m * (Pm k m l)ᵀ) →
  (∀ g l m i j, TA g l m i j ∈ algNum) →
  (∀ g l m i p q, TA g l m * ML LA i p q l m = ML LA i p q l m * TA g l m ∧
    TA g l m * MR LA i p q l m = MR LA i p q l m * TA g l m) →
  (∀ g l m, TA g l m * (∑ p, ML LA (blkOf g).1 p p l m) = TA g l m ∧
    TA g l m * (∑ q, MR LA (blkOf g).2 q q l m) = TA g l m) →
  Function.Involutive ιg → (∀ g, blkOf (ιg g) = (blkOf g).swap) →
  MatrixUnitActs ML MR LA → (∀ b, MatrixUnitActsP ML MR (letterX ρ σ' b) (PX b)) →
  (∀ x : CompiledLetter N, ActsOn x → MatrixUnitAlg ML MR (someL σ' (ρ.letter x))) →
  (∀ x l m, (cupKB ρ P.fibre σ' LB x l m)ᴴ * cupKB ρ P.fibre σ' LB x l m = 1 ∧
    cupKB ρ P.fibre σ' LB x l m * (cupKB ρ P.fibre σ' LB x l m)ᴴ = 1) →
  (∀ x l m, capKB ρ P.fibre σ' LB x m l = (cupKB ρ P.fibre σ' LB x l m)ᴴ) →
  (∀ g l m, TA g l m * cupKBA ρ P.fibre σ' LB l m = cupKBA ρ P.fibre σ' LB l m * (TA (ιg g) m l)ᵀ) →
  (∀ x l m i j, cupKB ρ P.fibre σ' LB x l m i j ∈ algNum) →
  (∀ x : CompiledLetter N, ActsOn x → ∀ i p q l m,
    ML (someL σ' (ρ.letter (CompiledLetter.dualL x))) i p q l m * cupKB ρ P.fibre σ' LB x l m =
        cupKB ρ P.fibre σ' LB x l m * (MR (someL σ' (ρ.letter x)) i p q m l)ᵀ ∧
      MR (someL σ' (ρ.letter (CompiledLetter.dualL x))) i p q l m * cupKB ρ P.fibre σ' LB x l m =
        cupKB ρ P.fibre σ' LB x l m * (ML (someL σ' (ρ.letter x)) i p q m l)ᵀ) →
  (∀ (b : Bool) (l m : J₀), Fintype.card (R.Idx (.letter (letterX ρ σ' b)) l m) ≤ K) →
  (∀ (ℓ : LineLetter N) (a c : J₀),
    Fintype.card (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) a c) ≤ 1) →
  ∃ (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G' × Fin μ) (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B)
    (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
    (rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
    (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K)
    (liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool)
    (πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃
      R.Idx (.letter (letterX ρ σ' false)) m l),
    CutGaugeM ρ P σ' LB ML MR (multTags ρ σ' TA Pm) (fun g => (ιg g.1, g.2)) (fun g => blkOf g.1) PX V famA rowA
      colA blkX rowX colX multX liveX πX

/-- **A coherent matrix-unit gauge of the tags cut by a resolution of the multiplicity exists** (Lemma 17.27, type
Q): they are tags of rank at most `B * B` over the pairs of a tag and a multiplicity number, carried by the cup to the
transposed tags, so `exists_cutGaugeM` applies. -/
theorem exists_cutGaugeMultTags [NeZero B] [Nonempty Blk]
    (Pm : Fin μ → ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ) :
    CutGaugeMultTagsStatement ρ P σ' LB ML MR TA ιg blkOf PX (K := K) Pm := by
  intro hσ hH hidem horth hsum hPm hPc halg hcomm hunder hι hblk hActA hActX hAlgU hC1 hC2 hC3 hCalg hCU hKX hLd
  classical
  let TA₂ := multTags ρ σ' TA Pm
  exact
    exists_cutGaugeM ρ P σ' LB ML MR TA₂ (fun g => (ιg g.1, g.2)) (fun g => blkOf g.1) PX (K := K) hσ
      (fun g l m => by
        simp only [TA₂, multTags, conjTranspose_mul, hH, hPm.herm, hPm.commT])
      (fun g l m => by
        simp only [TA₂, multTags]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Pm _ l m), ← hPm.commT, Matrix.mul_assoc, hPm.idem,
          ← Matrix.mul_assoc, hidem])
      (fun g h l m hgh => by
        simp only [TA₂, multTags]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Pm _ l m), ← hPm.commT, Matrix.mul_assoc, ← Matrix.mul_assoc]
        by_cases e : g.1 = h.1
        · have e2 : g.2 ≠ h.2 := fun e2 => hgh (Prod.ext e e2)
          rw [hPm.orth _ _ _ _ e2, Matrix.mul_zero]
        · rw [horth _ _ _ _ e, Matrix.zero_mul])
      (fun l m => by
        rw [Fintype.sum_prod_type]
        simp only [TA₂, multTags, ← Matrix.mul_sum, hPm.sum, Matrix.mul_one, hsum])
      (fun g l m => hPm.rank g.1 g.2 l m)
      (fun g l m i j => by
        simp only [TA₂, multTags, Matrix.mul_apply]
        exact sum_mem fun k _ => mul_mem (halg _ _ _ _ _) (hPm.alg _ _ _ _ _))
      (fun g l m i p q => by
        simp only [TA₂, multTags]
        refine ⟨?_, ?_⟩
        · rw [Matrix.mul_assoc, hPm.commL, ← Matrix.mul_assoc, (hcomm _ _ _ _ _ _).1, Matrix.mul_assoc]
        · rw [Matrix.mul_assoc, hPm.commR, ← Matrix.mul_assoc, (hcomm _ _ _ _ _ _).2, Matrix.mul_assoc])
      (fun g l m => by
        simp only [TA₂, multTags]
        have cL : Pm g.2 l m * ∑ p, ML LA (blkOf g.1).1 p p l m =
            (∑ p, ML LA (blkOf g.1).1 p p l m) * Pm g.2 l m := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun p _ => hPm.commL _ _ _ _ _ _
        have cR : Pm g.2 l m * ∑ q, MR LA (blkOf g.1).2 q q l m =
            (∑ q, MR LA (blkOf g.1).2 q q l m) * Pm g.2 l m := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun q _ => hPm.commR _ _ _ _ _ _
        exact ⟨by rw [Matrix.mul_assoc, cL, ← Matrix.mul_assoc, (hunder _ _ _).1],
          by rw [Matrix.mul_assoc, cR, ← Matrix.mul_assoc, (hunder _ _ _).2]⟩)
      (fun g => by simp only [hι g.1])
      (fun g => hblk g.1) hActA hActX hAlgU hC1 hC2
      (fun g l m => by
        simp only [TA₂, multTags]
        rw [Matrix.mul_assoc, hPc, ← Matrix.mul_assoc, hC3, Matrix.mul_assoc, ← transpose_mul, ← hPm.commT])
      hCalg hCU hKX hLd

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
