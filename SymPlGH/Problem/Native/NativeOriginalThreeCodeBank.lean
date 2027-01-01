module

public import SymPlGH.Problem.Native.NativeOriginalOppositeCodeProbe
public import SymPlGH.Problem.NativeRight.NativeRightFineOppositeProbe
public import SymPlGH.Problem.NativeRight.NativeRightEntranceCarriers
public import SymPlGH.Problem.Original.OriginalGroupedFineCoring

/-!
# The original three supported regular factors

Both maximal codes retain their original two sites. The fine
right class retains its neutral one-site projector from the
original negative square. All three mixed exchanges use the
same original powered source label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH SymPlGH.Envelope CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedCheckerboardWrapper Matrix
open scoped Matrix Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)

local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "rc" => rightCarryColour q q
local notation "lc" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "Pin" => physicalPinChart (singleHostNumbering rc)
local notation "Source" => NativeSourceUnit period phasePeriod

variable {Qₗ : NativeUniformCodeModel D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Qᵣ : NativeUniformCodeModel D.residuePalette true (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (BL : NativeBankShoreData Qₗ) (BR : NativeBankShoreData Qᵣ)
  (C : D.RightEntranceCarriers BR.control period phasePeriod)

local notation "conj" => BR.control.conjugate
local notation "mirror" => BR.control.mirror
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass rows
local notation "RAtom" => Fin Qᵣ.split.blockCount
local notation "LAtom" => Fin Qₗ.split.blockCount

variable [Fintype (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) BR.control.conjugate 2))]

local notation "T" => (rightCarryChartForControl (half := 1) D (NativeBankShoreData.control BR)
  (RightEntranceCarriers.positive C) (RightEntranceCarriers.hadamard C)
  (RightEntranceCarriers.fine C) (RightEntranceCarriers.fine C))
local notation "V" => (Pin * NativeCarryChart.neutralChart T)
local notation "word[" A "]" => (fun _ : Fin (NativeRegularBankFactor.width A * 1) => NativeRegularBankFactor.shore A)
local notation "chart[" A "]" => (Matrix.submatrix
  (NativeCodeDiagramPlacement.inclusion (NativeRegularBankFactor.placement A) 1) id
  (Equiv.symm (oneCodeIndex _)))

include BL in
/-- The fixed original charged square supplies the neutral
right-class passage on its original fine chart. -/
theorem exists_originalBankRightFineOwnPassage :
    ∃ G : NativeProbeExchange pal emb rightSite rightSite Pin V,
      G.exchange = reverseEndCoarsePassage (rightPowerRightMatrix emb conj C.fine C.baseStart.val C.baseFinish.val) ∧
      ∀ y, G.exchange *ᵥ Pi.single (y,(T).fine y) 1 = Pi.single ((T).fine y,y) 1 := by
  let a := C.baseStart
  let b := C.baseFinish
  have positive : 0 < period := (Nat.zero_le a.val.val).trans_lt a.val.isLt
  have edge (i j : Fin q) := (emb).injective ((BR.control.edge i j).trans (BR.control.compatible _).symm)
  have left (m : Fin D.presentation.leftFields.length) (i : Fin q) :=
    (emb).injective ((BR.control.left m i).trans (BR.control.compatible _).symm)
  have right (m : Fin D.presentation.rightFields.length) (i : Fin q) :=
    (emb).injective ((BR.control.right m i).trans (BR.control.compatible _).symm)
  have unit (i j : Fin q) : star (emb (D.presentation.block i j)) * emb (D.presentation.block i j) = 1 :=
    Unitary.star_mul_self_of_mem (C.hadamard.apply_mem i j)
  have ratio := poweredRangeRatioSupports_of_frt C.fine a.val.val b.val.val C.basePath positive C.positive
    C.leftDivides C.rightDivides BR.control.compatible C.torsion C.phasePositive a.property
    C.phaseTorsion C.hadamard mirror edge left right C.finiteL C.finiteR
  exact exists_markedRightFineOwnPassage emb conj C.fine a.val b.val C.basePath C.positive
    C.leftDivides C.rightDivides C.torsion unit (C.source BL.control a).hadamard (C.source BL.control b).hadamard
    ratio BR.control.wire BR.control.wireScale BR.control.wireScale.ne_zero BR.control.table_map_wireProjection
    mirror BR.control.compatible edge left right C.finiteTwo

private def readOriginalExchange
    {a b a' b' : ℕ} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {u : Fin a → Bool} {v : Fin b → Bool} {u' : Fin a' → Bool} {v' : Fin b' → Bool}
    {L : Matrix (Fin a → Fin q ⊕ Fin q) X ℂ} {M : Matrix (Fin b → Fin q ⊕ Fin q) Y ℂ}
    {L' : Matrix (Fin a' → Fin q ⊕ Fin q) X ℂ} {M' : Matrix (Fin b' → Fin q ⊕ Fin q) Y ℂ}
    (left : a = a') (right : b = b') (wordL : HEq u u') (wordM : HEq v v')
    (chartL : HEq L L') (chartM : HEq M M')
    (exchange : NativeProbeExchange pal emb u v L M) : NativeProbeExchange pal emb u' v' L' M' := by
  subst a' b'
  have eqU := eq_of_heq wordL
  have eqV := eq_of_heq wordM
  have eqL := eq_of_heq chartL
  have eqM := eq_of_heq chartM
  subst u' v' L' M'
  exact exchange

set_option maxRecDepth 2700 in
/-- The grouped fine coring uses these actual three factors and
three placed mixed exchanges. The source parameter is the
literal power label on the original opposite crossing. -/
theorem exists_originalGroupedRegularBank
    (name : Source)
    (lRoot rRoot dRoot : D.presentation.field.K)
    (lRead : emb lRoot = Qₗ.codeAtomLength BL.root) (rRead : emb rRoot = Qᵣ.codeAtomLength BR.root)
    (dRead : emb dRoot = balancedCopyScale (T).fineWidth)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays pal word).Finite) :
    ∃ (A : NativeRegularBankFactor D true rc Source RAtom)
      (B : NativeRegularBankFactor D true rc Source LAtom) (E : NativeRegularBankFactor D true rc Source Fine),
      ∃ (_AB : NativeProbeExchange pal emb word[A] word[B] chart[A] chart[B])
        (_AE : NativeProbeExchange pal emb word[A] word[E] chart[A] chart[E])
        (_BE : NativeProbeExchange pal emb word[B] word[E] chart[B] chart[E]),
        CodeDiagramWord.UnitRead A.seed ∧ CodeDiagramWord.UnitRead B.seed ∧ CodeDiagramWord.UnitRead E.seed ∧
        (A.width = 2 ∧ A.shore = true ∧ HEq chart[A] (Qᵣ.physicalCodeAtomProbeChart BR.root)) ∧
        (B.width = 2 ∧ B.shore = false ∧ HEq chart[B] (Qₗ.physicalCodeAtomProbeChart BL.root)) ∧
        (E.width = 1 ∧ E.shore = true ∧ HEq chart[E] V) := by
  let _ : Nonempty (Fin q) := ⟨⟨0,C.positive⟩⟩
  let _ : Nonempty RAtom := ⟨BR.root⟩
  let _ : Nonempty LAtom := ⟨BL.root⟩
  let _ : Nonempty Fine := ‹Nonempty (Fin q)›.map (T).fine
  obtain ⟨A, aWidth, aSide, aChart, aUnit⟩ := D.exists_originalOwnCodeRegularBankFactor_withUnit (U := Source) BR rRoot
      rRead finite
  obtain ⟨B,bWidth,bSide,bChart,bUnit⟩ := D.exists_originalOppositeCodeRegularBankFactor_withUnit BL BR.control
    (fun u => (C.source BL.control u).mirrorSource BL.control) lRoot lRead finite
  obtain ⟨g,_,point⟩ := D.exists_originalBankRightFineOwnPassage BL BR C
  obtain ⟨E,eWidth,eSide,eChart,eUnit⟩ := D.exists_originalRightFineRegularBankFactor T BR.control
    (fun _ : Source => g) name point BR.typed dRoot dRead finite
  have rEdge (i j : Fin q) := (emb).injective ((BR.control.edge i j).trans (BR.control.compatible _).symm)
  have rLeft (m : Fin D.presentation.leftFields.length) (i : Fin q) :=
    (emb).injective ((BR.control.left m i).trans (BR.control.compatible _).symm)
  have rRight (m : Fin D.presentation.rightFields.length) (i : Fin q) :=
    (emb).injective ((BR.control.right m i).trans (BR.control.compatible _).symm)
  have lEdge (i j : Fin q) := (emb).injective ((BL.control.edge i j).trans (BL.control.compatible _).symm)
  have lLeft (m : Fin D.presentation.leftFields.length) (i : Fin q) :=
    (emb).injective ((BL.control.left m i).trans (BL.control.compatible _).symm)
  have lRight (m : Fin D.presentation.rightFields.length) (i : Fin q) :=
    (emb).injective ((BL.control.right m i).trans (BL.control.compatible _).symm)
  obtain ⟨AB,_,_⟩ := Qᵣ.exists_nativeCoherentProbeExchange BR.control.complete BR.finiteHost BR.root
    (B.probes name) BR.control.wire BR.control.wireScale BR.control.wireScale.ne_zero BR.control.readWire
    mirror conj BR.control.compatible rEdge rLeft rRight
  obtain ⟨AE,_,_⟩ := Qᵣ.exists_nativeCoherentProbeExchange BR.control.complete BR.finiteHost BR.root
    (E.probes name) BR.control.wire BR.control.wireScale BR.control.wireScale.ne_zero BR.control.readWire
    mirror conj BR.control.compatible rEdge rLeft rRight
  obtain ⟨probe,_⟩ := (T).exists_originalOppositeRightFineProbe BR.control BL.control (C.source BL.control name)
    dRoot dRead (finite _ _)
  obtain ⟨BE,_,_⟩ := Qₗ.exists_nativeCoherentProbeExchange BL.control.complete BL.finiteHost BL.root
    probe BL.control.wire BL.control.wireScale BL.control.wireScale.ne_zero BL.control.readWire
    BL.control.mirror BL.control.conjugate BL.control.compatible lEdge lLeft lRight
  have aWord : HEq (neutralChannelWord true) word[A] := by
    rw [aWidth,aSide]
    apply heq_of_eq
    funext i
    fin_cases i <;> rfl
  have bWord : HEq (neutralChannelWord false) word[B] := by
    rw [bWidth,bSide]
    apply heq_of_eq
    funext i
    fin_cases i <;> rfl
  have eWord : HEq rightSite word[E] := by rw [eWidth,eSide]
  have aw : 2 = A.width*1 := by rw [Nat.mul_one,aWidth]
  have bw : 2 = B.width*1 := by rw [Nat.mul_one,bWidth]
  have ew : 1 = E.width*1 := by rw [Nat.mul_one,eWidth]
  exact ⟨A,B,E,D.readOriginalExchange aw rfl aWord HEq.rfl aChart.symm HEq.rfl AB,
    D.readOriginalExchange aw rfl aWord HEq.rfl aChart.symm HEq.rfl AE,
    D.readOriginalExchange bw ew bWord eWord bChart.symm eChart.symm BE,
    aUnit,bUnit,eUnit,⟨aWidth,aSide,aChart⟩,⟨bWidth,bSide,bChart⟩,⟨eWidth,eSide,eChart⟩⟩

end SymPlGH.TwoSorted.FramedProductData
