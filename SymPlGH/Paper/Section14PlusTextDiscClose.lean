module

public import SymPlGH.Paper.Section14PlusTextDiscWith
public import SymPlGH.Paper.Section14PlusPartialDenLaws

/-!
# The table of a closed text read through the summed term at the root (proof of Lemma 14.36)

* `plusPTData`: the data of the summed terms with lifts of the expansion (the lifted letters of the route, the twisted
  resolutions, the lifted readers, the code of the text labels, the action of the lifts on the lists);
* `plusRecord_eq_readRoot`: the record of a closed expression is the reading at the root of its term with lifts at the
  lift `1`;
* `plusLiftedTable_eq_den`: at a tuple naming the labels `cz`, the table of a closed text is the reading at the root of
  the left extension of the summed term at the unit, at the codes `cz` of its variables; at a tuple naming no labels
  it is zero;
* `RootSim`, `RootData`, `tableEq_of_rootData`, `e1_of_rootSim`: **E1 from the simulation at the root**, given, at
  the tuples of the support of `T` and at the tuples of `Inv` of `T` carrying the forced names whose tuple is in the
  support of `D`, the labels and a valuation of the keys reading them, and preimages of the support of `D`;
* `supp_iff_of_rootD`: the support of `T` read off a description of the support of `D`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

/-- **The data of the summed terms with lifts of the expansion.** -/
def plusPTData : PTData (plusRD X R ex).signature (textLabelCount (plusTDatum X R ex)) where
  L := (routeLetters X).K
  R := plusTDatum X R ex
  laws := plusTD_laws X R ex
  dim := (𝐓𝐋𝐔).dim
  H := Equiv.Perm (ClassVariant D DL DR C)
  grp := inferInstance
  σ := (𝐓𝐋𝐔).σ
  P := (𝐓𝐋𝐔).passage (plusTD_laws X R ex)
  mat := routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  B := plusTwist X R ex
  readers := fun a => (plusRD X R ex).readerCount a
  Θ := (𝐓𝐋𝐔).liftedReader (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫)
  code := textLabelCode (plusTDatum X R ex)
  hr := plusReaders_le X R ex
  complete := fun t => twistedResolution_complete (plusTD_laws X R ex) (plusTwist_laws X R ex) t
  readers_complete := fun l a => (𝐓𝐋𝐔).liftedReader_sum (plusTD_laws X R ex) _ (𝐡𝐫) l a
  occMove := fun l c => if h : ∃ g, textLabelCode (plusTDatum X R ex) g = c then
      textLabelCode (plusTDatum X R ex) (plusAct X R ex l (Classical.choose h)) else c

/-- The reading at the root of the typed datum of the expansion. -/
abbrev plusReadRoot :=
  Expr.readRoot (dim := (𝐓𝐋𝐔).dim) (plusTDatum X R ex).comul (plusTDatum X R ex).root (plusTDatum X R ex).reading

/-- **The record of a closed expression is the reading at the root of its term with lifts at the lift `1`.** -/
theorem plusRecord_eq_readRoot (E : Expr (plusRD X R ex).signature [] [])
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) E) :
    plusRecord X R ex E ℓ = plusReadRoot X R ex
      (Expr.liftTerm ((plusTDatum X R ex).regAlgebra (plusTD_laws X R ex)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex))
        (routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
        (fun t g => (plusTDatum X R ex).conjResolution (plusTwist X R ex t) g) (fun a => (plusRD X R ex).readerCount a)
        ((𝐓𝐋𝐔).liftedReader (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫)) 1 E ℓ) :=
  rfl

set_option maxHeartbeats 1000000 in
/-- The summed term at the unit of the data of the expansion. -/
theorem plusPTData_den (ρ : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)}
    (e : Expr (plusRD X R ex).signature u v) (c : ℕ → Option (Fin (textLabelCount (plusTDatum X R ex)))) :
    (plusPTData X R ex).den ρ e c = partDen (plusTDatum X R ex) (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex))
      (routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (plusTwist X R ex) ((𝐓𝐋𝐔).liftedReader (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫))
      (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) ρ e c :=
  rfl

variable {X R ex}

/-- **The table of a closed text at a tuple naming the labels `cz`** is the reading at the root of the left extension
of the summed term at the unit at the root lift, with the codes `cz` at the coordinates of the variables. -/
theorem plusLiftedTable_eq_den {ws : WordProgram} {c : CExpr (plusRD X R ex).signature}
    {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps))
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth)
    (cz : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) (hz : PlusNames ws hE z cz) :
    plusLiftedTable ws hE z = plusReadRoot X R ex (leftExtend ((plusTDatum X R ex).regAlgebra (plusTD_laws X R ex))
      ((plusPTData X R ex).den (1 : Equiv.Perm (ClassVariant D DL DR C)) E (selCodes (CExpr.selectOf (plusX X R ex) ws hE) cz))) := by
  have hex : ∃ cz', PlusNames ws hE z cz' := ⟨cz, hz⟩
  unfold plusLiftedTable blockRecord
  simp only [PlusNames] at hex
  simp only [hex, ↓reduceDIte]
  rw [plusNames_unique ws hE (Classical.choose_spec hex) hz]
  rw [marginal_tupleRecord_linear (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) _ _ _ _ _ _ _ 1 E
    (CExpr.selectOf (plusX X R ex) ws hE) (plusReadRoot X R ex) (plusRecord X R ex E)
    (fun ℓ => plusRecord_eq_readRoot X R ex E ℓ) cz]
  rw [plusPTData_den]
  congr 1
  exact partTerm_eq_leftExtend (plusTDatum X R ex) (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ _ _ (plusTwist X R ex) _
    (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) 1 E _

/-- **At a tuple naming no labels the table of a closed text vanishes.** -/
theorem plusLiftedTable_eq_zero_of_not {ws : WordProgram} {c : CExpr (plusRD X R ex).signature}
    {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps))
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth)
    (hz : ¬ ∃ cz, PlusNames ws hE z cz) : plusLiftedTable ws hE z = 0 := by
  simp only [PlusNames] at hz
  unfold plusLiftedTable blockRecord
  simp only [hz, ↓reduceDIte]

/-! ## The values at corresponding tuples -/

section Close

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}

/-- **The data of a tuple of `T` for the comparison at the root**: the labels named by the tuple and by its tuple of
`D`, and a valuation of the keys in `A` whose codes at the root lift are those labels on the coordinates of the
variables of both texts. -/
def RootData (B : PlusTextBridge hT hD) (A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X R ex)))))
    (kT kD : List PlusVarKey) (z : plusTextTupleOf hT) : Prop :=
  ∃ (cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex)))
    (cz' : Fin psD.length → Fin (textLabelCount (plusTDatum X R ex)))
    (α : PlusVarKey → Option (Fin (textLabelCount (plusTDatum X R ex)))),
    PlusNames wsT hT z cz ∧ PlusNames wsD hD (B.tuple z) cz' ∧ α ∈ A ∧
      (plusPTData X R ex).keyCodesL (1 : Equiv.Perm (ClassVariant D DL DR C)) ET α kT psT =
        selCodes (CExpr.selectOf (plusX X R ex) wsT hT) cz ∧
      (plusPTData X R ex).keyCodesL (1 : Equiv.Perm (ClassVariant D DL DR C)) ED α kD psD =
        selCodes (CExpr.selectOf (plusX X R ex) wsD hD) cz'

/-- **The root clause of the simulation**: at every valuation of `A` the summed terms at the unit of the two closed
expressions at the root lift agree, each reading the valuation at the lifts of its own nodes. -/
def RootSim (A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X R ex))))) (kT kD : List PlusVarKey)
    (ET ED : Expr (plusRD X R ex).signature [] []) (psT psD : List ℕ) : Prop :=
  ∀ α ∈ A, (plusPTData X R ex).den (1 : Equiv.Perm (ClassVariant D DL DR C)) ET
      ((plusPTData X R ex).keyCodesL (1 : Equiv.Perm (ClassVariant D DL DR C)) ET α kT psT) =
    (plusPTData X R ex).den (1 : Equiv.Perm (ClassVariant D DL DR C)) ED
      ((plusPTData X R ex).keyCodesL (1 : Equiv.Perm (ClassVariant D DL DR C)) ED α kD psD)

/-- **The tables agree at a tuple with the data of the root** (from the root clause of the simulation). -/
theorem tableEq_of_rootData (B : PlusTextBridge hT hD) {A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X R ex))))}
    {kT kD : List PlusVarKey} (hsim : RootSim A kT kD ET ED psT psD) {z : plusTextTupleOf hT}
    (hz : RootData B A kT kD z) : plusLiftedTable wsT hT z = plusLiftedTable wsD hD (B.tuple z) := by
  obtain ⟨cz, cz', α, hT', hD', hα, hcT, hcD⟩ := hz
  rw [plusLiftedTable_eq_den hT z cz hT', plusLiftedTable_eq_den hD (B.tuple z) cz' hD', ← hcT, ← hcD, hsim α hα]

/-- **E1 from the simulation at the root**: when every tuple of the support of `T` has the data of the root and
carries the forced names, every tuple of `Inv` of `T` carrying the forced names whose tuple lies in the support of
`D` has the data of the root, and every tuple of the support of `D` is the tuple of such a tuple. -/
theorem e1_of_rootSim (B : PlusTextBridge hT hD) (words : List GroupWordNode)
    {A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X R ex))))} {kT kD : List PlusVarKey}
    (hsim : RootSim A kT kD ET ED psT psD)
    (hsupp : ∀ z, plusLiftedTable wsT hT z ≠ 0 → B.ok z ∧ RootData B A kT kD z)
    (hback : ∀ z, plusInv (le_refl _) (plusX X R ex) wsT hT words z → B.ok z →
      plusLiftedTable wsD hD (B.tuple z) ≠ 0 → RootData B A kT kD z)
    (hpre : ∀ y, plusLiftedTable wsD hD y ≠ 0 → ∃ z, plusInv (le_refl _) (plusX X R ex) wsT hT words z ∧ B.ok z ∧
      y = B.tuple z) :
    B.E1 words := by
  refine ⟨fun z hz => tableEq_of_rootData B hsim (hsupp z hz).2, fun z => ⟨fun hz => ?_, fun ⟨hi, hok, hd⟩ => ?_⟩,
    fun y hy => ?_⟩
  · refine ⟨plusLiftedTable_support_inv wsT hT words z hz, (hsupp z hz).1, ?_⟩
    rw [← tableEq_of_rootData B hsim (hsupp z hz).2]
    exact hz
  · rw [tableEq_of_rootData B hsim (hback z hi hok hd)]
    exact hd
  · obtain ⟨z, hi, hok, rfl⟩ := hpre y hy
    refine ⟨z, ?_, rfl⟩
    rw [tableEq_of_rootData B hsim (hback z hi hok hy)]
    exact hy

/-- **The support of `T` read off a description of the support of `D`** (the set of the root of `D` pulled back along
the bridge): a tuple of `T` is in the support of its table exactly when it lies in `Inv`, carries the forced names, and
its tuple of `D` satisfies the description. -/
theorem supp_iff_of_rootD (B : PlusTextBridge hT hD) {words : List GroupWordNode} (h : B.E1 words)
    (Droot : plusTextTupleOf hD → Prop) (hDroot : ∀ y, plusLiftedTable wsD hD y ≠ 0 ↔ Droot y)
    (z : plusTextTupleOf hT) :
    plusLiftedTable wsT hT z ≠ 0 ↔
      plusInv (le_refl _) (plusX X R ex) wsT hT words z ∧ B.ok z ∧ Droot (B.tuple z) := by
  rw [PlusTextBridge.supp_iff_of_e1 h z, hDroot]

end Close

end SymPlGH.Paper.Section14Record
