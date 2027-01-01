module

public import SymPlGH.Paper.Section14RecordWiringSeries
public import SymPlGH.Paper.Section14RecordWiringSeriesOcc
public import SymPlGH.Paper.Section14RecordWiringSeriesContraction
public import SymPlGH.Paper.Section14RecordMovesProgramGrow
public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete
public import SymPlGH.Paper.Section14RecordAssemblyFinalPlusNodeShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteM2

/-!
# The contraction is one step of the wiring record (Lemma 14.39 (b), (d) for Lemma 14.8)

At a record of the run where the contraction applies, the contracted record is reached by one step of the wiring
record (`m2Op_moveSpecSeries_of`): the contraction writes its program after that of the record
(`progExt_m2Op`), keeps the runs of the diagram at both ends (Lemma 14.23), and the old nodes occur after it only
where they occurred before it (`m2Op_oldOccBack_of`); so it acts on the runs in series below the length of the
program of the record (`Record.RunSeriesBelow.of_occ`); so it is at a record of a clean state where it applies
(`m2Op_runRow_of_state`). At the matrix of the datum this holds for the contraction of
the run (`concrete_m2Series`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Record SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-- **The old occurrences going back, with no occurrence of a shared leaf after the operation**, every old occurrence
goes back. -/
theorem Record.OldOccBack.oldOccs {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {N : ℕ} {r r' : Record}
    (h : Record.OldOccBack Cat K N r r') (hr' : PlusRunInvW Cat K r') (hN : N ≤ r'.program.length) :
    Record.OldOccs Cat K N r r' := by
  intro q hq p x hx
  by_cases hs : Record.SharedLeaf K r' q
  · exact absurd hx (hr'.sharedNoOcc q (by omega) hs p x)
  · exact h.1 q hq hs p x hx

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The contraction is one step of the wiring record** (Lemma 14.39 (b), (d)), for a move of the run keeping the
invariant of the expansion. -/
theorem m2Op_moveSpecSeries_of
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrc : Cat.RotCovered K ops)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hView : M2ViewAgree Kt K letters decs PM ops) (hRot : M2RotPlus Cat Kt K letters decs PM ops)
    (hRotC : M2RotCover Cat Kt K letters decs PM ops) (hSub : M2SubdivPlus Cat Kt K letters decs PM ops)
    (hM : MoveSpec D K Kt letters decs PM .contraction (m2Op ops))
    (hP : MoveSpecPlusCoverN Cat K D Kt letters decs PM .contraction (m2Op ops)) :
    MoveSpecSeries Cat K D Kt letters decs PM .contraction (m2Op ops) := by
  intro x r d hH hA hI hT hR r' hop
  have hM' := hM x r d hH hA
  rw [hop] at hM'
  have hI₀ := hH.1
  have hI' := hM'.1.1
  have hP' := hP x r d hH hA hI hT hR r' hop
  obtain ⟨more, hmore⟩ := progExt_m2Op ops hop
  have hpre : r.program <+: r'.program := ⟨more, hmore.symm⟩
  have hO := m2Op_oldOccBack_of D Cat K Kt letters decs PM ops hrot laws hdim PL MC hbank hrc hF hCat hNew hK hWL hOW
    hView hRot hRotC hSub x r d hH hA ⟨hI.1, hI.2.1⟩ hT hR r' hop
  exact Record.RunRow.of_step ⟨hpre, Record.RunSeriesBelow.of_occ hF hI₀.backward hI'.backward le_rfl hpre
    hI.1.runs hP'.1.runs (Record.occLetters_of hI₀.keysNodup hI₀.treesBelow)
    (Record.occLetters_of hI'.keysNodup hI'.treesBelow) (hO.oldOccs hP'.1.runs hpre.length_le)⟩

/-- **The contraction is one step of the wiring record at a record of a clean state** (Lemma 14.39 (b), (d)) where it
applies, the record after it keeping the invariants of the run. -/
theorem m2Op_runRow_of_state
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrc : Cat.RotCovered K ops)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hView : M2ViewAgree Kt K letters decs PM ops) (hRot : M2RotPlus Cat Kt K letters decs PM ops)
    (hRotC : M2RotCover Cat Kt K letters decs PM ops)
    (hSub : M2SubdivPlus Cat Kt K letters decs PM ops)
    (hNorm : M2NormPlus Cat Kt K letters decs PM ops) (hClose : M2ClosePlus Cat Kt K letters decs PM ops)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ)
    (hrun : RunInv K r) (hden : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hcl : st.Clean)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (hfs : r.FormsSound K Kt)
    (hA : Applies r .contraction d) (hP : PlusInv Cat K r) (hcv : FaceCover Cat K r) (hT : ExprsTgtShape r.exprs)
    (hrs : r.RotSides) (r' : Record) (hop : m2Op ops r d = some r') (hrun' : RunInv K r') :
    Record.RunRow Cat K r r' := by
  have hP' := m2Op_plusInv_of_state Cat K Kt letters decs PM ops hrot laws hdim PL MC hbank hrc hF hCat hNew hK hWL
    hOW hView hRot hRotC hSub hNorm hClose st r nm d hrun hden hu hcl hon hfs hA hP hcv hT hrs r' hop
  have hO := m2Op_oldOccBack_of_state Cat K Kt letters decs PM ops hrot laws hdim PL MC hbank hrc hF hCat hNew hK hWL
    hOW hView hRot hRotC hSub st r nm d hrun hden hu hcl hon hfs hA hP hcv hT hrs r' hop
  obtain ⟨more, hmore⟩ := progExt_m2Op ops hop
  have hpre : r.program <+: r'.program := ⟨more, hmore.symm⟩
  exact Record.RunRow.of_step ⟨hpre, Record.RunSeriesBelow.of_occ hF hrun.backward hrun'.backward le_rfl hpre
    hP.runs hP'.runs (Record.occLetters_of hrun.keysNodup hrun.treesBelow)
    (Record.occLetters_of hrun'.keysNodup hrun'.treesBelow) (hO.oldOccs hP'.runs hpre.length_le)⟩

end Move

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {r : ℕ}

/-- **The runs of the stored forms go over to the view of the rotated record** at the matrix of the datum. -/
theorem concrete_m2RotForms : M2RotForms (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X r) :=
  m2RotForms_holds (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
    (concretePM X) (concreteFormOps X r) (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (concreteCat_rotCovered' X r)
    (plusCatalogue_lettersSpelled X) (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
    (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))

/-- **The contraction at the matrix of the datum is one step of the wiring record** (Lemma 14.39 (b), (d) for
Lemma 14.8). -/
theorem concrete_m2Series (W : RouteWireSystem X) :
    MoveSpecSeries (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .contraction (m2Op (concreteFormOps X r)) :=
  m2Op_moveSpecSeries_of D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X r) (concreteFormOps_rotInv X r)
    (kitLaws W (routeBlocks X)) (recordKit_dim X r)
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X r)
    (recordKit_bank_letters X r) (concreteCat_rotCovered' X r)
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X r)
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (m2ViewAgree _ _ _ _ _ _)
    (m2RotPlus_of _ _ _ _ _ _ _ (m2RotRuns_holds _ _ _ _ _ _ _) (concrete_m2RotForms (X := X) (r := r)))
    (m2RotCover_holds _ _ _ _ _ _ _) (m2SubdivPlus_holds _ _ _ _ _ _ _) (concrete_contraction_move W)
    (concrete_m2PlusN W (concrete_m2RotForms (X := X) (r := r)))

end Route

end SymPlGH.Paper.Section14Record
