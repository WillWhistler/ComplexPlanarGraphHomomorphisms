module

public import SymPlGH.Paper.Section14RecordMoveWLPAssembly
public import SymPlGH.Paper.Section14RecordNormRecRun
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormRecInv
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverNorm

/-!
# The unshaded doubled leaf keeps the invariant of the expansion and the cover of the faces (Lemma 14.11, Lemma 14.23)

The unshaded doubled leaf on records (`wlpOp`) clears the vertex of the hub (`wlpClear`), makes the move for the term
the record determines (`wlpStep`, with the stretches of a leaf with no tree left dropped by `wlpDead`) and brings the
trees to normal form (`normRec`). For the two first stages, the
statements that they keep the invariant of the expansion `PlusInv` (`WLPClearPlus`, `WLPStepPlus`) and, given the
invariant on both sides, the cover of the faces `FaceCover` (`WLPClearCover`, `WLPStepCover`), under the hypotheses
of their descriptions on records (`WLPClearSpec`, `WLPTermSpec`) and the facts these descriptions give. The normal
form keeps both (`plusInv_normRec`, `faceCover_normRec`). Then:

* `wlpOp_moveSpecPlus`: the unshaded doubled leaf keeps the invariant of the expansion;
* `wlpOp_moveSpecCover`: it keeps the cover of the faces;
* `wlpOp_moveSpecPlusCover`: it keeps both.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The stages -/

section Stages

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)
  (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- The hypotheses of the clearing before the unshaded doubled leaf (those of `WLPClearSpec`, and what it gives),
at the dart `d` of the lift of `st`: `Q` holds of the record `r` and the cleared record. -/
def WLPClearHyps (Q : Record → Record → Prop) : Prop :=
  Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt),
    KitLaws Kt letters decs →
    DenotesE Kt K r nm e st → UInv Kt letters decs PM st → RunInv K r →
    (∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) → r.FormsSound K Kt →
    st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WLPAt (st.liftAt c) d →
    ∀ (nm' : Naming) (e' : Dt ≃ Fin (wlpClear r (e d).val).graph.count),
      DenotesE Kt K (wlpClear r (e d).val) nm' e' ((((st.liftAt c).wlpClear d).strip).clean₃ Kt) →
      (∀ x, (e' x).val = (e x).val) →
      StageInv K letters (wlpClear r (e d).val) → (wlpClear r (e d).val).FormsSound K Kt →
      (wlpClear r (e d).val).graph = r.graph → LeafShape (wlpClear r (e d).val) (e d).val →
      Q r (wlpClear r (e d).val)

/-- **The clearing keeps the invariant of the expansion**, under the hypotheses of `WLPClearSpec`. -/
def WLPClearPlus : Prop :=
  WLPClearHyps Cat Kt K letters decs PM fun r r₁ => PlusInv Cat K r → PlusInv Cat K r₁

/-- **The clearing keeps the cover of the faces**, given the invariant of the expansion on both sides, under the
hypotheses of `WLPClearSpec`. -/
def WLPClearCover : Prop :=
  WLPClearHyps Cat Kt K letters decs PM fun r r₁ =>
    PlusInv Cat K r → FaceCover Cat K r → PlusInv Cat K r₁ → FaceCover Cat K r₁

/-- The hypotheses of the move for one term at an unshaded doubled leaf outside the residual configuration (those of
`WLPTermSpec`, and what it gives),
at the dart `d` of the lift of `st`: `Q` holds of the cleared record `r₁` and the record after the move. -/
def WLPStepHyps {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) (Q : Record → Record → Prop) : Prop :=
  Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r₁ : Record) (nm : Naming)
    (e : Dt ≃ Fin r₁.graph.count) (ds : List Dt) (c d : Dt),
    KitLaws Kt letters decs →
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c →
    OpenInv Kt letters decs PM (st.liftAt c) →
    WLPAt (st.liftAt c) d →
    DenotesE Kt K r₁ nm e ((((st.liftAt c).wlpClear d).strip).clean₃ Kt) → StageInv K letters r₁ →
    r₁.FormsSound K Kt →
    LeafShape r₁ (e d).val → r₁.wlpResidual (e d).val = false →
    ∀ r', (wlpStep ops lk r₁ (e d).val).map (wlpDead r₁ (e d).val) = some r' →
      ∀ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (Z : OState E) (nm' : Naming)
        (e' : E ≃ Fin r'.graph.count),
        DenotesE Kt K r' nm' e' Z → UInv Kt letters decs PM Z → Z.Clean →
        StageInv K letters r' → r'.FormsSound K Kt →
        Q r₁ r'

/-- **The move for one term keeps the invariant of the expansion**, under the hypotheses of `WLPTermSpec`. -/
def WLPStepPlus {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) : Prop :=
  WLPStepHyps Cat Kt K letters decs PM ops lk fun r₁ r' => PlusInv Cat K r₁ → PlusInv Cat K r'

/-- **The move for one term keeps the cover of the faces**, given the invariant of the expansion on both sides,
under the hypotheses of `WLPTermSpec`. -/
def WLPStepCover {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) : Prop :=
  WLPStepHyps Cat Kt K letters decs PM ops lk fun r₁ r' =>
    PlusInv Cat K r₁ → FaceCover Cat K r₁ → PlusInv Cat K r' → FaceCover Cat K r'

end Stages

section Residual

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The unshaded doubled leaf in the residual configuration keeps the invariant of the expansion**: the
subdivision, the move, the contraction (`wlpResidualOp`) and the normal form, at a record of the run where the move
applies. -/
def WLPResidualPlus {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .unshadedLeaf d →
    (wlpClear r d).wlpResidual d = true → PlusInv Cat K r →
    ∀ r', (wlpResidualOp ops lk normRec (wlpClear r d) d).map normRec = some r' → PlusInv Cat K r'

/-- **The unshaded doubled leaf in the residual configuration keeps the cover of the faces**, given the invariant of
the expansion on both sides. -/
def WLPResidualCover {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .unshadedLeaf d →
    (wlpClear r d).wlpResidual d = true → PlusInv Cat K r → FaceCover Cat K r →
    ∀ r', (wlpResidualOp ops lk normRec (wlpClear r d) d).map normRec = some r' → PlusInv Cat K r' →
      FaceCover Cat K r'

end Residual

/-! ## The move -/

section Move

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- The records along the unshaded doubled leaf: at a record of the run where the move applies, with `wlpOp` giving
`r'`, the stages of the move with their descriptions. `Q₁` holds at the clearing and `Q₂` at the move for the term
(under the hypotheses of the stages), and `Q₃` at the normal form; they combine to `Q₀ r r'`. -/
theorem wlpOp_stages {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hclear : WLPClearSpec Kt K letters decs PM (fun s => (s.strip).clean₃ Kt))
    (hterm : WLPTermSpec K Kt letters decs PM (fun s => (s.strip).clean₃ Kt) ops lk)
    (laws : KitLaws Kt letters decs)
    (Q₁ Q₂ : Record → Record → Prop) (Q₃ : Record → Prop) (Q₀ : Record → Record → Prop)
    (h₁ : WLPClearHyps Cat Kt K letters decs PM Q₁) (h₂ : WLPStepHyps Cat Kt K letters decs PM ops lk Q₂)
    (h₃ : ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
      (e : Dt ≃ Fin r.graph.count),
      DenotesE Kt K r nm e st → UInv Kt letters decs PM st → NoGhost st → StageInv K letters r →
      r.FormsSound K Kt → Q₃ r)
    (h₀ : ∀ r r₁ r₂, Q₁ r r₁ → Q₂ r₁ r₂ → Q₃ r₂ → Q₀ r (normRec r₂))
    (x : Input D) (r : Record) (d : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .unshadedLeaf d)
    (hR : (wlpClear r d).wlpResidual d = false)
    (r' : Record) (hop : wlpOp ops lk normRec r d = some r') : Q₀ r r' := by
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨y, hmove, hwhite, hy, hhub⟩ := wlpLeafAt_of_applies hde hA
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false y
  obtain ⟨c, spot, hcy⟩ := exists_spot_leaf hu hp hmove (.inr hhub)
  have hoi := OState.openInv_liftAt hu hp spot
  have hwl : WLPAt (st.liftAt c) y := ⟨spot.leafAt hu hmove hcy, hwhite⟩
  -- the clearing
  obtain ⟨nm₁, e₁, hd₁, he₁, hs₁, hfs₁, hg₁, -, -, -, -, hlv₁, hsh₁, hsp₁, -, -, hX₁⟩ :=
    hclear st r nm e ds c y laws hde hu hcl hrun hon hfs hp spot hoi hwl
  have hQ₁ := h₁ hF hCat hNew hK st r nm e ds c y laws hde hu hrun hon hfs hp spot hoi hwl nm₁ e₁ hd₁ he₁ hs₁ hfs₁
    hg₁ hsh₁
  have he₁y : (e₁ y).val = (e y).val := he₁ y
  -- the term
  have hsh₁' : LeafShape (wlpClear r (e y).val) (e₁ y).val := by rw [he₁y]; exact hsh₁
  have hsp₁' : ∃ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt
      ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) := by rw [he₁y]; exact hsp₁
  have htail₁ : ∀ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt
      ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) →
      th.NoEquality ∧ (0 < th.leaves ∨ th = .nil) := by
    rw [he₁y]
    intro U cz th hs
    exact ⟨wlpClear_hubSplit_noEquality hrun.normal _ _ hs, wlpClear_hubRest hrun.normal.1 U cz th hs⟩
  have hl₁' : (wlpClear r (e y).val).treeLeaves ≤ (wlpClear r (e y).val).treeLeaves := le_refl _
  have hr₁' : (wlpClear r (e y).val).treeReadouts ≤ (wlpClear r (e y).val).treeLeaves := by
    have := Record.treeLeaves_eq (wlpClear r (e y).val); omega
  obtain ⟨r₂, hstep, E₂, _, _, Z, nm₂, e₂, hd₂, hu₂, hZc, -, hs₂, hfs₂, -, -⟩ :=
    hterm st (wlpClear r (e y).val) nm₁ e₁ ds c y _ laws hu hcl hp spot hoi hwl hd₁ hs₁ hfs₁ hsh₁'
      (by rw [he₁y, hy]; exact hR) hsp₁' htail₁
      hl₁' hr₁' (by have := Record.treeCrossings_le hrun.normal; omega)
  have hQ₂ := h₂ hF hCat hNew hK st (wlpClear r (e y).val) nm₁ e₁ ds c y laws hu hcl hp spot hoi hwl hd₁ hs₁ hfs₁
    hsh₁' (by rw [he₁y, hy]; exact hR) r₂ hstep E₂ inferInstance inferInstance Z nm₂ e₂ hd₂ hu₂ hZc hs₂ hfs₂
  rw [he₁y] at hstep
  -- the normal form
  have hQ₃ := h₃ Z r₂ nm₂ e₂ hd₂ hu₂ hZc.1 hs₂ hfs₂
  simp only [wlpOp, ← hy, (show (wlpClear r (e y).val).wlpResidual (e y).val = false by rw [hy]; exact hR),
    Bool.false_eq_true, ite_false, hstep, Option.map_some, Option.some.injEq] at hop
  subst hop
  exact h₀ r _ r₂ hQ₁ hQ₂ hQ₃

/-- **The unshaded doubled leaf keeps the invariant of the expansion** (Lemma 14.11 with Lemma 14.23): from the
descriptions of the clearing and of the term on records, and the preservation of the invariant by the clearing and
by the term; the normal form of the trees keeps it (`plusInv_normRec`). -/
theorem wlpOp_moveSpecPlus {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hclear : WLPClearSpec Kt K letters decs PM (fun s => (s.strip).clean₃ Kt))
    (hterm : WLPTermSpec K Kt letters decs PM (fun s => (s.strip).clean₃ Kt) ops lk)
    (laws : KitLaws Kt letters decs)
    (hclearP : WLPClearPlus Cat Kt K letters decs PM) (hstepP : WLPStepPlus Cat Kt K letters decs PM ops lk)
    (hresP : WLPResidualPlus D Cat K Kt letters decs PM ops lk) :
    MoveSpecPlus Cat K D Kt letters decs PM .unshadedLeaf (wlpOp ops lk normRec) := by
  intro x r d hH hA hP _ r' hop
  by_cases hR : (wlpClear r d).wlpResidual d = true
  · simp only [wlpOp, hR, ite_true] at hop
    exact hresP x r d hH hA hR hP r' hop
  refine wlpOp_stages D Cat K Kt letters decs PM ops lk hF hCat hNew hK hclear hterm laws
    (fun r r₁ => PlusInv Cat K r → PlusInv Cat K r₁) (fun r₁ r₂ => PlusInv Cat K r₁ → PlusInv Cat K r₂)
    (fun r₂ => PlusInv Cat K r₂ → PlusInv Cat K (normRec r₂)) (fun r r' => PlusInv Cat K r → PlusInv Cat K r')
    hclearP hstepP ?_ ?_ x r d hH hA (by simpa using hR) r' hop hP
  · intro Dt _ _ st r nm e hd hu hng hs hfs hr
    exact plusInv_normRec hd hu hng hs hK hfs hF hCat hNew hr
  · intro r r₁ r₂ q₁ q₂ q₃ hr
    exact q₃ (q₂ (q₁ hr))

/-- **The unshaded doubled leaf keeps the cover of the faces** (Lemma 14.11 with Lemma 14.23): from the descriptions
of the clearing and of the term on records, and the preservation of the invariant of the expansion and of the cover
of the faces by the clearing and by the term; the normal form of the trees keeps both (`plusInv_normRec`,
`faceCover_normRec`). -/
theorem wlpOp_moveSpecCover {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hclear : WLPClearSpec Kt K letters decs PM (fun s => (s.strip).clean₃ Kt))
    (hterm : WLPTermSpec K Kt letters decs PM (fun s => (s.strip).clean₃ Kt) ops lk)
    (laws : KitLaws Kt letters decs)
    (hclearP : WLPClearPlus Cat Kt K letters decs PM) (hstepP : WLPStepPlus Cat Kt K letters decs PM ops lk)
    (hclearC : WLPClearCover Cat Kt K letters decs PM) (hstepC : WLPStepCover Cat Kt K letters decs PM ops lk)
    (hresC : WLPResidualCover D Cat K Kt letters decs PM ops lk) :
    MoveSpecCover Cat K D Kt letters decs PM .unshadedLeaf (wlpOp ops lk normRec) := by
  intro x r d hH hA hP hC _ _ r' hop hP'
  by_cases hR : (wlpClear r d).wlpResidual d = true
  · simp only [wlpOp, hR, ite_true] at hop
    exact hresC x r d hH hA hR hP hC r' hop hP'
  refine wlpOp_stages D Cat K Kt letters decs PM ops lk hF hCat hNew hK hclear hterm laws
    (fun r r₁ => PlusInv Cat K r ∧ FaceCover Cat K r → PlusInv Cat K r₁ ∧ FaceCover Cat K r₁)
    (fun r₁ r₂ => PlusInv Cat K r₁ ∧ FaceCover Cat K r₁ → PlusInv Cat K r₂ ∧ FaceCover Cat K r₂)
    (fun r₂ => PlusInv Cat K r₂ ∧ FaceCover Cat K r₂ → FaceCover Cat K (normRec r₂))
    (fun r r' => PlusInv Cat K r ∧ FaceCover Cat K r → FaceCover Cat K r')
    ?_ ?_ ?_ ?_ x r d hH hA (by simpa using hR) r' hop ⟨hP, hC⟩
  · intro hF hCat hNew hK Dt _ _ st r nm e ds c d laws hd hu hrun hon hfs hp spot hoi hwl nm' e' hd' he' hs' hfs'
      hg' hsh' hI
    have h₁ := hclearP hF hCat hNew hK st r nm e ds c d laws hd hu hrun hon hfs hp spot hoi hwl nm' e' hd' he' hs'
      hfs' hg' hsh' hI.1
    exact ⟨h₁, hclearC hF hCat hNew hK st r nm e ds c d laws hd hu hrun hon hfs hp spot hoi hwl nm' e' hd' he' hs'
      hfs' hg' hsh' hI.1 hI.2 h₁⟩
  · intro hF hCat hNew hK Dt _ _ st r₁ nm e ds c d laws hu hcl hp spot hoi hwl hd hs hfs hsh hres r' hstep E _ _ Z
      nm' e' hd' hu' hZc hs' hfs' hI
    have h₂ := hstepP hF hCat hNew hK st r₁ nm e ds c d laws hu hcl hp spot hoi hwl hd hs hfs hsh hres r' hstep E
      inferInstance inferInstance Z nm' e' hd' hu' hZc hs' hfs' hI.1
    exact ⟨h₂, hstepC hF hCat hNew hK st r₁ nm e ds c d laws hu hcl hp spot hoi hwl hd hs hfs hsh hres r' hstep E
      inferInstance inferInstance Z nm' e' hd' hu' hZc hs' hfs' hI.1 hI.2 h₂⟩
  · intro Dt _ _ st r nm e hd hu hng hs hfs hI
    exact faceCover_normRec hd hu hng hs hK hfs hF hCat hNew hI.1 hI.2
  · intro r r₁ r₂ q₁ q₂ q₃ hI
    exact q₃ (q₂ (q₁ hI))

/-- **The unshaded doubled leaf keeps the invariant of the expansion, the cover of the faces and the split readout
leaves** (Lemma 14.11 with Lemma 14.23). -/
theorem wlpOp_moveSpecPlusCover {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hclear : WLPClearSpec Kt K letters decs PM (fun s => (s.strip).clean₃ Kt))
    (hterm : WLPTermSpec K Kt letters decs PM (fun s => (s.strip).clean₃ Kt) ops lk)
    (laws : KitLaws Kt letters decs)
    (hclearP : WLPClearPlus Cat Kt K letters decs PM) (hstepP : WLPStepPlus Cat Kt K letters decs PM ops lk)
    (hclearC : WLPClearCover Cat Kt K letters decs PM) (hstepC : WLPStepCover Cat Kt K letters decs PM ops lk)
    (hresP : WLPResidualPlus D Cat K Kt letters decs PM ops lk)
    (hresC : WLPResidualCover D Cat K Kt letters decs PM ops lk)
    (hRS : MoveSpecReadouts Cat K D Kt letters decs PM .unshadedLeaf (wlpOp ops lk normRec)) :
    MoveSpecPlusCover Cat K D Kt letters decs PM .unshadedLeaf (wlpOp ops lk normRec) :=
  moveSpecPlusCover_of Cat K D Kt letters decs PM
    (wlpOp_moveSpecPlus D Cat K Kt letters decs PM ops lk hF hCat hNew hK hclear hterm laws hclearP hstepP hresP)
    (wlpOp_moveSpecCover D Cat K Kt letters decs PM ops lk hF hCat hNew hK hclear hterm laws hclearP hstepP
      hclearC hstepC hresC) hRS

end Move

end SymPlGH.Paper.Section14Record
