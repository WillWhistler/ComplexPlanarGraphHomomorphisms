module

public import SymPlGH.Paper.Section14RecordMoveM2Assembly
public import SymPlGH.Paper.Section14RecordPlusRunInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseStub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormStub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotView
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14RecordMoveM2RunFromFaces
public import SymPlGH.Paper.Section14RecordMoveM2FacesBoundary
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2ViewContent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Covered
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCover

/-!
# The contraction keeps the invariant of the expansion (Lemma 14.8, Lemma 14.23)

The contraction on records (`m2Op`) is taken through records whose diagrams are those of `D⁺` after each operation:

* the **rotated view** (`Record.m2RotView`): after the rotation of the content of the white face around `z`
  (`m2RotStage`), the list of darts of that face is read from `R (L z)` on, so that its reading starts as the rotated
  content does; the contraction reads it as the rotated record (`m2Core_rotDarts`);
* the **subdivision** (`m2Subdiv`): the contraction with its cups, with the merged tree before its normal form and the
  items of the readings before the steps of the normal form;
* the record after the steps of the normal form, which is the contraction with its cups (`m2Core`) when the tree of
  `x` is not a leg that ends nowhere, and otherwise a record that still has the crossing `K₀` over that leg
  (`Record.StubAt`), its two sides adjacent in the face of the content after the cups (`Record.StubSides`), before
  its removal and the closing (`m2CloseStage`).

The four statements (`M2RotPlus`, `M2SubdivPlus`, `M2NormPlus`, `M2ClosePlus`) say that each operation keeps the
invariant of the expansion (`PlusInv`), at a record of the run where the contraction applies, under the facts of
`m2_moveSpec_of`; with the agreement of the contraction on the rotated record and on its view (`M2ViewAgree`) they
give the invariant after the move (`m2Op_moveSpecPlus_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The records along the contraction -/

/-- **The view of the rotated record**: when the content of the white face around `z` was rotated, the list of darts of
that face read from `R (L z)` on, with its entries. -/
def Record.m2RotView {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (r : Record) (d : ℕ) : Record :=
  if r.m2Wrap d then
    (m2RotStage ops r d).rotDarts (r.m2WhiteIdx d) ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d))))
  else r

/-- **The contraction with its cups before the normal form** (Lemma 14.8 on records): as `m2Core`, with the merged tree
before its normal form and the items of the readings before the steps of the normal form (without the two sides of
the crossing `K₀` when the interval has no piece). The program and the expressions are those of `m2Core`. -/
def m2Subdiv (r : Record) (d : ℕ) : Option Record :=
  let g := r.graph
  let z := r.m2z d
  let b := g.R z
  let rc := g.R (g.L z)
  let ra := g.m2ra z
  let a := g.R ra
  let Lb := g.L b
  let keep := g.m2Keep z
  let rank := rankBelow keep
  let B := r.keyBound
  let K₀ := 2 * B
  let K₁ := 2 * B + 1
  let tx := r.rerootAt B ra
  let tx' := r.rerootAt B rc
  let Fz := r.m2Interval z
  let ps := intervalPieces Fz
  let wy := m2Write r.program ps
  let nf := (m2Merge ps K₀ wy.2 tx tx').norm (wy.1, K₁)
  let steps := m2Steps ps K₀ nf.2.2
  let relab := relabel B (tx.keys ++ tx'.keys)
  let pn := pieceNodes r.program ps
  let rest := r.vertexTrees.filter fun v => !(r.atVertex v.1 b || v.1 == z || r.atVertex v.1 rc)
  let entry (old : ℕ → List RItem) (i : ℕ) : List RItem :=
    if ps = [] then m2EntryBare old Lb rc ra (r.stretchItems a).length (r.stretchItems (g.L z)).length
      (intervalItems Fz) i
    else m2Entry old Lb rc ra (r.stretchItems a).length (r.stretchItems (g.L z)).length (intervalItems Fz) K₀ wy.2 i
  let face (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
    let old := fun i => (faceItems f i).map relab
    let darts := f.1.filter keep
    (darts.map rank, darts.map (entry old),
      if ra ∈ f.1 then cupChainTop pn f.2.2 r.exprs.length else f.2.2)
  let cupFace := (r.faces.find? fun f => decide (ra ∈ f.1)).getD ([], [], 0)
  let cupE := fun i => fuseSteps steps (m2Entry (fun j => (faceItems cupFace j).map relab) Lb rc ra
    (r.stretchItems a).length (r.stretchItems (g.L z)).length (intervalItems Fz) K₀ wy.2 i)
  let pos := m2CupPos nf.2.1.1 (cupFace.1.filter keep) cupE ra (r.stretchItems a).length
  let form := (r.forms.find? fun fm => fm.node == cupFace.2.2).getD ⟨cupFace.2.2, none, none, cupFace.2.2⟩
  let n₀ := r.exprs.length
  let n₁ := n₀ + pn.length
  some { graph := g.m2Code z
         vertexTrees := (rank ra, m2Merge ps K₀ wy.2 tx tx') :: rest.map fun v => (rank v.1, v.2)
         stretches := ((List.range g.count).filter fun i => keep i && g.shadedAt i).map fun i =>
           (rank i, r.stretchOf i ++ if i = a then Fz else [])
         faces := r.faces.map face
         program := nf.2.1.1
         exprs := r.exprs ++ cupChain nf.2.1.1 pn cupFace.2.2 pos n₀ ++ cupChain nf.2.1.1 pn form.map pos n₁
         forms := if pn = [] then r.forms else
           r.forms.filter (fun fm => fm.node ≠ cupFace.2.2) ++
             [⟨cupChainTop pn cupFace.2.2 n₀, form.right, form.left, cupChainTop pn form.map n₁⟩]
         q := r.q }

/-! ## The statements for the operations -/

section Stages

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The facts at a record of the run where the contraction applies** (those of `m2_moveSpec_of`). -/
def M2Facts {Dt : Type} [Fintype Dt] [DecidableEq Dt] (r : Record) (nm : Naming) (d : ℕ) (st : OState Dt) : Prop :=
  Denotes Kt K r nm st ∧ UInv Kt letters decs PM st ∧ st.Clean ∧ RunInv K r ∧ r.FormsSound K Kt ∧
    (∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) ∧
    Nonempty (M2Run Kt K letters decs PM r nm d st)

/-- **The contraction reads the rotated record as its view.** -/
def M2ViewAgree : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ),
    M2Facts Kt K letters decs PM r nm d st → m2Core (m2RotStage ops r d) d = m2Core (r.m2RotView ops d) d

/-- **The rotation, read on the view, keeps the invariant of the expansion.** -/
def M2RotPlus (ops' : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    Prop :=
  ops'.rotInv = true → KitLaws Kt letters decs → K.A.dim = Kt.dim → PassLaws Kt letters →
    MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f) → (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
    Cat.RotCovered K ops' →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ),
    M2Facts Kt K letters decs PM r nm d st → Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
    (∀ ws, Cat.WordsListed ws) → (∀ ws, Cat.OldWords ws) →
    FaceCover Cat K r → PlusInv Cat K r → ExprsTgtShape r.exprs → r.RotSides → PlusInv Cat K (r.m2RotView ops' d)

/-- **The rotation, read on the view, keeps the cover of the faces.** -/
def M2RotCover (ops' : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    Prop :=
  ops'.rotInv = true → KitLaws Kt letters decs → K.A.dim = Kt.dim → PassLaws Kt letters →
    MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f) → (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
    Cat.RotCovered K ops' →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ),
    M2Facts Kt K letters decs PM r nm d st → Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
    (∀ ws, Cat.WordsListed ws) → (∀ ws, Cat.OldWords ws) →
    FaceCover Cat K r → PlusInv Cat K r → FaceCover Cat K (r.m2RotView ops' d)

/-- **The subdivision keeps the invariant of the expansion.** -/
def M2SubdivPlus : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ),
    M2Facts Kt K letters decs PM r nm d st → Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
    (∀ ws, Cat.WordsListed ws) → (∀ ws, Cat.OldWords ws) → FaceCover Cat K (r.m2RotView ops d) →
    ∀ r₁, m2Core (r.m2RotView ops d) d = some r₁ → RunInvCore K r₁ →
    RunInvCore K (m2RotStage ops r d) → (r.m2RotView ops d).ContentItems K →
    (∀ f ∈ (r.m2RotView ops d).faces, ∃ fm ∈ (r.m2RotView ops d).forms, fm.node = f.2.2) →
    (∀ f ∈ (r.m2RotView ops d).faces, (nodeValue K (r.m2RotView ops d) f.2.2).tgt =
      (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord) → PlusInv Cat K (r.m2RotView ops d) →
    ∀ rs, m2Subdiv (r.m2RotView ops d) d = some rs → PlusInv Cat K rs

/-- **The steps of the normal form keep the invariant of the expansion**: they give the contraction with its cups,
or, when the tree of `x` is a leg that ends nowhere and the interval has a piece, a record with the crossing `K₀` over
that leg still present. -/
def M2NormPlus : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ),
    M2Facts Kt K letters decs PM r nm d st → Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
    ∀ rs r₁, m2Subdiv (r.m2RotView ops d) d = some rs →
    m2Core (r.m2RotView ops d) d = some r₁ → RunInvCore K r₁ → PlusInv Cat K rs →
    ((m2RotStage ops r d).m2Dead d = false → PlusInv Cat K r₁) ∧
    ((m2RotStage ops r d).m2Dead d = true → ∃ r₀, Record.StubAt r₀ r₁ (2 * (m2RotStage ops r d).keyBound)
      ((m2RotStage ops r d).m2Wy d).2 ∧
      Record.StubSides r₀ (2 * (m2RotStage ops r d).keyBound) ((m2RotStage ops r d).m2Wy d).2
        ((m2RotStage ops r d).m2CupTop d) ((m2RotStage ops r d).m2CloseAt d) ∧ PlusInv Cat K r₀)

/-- **The removal of the crossing `K₀` with the closing keeps the invariant of the expansion.** -/
def M2ClosePlus : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ),
    M2Facts Kt K letters decs PM r nm d st → Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
    (m2RotStage ops r d).m2Dead d = true →
    ∀ r₁ r₀, m2Core (r.m2RotView ops d) d = some r₁ →
    Record.StubAt r₀ r₁ (2 * (m2RotStage ops r d).keyBound) ((m2RotStage ops r d).m2Wy d).2 →
    Record.StubSides r₀ (2 * (m2RotStage ops r d).keyBound) ((m2RotStage ops r d).m2Wy d).2
      ((m2RotStage ops r d).m2CupTop d) ((m2RotStage ops r d).m2CloseAt d) → PlusInv Cat K r₀ →
    RunInvCore K r₁ →
    (∀ T, r₁.exprLegs K ((m2RotStage ops r d).m2CupTop d) = some ([], T) → ∃ c e,
      splitItems r₁.program ((m2RotStage ops r d).m2CloseAt d) T = some c ∧
      splitItems r₁.program (2 * (r₁.program.word ((m2RotStage ops r d).m2Wy d).2).length) c.2 = some e ∧
      itemsWord r₁.program e.1 = WordNode.dualWord (r₁.program.word ((m2RotStage ops r d).m2Wy d).2) ++
        r₁.program.word ((m2RotStage ops r d).m2Wy d).2) →
    RunInv K (m2CloseStage true ((m2RotStage ops r d).m2CupTop d) ((m2RotStage ops r d).m2CloseAt d)
      ((m2RotStage ops r d).m2Wy d).2 r₁) →
    PlusInv Cat K (m2CloseStage true ((m2RotStage ops r d).m2CupTop d) ((m2RotStage ops r d).m2CloseAt d)
      ((m2RotStage ops r d).m2Wy d).2 r₁)

end Stages

/-! ## The contraction -/

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

theorem m2Core_isSome (r : Record) (d : ℕ) : ∃ r₁, m2Core r d = some r₁ := ⟨_, rfl⟩

theorem m2Subdiv_isSome (r : Record) (d : ℕ) : ∃ r₁, m2Subdiv r d = some r₁ := ⟨_, rfl⟩

/-- **The contraction keeps the invariant of the expansion** (Lemma 14.8 with Lemma 14.23): from the agreement of the
contraction on the rotated record and on its view, and the preservation of the invariant by the rotation, the
subdivision, the steps of the normal form and the closing. -/
theorem m2Op_moveSpecPlus_of
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrc : Cat.RotCovered K ops)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hView : M2ViewAgree Kt K letters decs PM ops) (hRot : M2RotPlus Cat Kt K letters decs PM ops)
    (hRotC : M2RotCover Cat Kt K letters decs PM ops)
    (hSub : M2SubdivPlus Cat Kt K letters decs PM ops) (hNorm : M2NormPlus Cat Kt K letters decs PM ops)
    (hClose : M2ClosePlus Cat Kt K letters decs PM ops) :
    ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .contraction d →
      PlusInv Cat K r ∧ FaceCover Cat K r → ExprsTgtShape r.exprs → r.RotSides → ∀ r', m2Op ops r d = some r' →
        PlusInv Cat K r' := by
  intro x r d hH hA ⟨hP, hcv⟩ hT hrs r' hop
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, -⟩ := hH
  have R := m2_record_run (letters := letters) (decs := decs) (PM := PM) hden hu hA
  have facts : M2Facts Kt K letters decs PM r nm d st := ⟨hden, hu, hcl, hrun, hfs, hon, R⟩
  have hP₁ := hRot hrot laws hdim PL MC hbank hrc st r nm d facts hF hCat hNew hK hWL hOW hcv hP hT hrs
  have hcv₁ := hRotC hrot laws hdim PL MC hbank hrc st r nm d facts hF hCat hNew hK hWL hOW hcv hP
  have hC₀ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).1
  have hFS₀ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).2
  have hCF : ∀ f ∈ (r.m2RotView ops d).faces, ∃ fm ∈ (r.m2RotView ops d).forms, fm.node = f.2.2 := by
    unfold Record.m2RotView
    split_ifs with hw
    · intro f hf
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hf
      have hn' : n < (m2RotStage ops r d).faces.length := by simpa [Record.rotDarts] using hn
      have e : ((((m2RotStage ops r d).rotDarts (r.m2WhiteIdx d)
          ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).faces)[n]).2.2 =
          ((m2RotStage ops r d).faces[n]).2.2 := by
        simp only [Record.rotDarts, List.getElem_modify]
        split <;> rfl
      rw [e]
      exact hFS₀.2 _ (List.getElem_mem hn')
    · exact hfs.2
  obtain ⟨r₁, hcore⟩ := m2Core_isSome (r.m2RotView ops d) d
  obtain ⟨rs, hs⟩ := m2Subdiv_isSome (r.m2RotView ops d) d
  obtain ⟨R₀⟩ := R
  obtain ⟨hC₂, -, hcut, hrc, -⟩ := m2_stage_facts_of_faces ops hrot laws hK hdim PL MC hbank
      (fun hu hD hI hK R => R.m2FaceItems hu hD hI hK)
      (fun hu hD hI hK R => R.m2CupItems hu hD hI hK)
      (fun hu hD hI hK R => R.m2CupCut hu hD hI hK)
      (fun hu hD hI hK R => R.m2DeadItems hu hD hI hK)
      hden hu hcl hrun hfs hon R₀ (by rw [hView st r nm d facts]; exact hcore)
  have hVc : (r.m2RotView ops d).ContentItems K ∧ ∀ f ∈ (r.m2RotView ops d).faces,
      (nodeValue K (r.m2RotView ops d) f.2.2).tgt = (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord := by
    unfold Record.m2RotView
    split_ifs with hw
    · exact m2RotStage_rotDarts_content ops hrot hrun hfs hK hdim PL MC hbank
        (m2RotStage_progOn (d := d) ops hrun hon) hw
    · exact ⟨hrun.contentItems, hrun.contentWord⟩
  have hPs := hSub st r nm d facts hF hCat hNew hK hWL hOW hcv₁ r₁ hcore hC₂ hC₀ hVc.1 hCF hVc.2 hP₁ rs hs
  have hN := hNorm st r nm d facts hF hCat hNew hK rs r₁ hs hcore hC₂ hPs
  have hop' : m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₁ = r' := by
    unfold m2Op at hop
    dsimp only at hop
    rw [hView st r nm d facts, hcore] at hop
    simpa using hop
  rw [← hop']
  cases hdead : (m2RotStage ops r d).m2Dead d
  · simp only [m2CloseStage, Bool.false_eq_true, ↓reduceIte]
    exact hN.1 hdead
  · obtain ⟨r₀, hst, hsd, hP₀⟩ := hN.2 hdead
    rw [hdead] at hrc
    exact hClose st r nm d facts hF hCat hNew hK hdead r₁ r₀ hcore hst hsd hP₀ hC₂ (hcut hdead) hrc

end Move

end SymPlGH.Paper.Section14Record
