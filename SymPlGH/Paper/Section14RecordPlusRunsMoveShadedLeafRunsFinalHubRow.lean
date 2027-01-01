module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubRec
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedSteps

/-!
# The final digon: the row of the hub (Lemma 14.39(d))

From the record after the first retirement (`Record.slFin₁`) the closed tree of the hub is made one tree
(`Record.slHubRec`, a re-rooting that renames nothing), put into a box with the box of the hub
(`Record.slHubBoxed`: `Record.treeBoxed` at the place of the tree of the hub, the fresh keys above the keys of the
record after the first retirement), and its fresh crossings re-noded to the record before the last retirement
(`Record.slHubDone`). With the two last steps as steps of the row, the row of the hub holds (`slHubRow_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N N' : ℕ)

/-- The fresh keys of the items of the closed tree of the hub. -/
def slHubKf : ℕ → ℕ := fun j => (r.slFin₁ ops scale R d N).sbKeyBound + j

/-- **The closed tree of the hub put into the box of the hub.** -/
def slHubBoxed : Record :=
  (r.slHubRec ops scale R d N).treeBoxed (r.sbParts d).ix (r.slTh₀ d) (r.slHubKf ops scale R d N)
    (r.slBoxH ops scale d N N').2.node

end Record

section Bigon

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The two darts of the shaded bigon are distinct.** -/
theorem sl_sbE_ne {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ} (ha : Applies r .shadedLeaf d) :
    r.graph.sbE₁ d ≠ r.graph.sbE₂ d := by
  obtain ⟨y, y₁, -, -, two, -, -, he₁, -, -⟩ := sl_bigon_of_applies hd hu ha
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have he₂ : (e (SymPlGH.Decision.Even.Open.facePerm st.S y₁)).val = r.graph.sbE₂ d := by rw [hF, he₁]; rfl
  intro h
  exact two.1 (e.injective (Fin.ext (by rw [he₂, he₁]; exact h)))

end Bigon

section Row

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The box of the closed tree of the hub and the re-noding of its fresh crossings**, as steps of the row, at the
records of the run in the final digon, with the keys of the trees after the first retirement distinct. -/
def SLHubBoxSteps : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N N' : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    r.graph.slFinal d = true →
    r.graph.slSide d = true → test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
    test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N' →
      ((r.slFin₁ ops scale r' d N).trees.flatMap RTree.keys).Nodup ∧
      Record.RunLink Cat K (r.slHubRec ops scale r' d N) (r.slHubBoxed ops scale r' d N N') ∧
      Record.RunLink Cat K (r.slHubBoxed ops scale r' d N N') (r.slHubDone ops scale r' d N N')

variable {D Cat K Kt letters decs PM ops test scale}

/-- **The row of the hub** (see the head of the file). -/
theorem slHubRow_of (hSteps : SLHubBoxSteps D Cat K Kt letters decs PM ops test scale) :
    SLHubRow D Cat K Kt letters decs PM ops test scale := by
  intro x r r' d N N' hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN hN'
  obtain ⟨hkeys, h₂, h₃⟩ := hSteps x r r' d N N' hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN hN'
  have hI := hH.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hS := slShape_of_denotes hde hu hI ha
  have h₁ := Record.slHubRec_rerootItems ops scale r r' d N hside hS.ix_lt hS.ix_ne hI.stretchesKeyed.1
    (sl_sbE_ne hde hu ha) hkeys
  exact ⟨[r.slHubRec ops scale r' d N, r.slHubBoxed ops scale r' d N N', r.slHubDone ops scale r' d N N'],
    .cons_cons (Record.RunLink.reroot h₁) (.cons_cons h₂ (.cons_cons h₃ (.singleton _))), rfl⟩

end Row

end SymPlGH.Paper.Section14Record
