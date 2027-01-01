module

public import SymPlGH.Paper.Section14CompositeBodiesWBTerm
public import SymPlGH.Paper.Section14RecordMoveWBAssembly
public import SymPlGH.Paper.Section14RecordMoveWBClearCore

/-!
# The constructions (C1) at the unshaded bigon (Theorem 14.10 on records; Section 14.10, Lemma 14.43)

Where the unshaded bigon applies on a record of the run, the record after the two clearings of vertices and the record
after the first pass have sound forms and their disk faces are faces (`wbClears_canon`, `wbPasses_next`); so the
clearing grows the record (`bGrow_wbClearRec`), node `0` having one disc. The term and the normal form of the trees
grow the record, so the unshaded bigon checks the constructions (`ubOp_moveSpecBodies_stages`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp) {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {Pd : PlusData} {Cat : PlusCatalogue Pd} {leg : ℕ → ℕ → ℕ → Letter → CExpr Pd.R.signature} {Dc Bc Lc c : ℕ}

/-- **The unshaded bigon checks the constructions (C1)** (Theorem 14.10 on records), when every wire of the kit
spells at most `c` letters. -/
theorem ubOp_moveSpecBodies_stages (hK : K.DetachedLocal) (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (laws : KitLaws Kt letters decs) (hrot : ops₀.rotInv = true) (PL : PassLaws Kt letters)
    (hmc : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) (hw : ∀ w, (Cat.wl (K.wire w)).length ≤ c) :
    MoveSpecBodies D K Kt letters decs PM Cat leg Dc Bc Lc c .unshadedBigon
      (ubOp (Record.wbClearRec ops₀)
        (fun r₀ i => let v := Record.vacRec ops₀ r₀ i
          (Record.visitRec ops₀ v i).mergeCloseRoot ops₀ i (v.hasQ i)) normRec) := by
  intro x r r' d hH hA hN0 hop
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, -⟩ := id hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨x₀, hwb, hx₀⟩ := wbAt_of_applies hde hu hA
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false x₀
  obtain ⟨c₀, spot⟩ := exists_spot hu hp
  have hoi := OState.openInv_liftAt hu hp spot
  have hwbL : WBAt (st.liftAt c₀) x₀ := ⟨hwb.move, hwb.white, hwb.shoreL⟩
  have hS := hrun.stageInv hon
  have hD₀ := denotesE_canon_liftAt hu hcl hp spot hde
  obtain ⟨nm₂, e₂, he₂, hD₂, hS₂, hF₂, hP₂⟩ := wbClears_canon hK PL hmc laws hu hcl hp spot hoi hwbL hD₀ hS hfs
    hrun.normal
  obtain ⟨G₅, G₆⟩ := wbStages_ghostFree hu hp spot hoi hwbL hcl
  have hpX : (st.liftAt c₀).pieces = [.face ds] := hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hS₃, -, -, hF₃, hfi₂, hfi₃⟩ :=
    wbPasses_next ops₀ hrot PL hmc hbank hK laws hoi hwbL hpX G₅ G₆ hD₂ hS₂ hF₂ hP₂
  have hi₂ : (e₂ x₀).val = (e x₀).val := he₂ x₀
  have hgr₂ : ((r.clearVertex (e x₀).val).clearVertex (r.graph.F (e x₀).val)).graph = r.graph := by
    rw [Record.clearVertex_graph, Record.clearVertex_graph]
  rw [hi₂, hgr₂] at hS₃ hF₃ hfi₃
  rw [hi₂] at hfi₂
  have gC : Record.BGrow Cat leg K Dc Bc Lc c r (Record.wbClearRec ops₀ r (e x₀).val) :=
    bGrow_wbClearRec ops₀ hK hN0.shape hS₂ hF₂ hfi₂ hS₃ hF₃ hfi₃
  simp only [ubOp, Option.some.injEq] at hop
  subst hop
  rw [← hx₀]
  have g := gC.trans ((bGrow_wbTerm hD hB hL hw ops₀ _ (e x₀).val).trans (bGrow_normRec _))
  exact ⟨g.ext, g.forms, fun Rf hR hF => g.step Rf hR hF⟩

end SymPlGH.Paper.Section14Composite
