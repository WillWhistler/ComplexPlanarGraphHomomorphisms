module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesAll
public import SymPlGH.Paper.Section14RecordMoveM2RunDen
public import SymPlGH.Paper.Section14RecordMoveM2RunItemsTrees

/-!
# The record after the contraction describes the cleaned state (Lemma 14.8, Lemma 14.23)

The record after the contraction describes the cleaned state after the move (`m2_denotes`): the rotated record agrees
with the record and keeps the invariants of the run but those of the contents, the record after the closing agrees with
the record after the core, and the faces of the cleaned state are matched by its faces (`M2Run.next_faces`), through
the contents of the rotated record on the views of the faces (`m2RotStage_faces_match`, `m2RotStage_view`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The record after the contraction describes the cleaned state after the move.** -/
theorem m2_denotes
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) :
    ∀ {r r' : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      Denotes Kt K r nm st → UInv Kt letters decs PM st → st.Clean → RunInv K r → r.FormsSound K Kt →
      (∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) →
      (R : M2Run Kt K letters decs PM r nm d st) → m2Op ops r d = some r' →
      Denotes Kt K r' ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) (R.next.clean₃ Kt) := by
  intro r r' nm Dt _ _ st d hD hu hc hI hFS hon R h
  obtain ⟨r₂, h₂, rfl⟩ := m2Op_eq ops h
  set r₁ := m2RotStage ops r d with hr₁
  have hA : M2RotAgree r r₁ := m2RotStage_agree ops r d
  have hI₁ := (m2RotStage_runInvCore (d := d) ops hrot hI hFS hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hI hon)).1
  have hu'' := (uinv_clean₃ laws (R.next_spec hu laws).1).1
  have hC := m2CloseStage_agree (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂
  obtain ⟨hx₀, hx₀', hz₀⟩ := R.record_facts hu
  obtain ⟨hx, hx', -⟩ := hA.vertex_facts d hx₀ hx₀' hz₀
  have hB₂ : Backward r₂.program := m2Core_backward hI₁ h₂ hx hx' Kt
  have hbel₂ : ∀ e ∈ r₂.exprs, e.NodesBelow r₂.program.length := m2Core_exprsBelow hI₁ h₂
  have hitems₂ : ∀ f ∈ r₂.faces, ∀ its ∈ f.2.1, ∀ it ∈ its, it.node < r₂.program.length := by
    intro f hf its hits it hit
    have hall : it ∈ r₂.allItems := List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩
    obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (R.core_itemsOfTrees hu hI hA hI₁ h₂ it hall)
    exact (RTree.mem_ritems t (m2Core_treesBelow hI₁ h₂ hx hx' Kt t ht) it hit').2
  have hcf₁ : ∀ f ∈ r₁.faces, f.2.2 < r₁.exprs.length := fun f hf => by
    obtain ⟨tgt, hl⟩ := hI₁.contentLegs f hf
    exact lt_of_exprLegs_some hl
  have hVw : ∀ f ∈ r₁.faces, (nodeValue K r₁ f.2.2).tgt = (r.m2View d f).flatMap r₁.itemWord := fun f hf => by
    obtain ⟨-, -, -, h⟩ := m2RotStage_view (d := d) ops hI hFS hK f hf
    exact h
  have hRot := m2RotStage_faces_match (d := d) ops hI hFS hK nm st.ltr
  exact R.denotes_close hD hu hc hI laws hA hI₁ h₂ hu'' hC fun e₃ he₃ =>
    R.next_faces hD hu hc hI hK laws hA hI₁ h₂ hB₂ hbel₂ hitems₂ hcf₁ hVw hRot e₃ he₃

end SymPlGH.Paper.Section14Record
