module

public import SymPlGH.Paper.Section14RecordEntranceHolds
public import SymPlGH.Paper.Section14RecordEntranceRunInvForms
public import SymPlGH.Paper.Section14RecordSeedDenotesNames

/-!
# The record of the entrance with forms holds (Lemma 14.21)

The record of `D₀` with the base-vector forms of its contents (`entranceWithForms`) has the drawing, the trees and the
stretches of the record of `D₀` (`entranceAt`) and its program followed by one leaf for each bank wire. The trees refer
to the program of `D₀` only, so they read the same trees, strings and readouts in the longer program
(`RTree.toCTree_append`, `WordProgram.word_append`). With the faces of its open state (`entranceWithForms_faces`), the
record holds at the open state `entranceState` with the naming `entNaming` (`entranceWithForms_holds`), as the record
of `D₀` does (`entrance_holds_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked

/-- A relation between two lists holds elementwise for a weaker relation that may use the membership of the right
element. -/
theorem forall₂_imp_mem_right_of {α β : Type} {R S : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a b, b ∈ l₂ → R a b → S a b) → List.Forall₂ S l₁ l₂
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h t, H =>
    .cons (H _ _ List.mem_cons_self h) (forall₂_imp_mem_right_of t fun a b hb => H a b (List.mem_cons_of_mem _ hb))

mutual
/-- **The nodes of the readout leaves of a tree lie below every bound of its nodes.** -/
theorem RTree.readout_node_below (b : ℕ) : ∀ t : RTree, t.NodesBelow b → ∀ o ∈ t.readoutLeaves, o.2.2.1 < b
  | .equality cs, h, o, ho => RForest.readout_node_below b cs h o ho
  | .crossing _ _ _ c, h, o, ho => RTree.readout_node_below b c h.2 o ho
  | .readout _ _ p _, h, o, ho => by
    simp only [RTree.readoutLeaves, List.mem_singleton] at ho
    subst ho
    exact h
  | .corner _, _, o, ho => by simp [RTree.readoutLeaves] at ho

/-- **The nodes of the readout leaves of a forest lie below every bound of its nodes.** -/
theorem RForest.readout_node_below (b : ℕ) : ∀ cs : RForest, cs.NodesBelow b → ∀ o ∈ cs.readoutLeaves, o.2.2.1 < b
  | .nil, _, o, ho => by simp [RForest.readoutLeaves] at ho
  | .cons t rest, h, o, ho => by
    simp only [RForest.readoutLeaves, List.mem_append] at ho
    rcases ho with ho | ho
    · exact RTree.readout_node_below b t h.1 o ho
    · exact RForest.readout_node_below b rest h.2 o ho
end

/-- A program refers backwards when a longer program does. -/
theorem backward_of_append {ws more : WordProgram} (h : Backward (ws ++ more)) : Backward ws := by
  intro i hi
  have h' := h i (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at h'

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable {C : EntranceCodes} {x : Input D} {wt : PublicExteriorSite (seedGraph x) → ℕ}
variable {Kt : OpenKit} {EK : EntKit Kt} {vcp : PublicExteriorSite (seedGraph x) → VCoupon} {K : RecordKit}
  {lettersO : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The exponent of the record of `D₀` with forms** is `|E|/2`. -/
theorem entranceWithForms_q (ops : KitFormOps K Kt lettersO bank Gen) (B : EntranceBoxData) (banks : List ℕ) :
    (entranceWithForms C x wt ops B banks).q = edges D x / 2 := by
  obtain ⟨d₀, ds, hS⟩ := faceStarts_cons x
  obtain ⟨hext, -⟩ := facesStep_first_val C x wt K ops B banks d₀ ds (entranceBase C x wt K banks)
  obtain ⟨es, hes⟩ := hext
  have hpush : ∀ (es : List ENode) (r : Record), (r.pushExprs es).q = r.q := by
    intro es
    induction es with
    | nil => intro r; rfl
    | cons e es ih => intro r; exact ih (r.pushExpr e)
  unfold entranceWithForms
  rw [hS]
  simp only
  rw [hes, hpush]
  rfl

/-- **The record of `D₀` with forms holds** (Lemma 14.21): from the class wires and readouts of the kit at the
entrance (`EntranceTreeKit`), the boxes of the entrance (`EntranceValueKit`), the sectors and pairs of its faces
(`EntranceFaceKit`), the invariant of the seed state, the plane maps closed under the fixed scalars of the entrance,
the invariants of the run, the letters of its program and its base-vector forms. -/
theorem entranceWithForms_holds {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (ops : KitFormOps K Kt lettersO bank Gen) (B : EntranceBoxData) (banks : List ℕ)
    (hT : EntranceTreeKit C x wt EK vcp) (hV : EntranceValueKit C x wt EK vcp K letters)
    (hK : EntranceFaceKit C x wt EK vcp K) (hdim : K.A.dim = Kt.dim)
    (hU : UInv Kt letters decs PM ((instSeedMap x).ustate EK vcp (instCn x)))
    (hsc : ∀ w t, PM.mem w t → PM.mem w fun l => entranceScale C x wt K * t l)
    (hrun : RunInv K (entranceWithForms C x wt ops B banks))
    (hword : ∀ p < (entranceWithForms C x wt ops B banks).program.length,
      MagicBlocks.OnWord letters ((entranceWithForms C x wt ops B banks).program.word p))
    (hforms : (entranceWithForms C x wt ops B banks).FormsSound K Kt) :
    Holds D K Kt letters decs PM x (entranceWithForms C x wt ops B banks) := by
  obtain ⟨hg, hvt, hst, -⟩ := entranceWithForms_shape C x wt K ops B banks
  have hp := entranceWithForms_program (C := C) (x := x) (wt := wt) (K := K) (ops := ops) (B := B) (banks := banks)
  have hq := entranceWithForms_q (C := C) (x := x) (wt := wt) ops B banks
  have hB : Backward (entranceAt C x wt).program := by
    have h := hrun.backward
    rw [hp] at h
    exact backward_of_append h
  have hbelow := entrance_treesBelow x C wt
  have htrees : (entranceWithForms C x wt ops B banks).trees = (entranceAt C x wt).trees := by
    simp only [Record.trees, hvt, hst, entrance_stretches]
  have htoC : ∀ w ∈ (entranceAt C x wt).vertexTrees, ∀ nm : Naming,
      w.2.toCTree (entranceWithForms C x wt ops B banks).program nm = w.2.toCTree (entranceAt C x wt).program nm := by
    intro w hw nm
    rw [hp]
    exact RTree.toCTree_append _ _ hB nm nm w.2
      (hbelow w.2 (List.mem_append_left _ (List.mem_map_of_mem hw))) fun _ _ _ _ => rfl
  have hct : ∀ nm : Naming, (entranceWithForms C x wt ops B banks).ctrees nm = (entranceAt C x wt).ctrees nm := by
    intro nm
    simp only [Record.ctrees, hvt, hst, entrance_stretches, List.flatMap_nil, List.append_nil]
    exact List.map_congr_left fun w hw => htoC w hw nm
  have hstr : ∀ nm : Naming,
      (entranceWithForms C x wt ops B banks).strandTrees nm = (entranceAt C x wt).strandTrees nm := by
    intro nm
    simp only [Record.strandTrees, hvt, hst, hg, entrance_stretches, entrance_graph, List.flatMap_nil,
      List.append_nil]
    exact List.map_congr_left fun w hw => by rw [htoC w hw nm]
  have hrt : (entranceWithForms C x wt ops B banks).rtrees = (entranceAt C x wt).rtrees := by
    simp only [Record.rtrees, hvt, hst, entrance_stretches]
  have hE := even_edges x
  obtain ⟨k, hk⟩ := hE
  have hcount := count_dartCode x
  refine ⟨hrun, ?_, ?_, ?_, ?_, hV.q_eq, hV.n_pos, ?_, ?_, entNaming x EK vcp, _, inferInstance,
    inferInstance, entranceState C x wt EK vcp K, ?_, uinv_scaleOuter hU _ hsc, entranceState_clean, hword, hforms,
    ?_⟩
  · intro t ht y hy
    rw [htrees] at ht
    rw [entrance_readoutDepth_zero t ht y hy]
    exact Nat.zero_le _
  · have := entrance_treeLeaves (C := C) (x := x) (wt := wt)
    unfold Record.treeLeaves at this ⊢
    rw [htrees, this]
    unfold gsize
    omega
  · rw [hg]
    omega
  · rw [hg, hq]
    omega
  · have := entrance_corner_count (C := C) (x := x) (wt := wt)
    unfold Record.treeCorners at this ⊢
    rw [htrees, hvt, hg]
    exact this
  · have := entrance_readouts_count x C wt
    unfold Record.treeReadouts at this ⊢
    rw [htrees, hg]
    exact this
  · refine ⟨hdim, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hg]
      refine ⟨sdart x, sdart_left_code x, sdart_right_code x, shore_code x, colour_code x,
        fun d _ => cname_code x d, ?_, ?_, ?_⟩
      · obtain ⟨vs, hperm, hvs⟩ := entrance_verts K hT
        rw [hvt]
        exact ⟨vs, hperm, forall₂_imp_mem_right_of hvs fun v w hw h => ⟨h.1, by rw [htoC w hw]; exact h.2⟩⟩
      · intro d
        rw [hst]
        exact .nil
      · obtain ⟨outer, inner, hf, houter, hinner⟩ :=
          entranceWithForms_faces C x wt EK vcp K ops B banks hK (entNaming_names hT)
        exact ⟨outer, inner, hf, Or.inl houter, hinner⟩
    · intro t ht a ha
      rw [hstr] at ht
      exact entrance_letters K hT t ht a ha
    · intro t ht o ho
      rw [hrt] at ht
      have hlt : o.2.2.1 < (entranceAt C x wt).program.length := RTree.readout_node_below _ t (hbelow t ht) o ho
      rw [hp, WordProgram.word_append _ _ hlt]
      exact entrance_readoutWords K hT t ht o ho
    · rw [hct]
      exact entrance_legs K hT
    · rw [hct]
      exact entrance_corners K hT
  · rw [hq]
    exact value_entranceState C x wt EK vcp K hV

end Instance

end SymPlGH.Paper.Section14Record
