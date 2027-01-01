module

public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeChain
public import SymPlGH.Paper.Section14RecordMoveWLPMembers

/-!
# The steps of the content of the face beyond on the forms (Lemma 14.11, proof of Lemma 14.23, the stored forms)

The content of the face beyond after the move at an unshaded doubled leaf, and the emitted vector, are written by
rotations (`wlpRotStep`), a juxtaposition (`wlpJuxtStep`) and a closing along `U` (`wlpCloseStep`). Each step is a
stage on the forms (`WFormStage`): it only appends to the program and the expressions, keeps the map and the node of
the form below the expressions, and on the expansions of a later record `R` whose nodes have their expansions and
with the runs through the rotation maps it passes the runs of the old form to those of the new one, with the same
codes (`WFormStage.of_codes`), and the absence of shared leaves from the new node to the old one (`wlpRotStep_stage`,
`wlpCloseStep_stage`). The juxtaposition gives the runs of the new form from those of the two forms, the codes of the
gathering map first (`wlpJuxtStep_stage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat K) in
/-- **A stage on the forms** from the record and form `rf` to `rf'`: the record only grows, the new form lies below
its expressions, and at every later record `R` whose nodes have their expansions and with the runs through the
rotation maps, the runs of the old form give those of the new one, the codes of the new map being codes of new
nodes followed by those of the old map, the target items of the node
staying nodes of the program, and no shared leaf occurring in the new node, none occurs in the old one. -/
structure WFormStage (rf rf' : Record × BVForm) : Prop where
  ext : rf.1.Extends rf'.1
  below : rf'.2.map < rf'.1.exprs.length ∧ rf'.2.node < rf'.1.exprs.length
  nodeLe : rf.2.node ≤ rf'.2.node
  runs : ∀ R : Record, rf'.1.Extends R → Record.ExpOK Cat K R → Record.RotRunsAt Cat K R →
    (Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf'.2.node) →
      Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf.2.node)) ∧
    (Record.FormAtX Cat K R rf.2.map rf.2.node → Record.TgtNodesAt K R rf.2.node →
      Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf'.2.node) →
      Record.FormAtX Cat K R rf'.2.map rf'.2.node ∧ Record.TgtNodesAt K R rf'.2.node ∧
        ∃ W, codesAt (Record.nodeTagged Cat K R rf'.2.map) 0 = W ++ codesAt (Record.nodeTagged Cat K R rf.2.map) 0 ∧
          W.Nodup ∧ ∀ x ∈ W, rf.1.exprs.length ≤ (legOfCode x).1 ∧ (legOfCode x).1 < rf'.1.exprs.length)

namespace WFormStage

theorem refl {rf : Record × BVForm} (hb : rf.2.map < rf.1.exprs.length ∧ rf.2.node < rf.1.exprs.length) :
    WFormStage Cat K rf rf :=
  ⟨Record.extends_refl_mg _, hb, le_refl _, fun _ _ _ _ => ⟨id, fun X hT _ => ⟨X, hT, [], rfl, List.nodup_nil, by simp⟩⟩⟩

/-- A stage that keeps the codes of the map. -/
theorem of_codes {rf rf' : Record × BVForm} (ext : rf.1.Extends rf'.1)
    (below : rf'.2.map < rf'.1.exprs.length ∧ rf'.2.node < rf'.1.exprs.length) (nodeLe : rf.2.node ≤ rf'.2.node)
    (runs : ∀ R : Record, rf'.1.Extends R → Record.ExpOK Cat K R → Record.RotRunsAt Cat K R →
      (Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf'.2.node) →
        Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf.2.node)) ∧
      (Record.FormAtX Cat K R rf.2.map rf.2.node → Record.TgtNodesAt K R rf.2.node →
        Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf'.2.node) →
        Record.FormAtX Cat K R rf'.2.map rf'.2.node ∧ Record.TgtNodesAt K R rf'.2.node ∧
          codesAt (Record.nodeTagged Cat K R rf'.2.map) 0 = codesAt (Record.nodeTagged Cat K R rf.2.map) 0)) :
    WFormStage Cat K rf rf' := by
  refine ⟨ext, below, nodeLe, fun R hR hE RA => ?_⟩
  obtain ⟨b, g⟩ := runs R hR hE RA
  refine ⟨b, fun X hT hsh => ?_⟩
  obtain ⟨X', hT', hc⟩ := g X hT hsh
  exact ⟨X', hT', [], hc, List.nodup_nil, by simp⟩

theorem trans {rf rf' rf'' : Record × BVForm} (h₁ : WFormStage Cat K rf rf') (h₂ : WFormStage Cat K rf' rf'') :
    WFormStage Cat K rf rf'' := by
  refine ⟨h₁.ext.trans_mg h₂.ext, h₂.below, h₁.nodeLe.trans h₂.nodeLe, fun R hR hE RA => ?_⟩
  obtain ⟨b₂, g₂⟩ := h₂.runs R hR hE RA
  obtain ⟨b₁, g₁⟩ := h₁.runs R (h₂.ext.trans_mg hR) hE RA
  refine ⟨fun h => b₁ (b₂ h), fun X hT hsh => ?_⟩
  obtain ⟨X₁, T₁, W₁, c₁, n₁, l₁⟩ := g₁ X hT (b₂ hsh)
  obtain ⟨X₂, T₂, W₂, c₂, n₂, l₂⟩ := g₂ X₁ T₁ hsh
  have le₁ := h₁.ext.length_le
  have le₂ := h₂.ext.length_le
  refine ⟨X₂, T₂, W₂ ++ W₁, by rw [c₂, c₁, List.append_assoc], List.nodup_append.mpr ⟨n₂, n₁, ?_⟩, ?_⟩
  · intro a ha b hb hab
    have := (l₂ a ha).1; have := (l₁ b hb).2; rw [hab] at *; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := l₂ x hx; omega
    · have := l₁ x hx; omega

end WFormStage

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- The nodes appended to a record are found at their places in every later record. -/
theorem getElem?_of_pushExprs {s : Record} {es : List ENode} {R : Record} (hR : (s.pushExprs es).Extends R)
    {i : ℕ} {e : ENode} (h : es[i]? = some e) : R.exprs[s.exprs.length + i]? = some e := by
  refine Record.Extends.getElem?_mg hR ?_
  rw [Record.pushExprs_exprs, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact h

/-! ## A rotation -/

/-- **A rotation of the content is a stage on the forms.** -/
theorem wlpRotStep_stage (s : Record) (fm : BVForm)
    (hb : fm.map < s.exprs.length ∧ fm.node < s.exprs.length) :
    ∀ l : List (ℕ × Bool), WFormStage Cat K (s, fm) (wlpRotStep ops s fm l)
  | [] => WFormStage.refl hb
  | x :: l => by
    obtain ⟨m, hm⟩ := wlpDualNode_ext s.program (x :: l)
    set s₀ : Record := { s with program := (wlpDualNode s.program (x :: l)).2 } with hs₀
    set p := (wlpDualNode s.program (x :: l)).1
    set k := (itemsString s.program (x :: l)).length
    have he : (wlpRotStep ops s fm (x :: l)).1 = s₀.pushExprs (rotateNodes ops s₀ fm p k) := rfl
    have hf : (wlpRotStep ops s fm (x :: l)).2 = rotateForm ops s₀ fm p := rfl
    have hlen : s₀.exprs.length = s.exprs.length := rfl
    refine WFormStage.of_codes ⟨⟨m, by rw [he, Record.pushExprs_program']; exact hm⟩,
      ⟨_, by rw [he, Record.pushExprs_exprs]⟩⟩ ?_ (by rw [hf]; show fm.node ≤ _; simp only [rotateForm, hlen]; omega)
      (fun R hR hE RA => ?_)
    · rw [he, hf, Record.pushExprs_length]
      simp only [rotateForm, rotateNodes, List.length_cons, List.length_nil, hlen]
      omega
    · rw [he] at hR
      have hx : ∀ i (e : ENode), (rotateNodes ops s₀ fm p k)[i]? = some e → R.exprs[s₀.exprs.length + i]? = some e :=
        fun i e h => getElem?_of_pushExprs hR h
      have h4 : R.exprs[s₀.exprs.length + 4]? = some (.rotate fm.node k) := hx 4 _ rfl
      rw [hf]
      dsimp only
      refine ⟨fun hsh => Record.noShOcc_of_rotate hE h4 (by omega) hsh, fun X hT hsh => ?_⟩
      obtain ⟨X', hc, hT', -⟩ := Record.formAtX_rotNodes ops hE RA hx (by omega) (by omega) X hT hsh
      exact ⟨X', hT', hc⟩

/-! ## A closing -/

/-- **The closing along `U` is a stage on the forms.** -/
theorem wlpCloseStep_stage (s : Record) (fm : BVForm) (hb : fm.map < s.exprs.length ∧ fm.node < s.exprs.length)
    (pos : ℕ) : ∀ U : Option (ℕ × ℕ × Bool), WFormStage Cat K (s, fm) (wlpCloseStep s fm pos U)
  | none => WFormStage.refl hb
  | some (k, p, inv) => by
    set s₀ : Record := if inv then s else { s with program := s.program ++ [.dual p] } with hs₀
    set p₀ := if inv then p else s.program.length
    have he : (wlpCloseStep s fm pos (some (k, p, inv))).1 = s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀] :=
      rfl
    have hf : (wlpCloseStep s fm pos (some (k, p, inv))).2 = ⟨s₀.exprs.length + 1, fm.right, fm.left, s₀.exprs.length⟩ :=
      rfl
    have hlen : s₀.exprs.length = s.exprs.length := by rw [hs₀]; split <;> rfl
    have hext : s.Extends s₀ := by
      rw [hs₀]; split
      · exact Record.extends_refl_mg s
      · exact ⟨⟨[.dual p], rfl⟩, ⟨[], by simp⟩⟩
    refine WFormStage.of_codes (hext.trans_mg ⟨⟨[], by rw [he, Record.pushExprs_program', List.append_nil]⟩,
        ⟨_, by rw [he, Record.pushExprs_exprs]⟩⟩) ?_ (by rw [hf]; show fm.node ≤ _; simp only [hlen]; omega)
      (fun R hR hE _ => ?_)
    · rw [he, hf, Record.pushExprs_length]
      simp only [List.length_cons, List.length_nil]
      omega
    · rw [he] at hR
      have e0 : R.exprs[s₀.exprs.length]? = some (.close fm.map pos p₀) := by
        have := getElem?_of_pushExprs (i := 0) hR rfl; simpa using this
      have e1 : R.exprs[s₀.exprs.length + 1]? = some (.close fm.node pos p₀) := getElem?_of_pushExprs hR rfl
      rw [hf]
      dsimp only
      refine ⟨fun hsh => Record.noShOcc_of_close hE e1 (by omega) hsh, fun X hT hsh => ?_⟩
      obtain ⟨X', hc, hT', -⟩ := Record.formAtX_closeNodes hE e0 e1 (by omega) (by omega) X hT hsh
      exact ⟨X', hT', hc⟩

/-! ## The juxtaposition -/

/-- **The juxtaposition of two forms on the forms**: the record only grows, the new form lies below its
expressions, and at every later record `R` whose nodes have their expansions and with the runs through the gathering
maps, the runs of the two forms give those of the new one, the codes of its map being those of the gathering map,
which name its node, followed by those of the two maps. -/
theorem wlpJuxtStep_stage (s : Record) (f₁ f₂ : BVForm)
    (hb₁ : f₁.map < s.exprs.length ∧ f₁.node < s.exprs.length)
    (hb₂ : f₂.map < s.exprs.length ∧ f₂.node < s.exprs.length) :
    s.Extends (wlpJuxtStep ops s f₁ f₂).1 ∧
      ((wlpJuxtStep ops s f₁ f₂).2.map < (wlpJuxtStep ops s f₁ f₂).1.exprs.length ∧
        (wlpJuxtStep ops s f₁ f₂).2.node < (wlpJuxtStep ops s f₁ f₂).1.exprs.length) ∧
      ∀ R : Record, (wlpJuxtStep ops s f₁ f₂).1.Extends R → Record.ExpOK Cat K R → Record.GatherRunsAt Cat K R →
      (Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (wlpJuxtStep ops s f₁ f₂).2.node) →
        Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f₁.node) ∧
          Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f₂.node)) ∧
      (Record.FormAtX Cat K R f₁.map f₁.node → Record.FormAtX Cat K R f₂.map f₂.node →
        Record.TgtNodesAt K R f₁.node → Record.TgtNodesAt K R f₂.node →
        Record.FormAtX Cat K R (wlpJuxtStep ops s f₁ f₂).2.map (wlpJuxtStep ops s f₁ f₂).2.node ∧
          Record.TgtNodesAt K R (wlpJuxtStep ops s f₁ f₂).2.node ∧
          ∃ W, codesAt (Record.nodeTagged Cat K R (wlpJuxtStep ops s f₁ f₂).2.map) 0 =
            W ++ (codesAt (Record.nodeTagged Cat K R f₁.map) 0 ++ codesAt (Record.nodeTagged Cat K R f₂.map) 0) ∧
            W.Nodup ∧ ∀ x ∈ W, (legOfCode x).1 = s.exprs.length) := by
  obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := wlpJuxtStep_ext ops s f₁ f₂
  set g := s.exprs.length with hg
  set s₁ : Record := { s with program := (s.program ++ wlpWireNodes K
    (wlpOptWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left) (ops.gatherL f₁.right f₁.left f₂.right f₂.left) ++
      (wlpOptWires f₁.right f₁.left ++ wlpOptWires f₂.right f₂.left))) } with hs₁
  have hlen₁ : s₁.exprs.length = g := rfl
  have hf : (wlpJuxtStep ops s f₁ f₂).2 = ⟨g + 4, ops.gatherR f₁.right f₁.left f₂.right f₂.left,
      ops.gatherL f₁.right f₁.left f₂.right f₂.left, g + 3⟩ := rfl
  have hlenx : (wlpJuxtStep ops s f₁ f₂).1.exprs.length = g + 5 := by
    rw [hme, List.length_append]
    have : (wlpJuxtStep ops s f₁ f₂).1.exprs.length = s.exprs.length + 5 := by
      show (s₁.pushExprs _).exprs.length = _
      rw [Record.pushExprs_length]; simp [juxtNodes, hs₁]
    rw [hme, List.length_append] at this
    omega
  refine ⟨⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩, ?_, fun R hR hE GA => ?_⟩
  · rw [hf, hlenx]; simp only; omega
  have hget : ∀ i (e : ENode), (ENode.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
        ((List.range (wlpOptWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
          (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length).map (s.program.length + ·))
        ((List.range (wlpOptWires f₁.right f₁.left ++ wlpOptWires f₂.right f₂.left).length).map
          (s.program.length + (wlpOptWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
            (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length + ·)) ::
        juxtNodes (g + 1) f₁ f₂ g (ops.gatherConst f₁.right f₁.left f₂.right f₂.left))[i]? =
        some e → R.exprs[g + i]? = some e := fun i e h => getElem?_of_pushExprs (s := s₁) hR h
  have e0 := hget 0 _ rfl
  rw [Nat.add_zero] at e0
  have e1 := hget 1 _ rfl
  have e2 := hget 2 _ rfl
  have e3 := hget 3 _ rfl
  have e4 := hget 4 _ rfl
  rw [hf]
  refine ⟨fun hsh => Record.noShOcc_of_juxt hE e4 (by omega) (by omega) hsh, fun X₁ X₂ hT₁ hT₂ => ?_⟩
  obtain ⟨hg0, hej0⟩ := List.getElem?_eq_some_iff.mp e0
  obtain ⟨s0, t0, hl0, -⟩ := hE.typed g hg0
  have hp0 := hE.plusAt hl0
  rw [plusAt_eq Cat _ K R _ hg0, hej0] at hp0
  simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hp0
  obtain ⟨k, hk, -⟩ := hp0
  have Y := GA e0 e1 e2 (by omega) (by omega) hk X₁ X₂
  obtain ⟨X', hc, hT'⟩ := Record.formAtX_juxtNodes hE e0 e1 e2 e3 e4 (by omega) (by omega) (by omega)
    (by omega) hk Y X₁ X₂ hT₁ hT₂
  obtain ⟨hW, hWg⟩ := codesAt_wrapOcc_legTag (Cat := Cat) R.program g k (Cat.flatW (legWord R.program _))
    (Cat.flatW (legWord R.program _))
  exact ⟨X', hT', _, hc, hW, hWg⟩

end SymPlGH.Paper.Section14Record
