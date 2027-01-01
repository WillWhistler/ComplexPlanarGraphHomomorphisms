module

public import SymPlGH.Paper.Section14CompositeDiscsStages
public import SymPlGH.Paper.Section14CompositeSourcesWBStageClear
public import SymPlGH.Paper.Section14RecordPlusReadoutsSplit

/-!
# The discs at the clearing of a vertex and at the normal form of the trees (Section 14.10, Lemma 14.43)

The clearing of a vertex places cups in the contents of the faces (`placeOneCup`): a cup placed in the map of the form
of the content and a cup placed in the content, or only the latter. The placed cups are not critical, a cup placed in
a node that is not loose is not loose, and the new forms carry the wires of the old ones; so the clearing grows the
record (`dGrow_clearVertex`). The normal form of the trees extends the program and keeps the expressions, the forms
and the contents of the faces (`dGrow_normRec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {bank : Bool → ℕ → Prop}

/-! ## The cups placed -/

/-- **The state of the placing of cups is firm in `Rf`**: the maps of its forms are earlier nodes that are not loose,
and so is its content. -/
def CupFirm (Rf : Record) (s : CupState) : Prop :=
  (∀ g ∈ s.2.1, g.map < s.1.length ∧ ¬ Record.Loose Rf g.map) ∧ ¬ Record.Loose Rf s.2.2

theorem getElem?_of_prefix {Rf : Record} {l a t : List ENode} (h : Rf.exprs = l ++ a ++ t) {i : ℕ}
    (hi : i < a.length) : Rf.exprs[l.length + i]? = some a[i] := by
  rw [h, List.append_assoc, List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left hi]
  exact List.getElem?_eq_getElem hi

/-- **One cup placed**: appends placed cups only, keeps the forms banked, and keeps the state firm. -/
theorem placeOneCup_disc (s : CupState) (c : ℕ × ℕ) :
    (∃ l, (placeOneCup s c).1 = s.1 ++ l ∧ ∀ e ∈ l, ¬ ENode.DiscCritical e) ∧
      ((∀ g ∈ s.2.1, g.Banked bank) → ∀ g ∈ (placeOneCup s c).2.1, g.Banked bank) ∧
      ∀ Rf, (∃ t, Rf.exprs = (placeOneCup s c).1 ++ t) → CupFirm Rf s → CupFirm Rf (placeOneCup s c) := by
  unfold placeOneCup
  split
  next fm hfm =>
    have hmem : fm ∈ s.2.1 := List.mem_of_find?_eq_some hfm
    refine ⟨⟨_, rfl, fun e he => ?_⟩, fun hb g hg => ?_, fun Rf ⟨t, ht⟩ hF => ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> simp [ENode.DiscCritical]
    · simp only [List.mem_map] at hg
      obtain ⟨h, hh, rfl⟩ := hg
      split_ifs
      · exact hb fm hmem
      · exact hb h hh
    · have a0 := getElem?_of_prefix (a := [.placeCup c.2 fm.map c.1, .placeCup c.2 s.2.2 c.1]) ht (i := 0) (by simp)
      have a1 := getElem?_of_prefix (a := [.placeCup c.2 fm.map c.1, .placeCup c.2 s.2.2 c.1]) ht (i := 1) (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at a0 a1
      refine ⟨fun g hg => ?_, not_loose_placeCup a1 hF.2⟩
      simp only [List.mem_map] at hg
      obtain ⟨h, hh, rfl⟩ := hg
      split_ifs
      · exact ⟨by simp, not_loose_placeCup a0 (hF.1 fm hmem).2⟩
      · exact ⟨by have := (hF.1 h hh).1; simp; omega, (hF.1 h hh).2⟩
  next =>
    refine ⟨⟨_, rfl, fun e he => ?_⟩, fun hb g hg => hb g hg, fun Rf ⟨t, ht⟩ hF => ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      subst he; simp [ENode.DiscCritical]
    · have a0 := getElem?_of_prefix (a := [.placeCup c.2 s.2.2 c.1]) ht (i := 0) (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at a0
      exact ⟨fun g hg => ⟨by have := (hF.1 g hg).1; simp; omega, (hF.1 g hg).2⟩, not_loose_placeCup a0 hF.2⟩

theorem placeCups_disc : ∀ (cups : List (ℕ × ℕ)) (s : CupState),
    (∃ l, (placeCups s cups).1 = s.1 ++ l ∧ ∀ e ∈ l, ¬ ENode.DiscCritical e) ∧
      ((∀ g ∈ s.2.1, g.Banked bank) → ∀ g ∈ (placeCups s cups).2.1, g.Banked bank) ∧
      ∀ Rf, (∃ t, Rf.exprs = (placeCups s cups).1 ++ t) → CupFirm Rf s → CupFirm Rf (placeCups s cups)
  | [], s => ⟨⟨[], by simp [placeCups], by simp⟩, fun h => by simpa [placeCups] using h,
      fun _ _ h => by simpa [placeCups] using h⟩
  | cc :: cs, s => by
      obtain ⟨⟨l₁, e₁, s₁⟩, b₁, f₁⟩ := placeOneCup_disc (bank := bank) s cc
      obtain ⟨⟨l₂, e₂, s₂⟩, b₂, f₂⟩ := placeCups_disc cs (placeOneCup s cc)
      have hc : placeCups s (cc :: cs) = placeCups (placeOneCup s cc) cs := rfl
      rw [hc]
      refine ⟨⟨l₁ ++ l₂, by rw [e₂, e₁, List.append_assoc],
        fun e he => (List.mem_append.mp he).elim (s₁ e) (s₂ e)⟩, fun h => b₂ (b₁ h), fun Rf ⟨t, ht⟩ hF => ?_⟩
      exact f₂ Rf ⟨t, ht⟩ (f₁ Rf ⟨l₂ ++ t, by rw [ht, e₂, List.append_assoc]⟩ hF)

/-- **The faces after the clearing**: placed cups only, banked forms, firm forms, and contents that are not loose. -/
theorem clearFaces_disc (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      (∃ l, (clearFaces r ws x secs fs s).2.1 = s.1 ++ l ∧ ∀ e ∈ l, ¬ ENode.DiscCritical e) ∧
        ((∀ g ∈ s.2, g.Banked bank) → ∀ g ∈ (clearFaces r ws x secs fs s).2.2, g.Banked bank) ∧
        ∀ Rf, (∃ t, Rf.exprs = (clearFaces r ws x secs fs s).2.1 ++ t) →
          (∀ g ∈ s.2, g.map < s.1.length ∧ ¬ Record.Loose Rf g.map) → (∀ f ∈ fs, ¬ Record.Loose Rf f.2.2) →
          (∀ g ∈ (clearFaces r ws x secs fs s).2.2,
            g.map < (clearFaces r ws x secs fs s).2.1.length ∧ ¬ Record.Loose Rf g.map) ∧
          ∀ f ∈ (clearFaces r ws x secs fs s).1, ¬ Record.Loose Rf f.2.2
  | [], s => ⟨⟨[], by simp [clearFaces], by simp⟩, fun h => by simpa [clearFaces] using h,
      fun _ _ h _ => ⟨by simpa [clearFaces] using h, by simp [clearFaces]⟩⟩
  | f :: fs, s => by
      obtain ⟨⟨l₁, e₁, s₁⟩, b₁, f₁⟩ := placeCups_disc (bank := bank) (clearFaceCups r ws x secs f) (s.1, s.2, f.2.2)
      set t₀ := placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)
      obtain ⟨⟨l₂, e₂, s₂⟩, b₂, f₂⟩ := clearFaces_disc r ws x secs fs (t₀.1, t₀.2.1)
      have hc : clearFaces r ws x secs (f :: fs) s =
          ((f.1, clearEntries r x secs f, t₀.2.2) :: (clearFaces r ws x secs fs (t₀.1, t₀.2.1)).1,
            (clearFaces r ws x secs fs (t₀.1, t₀.2.1)).2) := rfl
      rw [hc]
      refine ⟨⟨l₁ ++ l₂, by rw [e₂]; simp only; rw [e₁, List.append_assoc],
        fun e he => (List.mem_append.mp he).elim (s₁ e) (s₂ e)⟩, fun h => b₂ (b₁ h),
        fun Rf ⟨t, ht⟩ hg hfs => ?_⟩
      have hF₀ : CupFirm Rf t₀ := f₁ Rf ⟨l₂ ++ t, by rw [ht, e₂]; simp only; rw [List.append_assoc]⟩
        ⟨hg, hfs f List.mem_cons_self⟩
      obtain ⟨hm, hfc⟩ := f₂ Rf ⟨t, ht⟩ hF₀.1 (fun f' hf' => hfs f' (List.mem_cons_of_mem _ hf'))
      refine ⟨hm, fun f' hf' => ?_⟩
      rcases List.mem_cons.mp hf' with rfl | hf'
      · exact hF₀.2
      · exact hfc f' hf'

/-- **The clearing of a vertex grows the record.** -/
theorem dGrow_clearVertex (r : Record) (x : ℕ) :
    Record.DGrow Cat dimE K wk m leg bank r (r.clearVertex x) := by
  cases hd : r.clearData x with
  | none =>
    have e : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [e]; exact Record.DGrow.refl r
  | some v =>
    obtain ⟨ρ, ch, gp, ws⟩ := v
    obtain ⟨_hi, _hρ, _hch, hws⟩ := Record.clearData_some hd
    set F := clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)
    have hp : (r.clearVertex x).program = ws := by unfold Record.clearVertex; rw [hd]
    have hx : (r.clearVertex x).exprs = F.2.1 := by unfold Record.clearVertex; rw [hd]
    have hfo : (r.clearVertex x).forms = F.2.2 := by unfold Record.clearVertex; rw [hd]
    have hfa : (r.clearVertex x).faces = F.1 := by unfold Record.clearVertex; rw [hd]
    obtain ⟨⟨l, el, sl⟩, hbF, hfF⟩ := clearFaces_disc (bank := bank) r ws x (splitCorners (chainToks ch gp)) r.faces
      (r.exprs, r.forms)
    obtain ⟨more, hm⟩ : ∃ more, ws = r.program ++ more := by rw [hws]; exact RTree.bare_programGrow _ _ _
    have hn : (r.clearVertex x).exprs = r.exprs ++ l := by rw [hx]; exact el
    refine ⟨⟨⟨more, by rw [hp, hm]⟩, ⟨l, hn⟩⟩, fun hb g hg => ?_, fun _ Rf hRf _ hDF => ⟨⟨?_, ?_, hDF.zero⟩, ?_⟩⟩
    · rw [hfo] at hg; exact hbF hb g hg
    · obtain ⟨t, ht⟩ := hRf.exprs
      obtain ⟨hmaps, -⟩ := hfF Rf ⟨t, by rw [ht, hx]⟩ hDF.maps hDF.faces
      intro g hg
      rw [hfo] at hg
      rw [hx]; exact hmaps g hg
    · obtain ⟨t, ht⟩ := hRf.exprs
      obtain ⟨-, hfc⟩ := hfF Rf ⟨t, by rw [ht, hx]⟩ hDF.maps hDF.faces
      intro f hf
      rw [hfa] at hf; exact hfc f hf
    · exact dCrit_of_none hn hRf sl

/-- **The normal form of the trees grows the record.** -/
theorem dGrow_normRec (r : Record) : Record.DGrow Cat dimE K wk m leg bank r (normRec r) := by
  obtain ⟨more, hm⟩ := normList_grow_rs r.trees (r.program, r.normKey)
  refine ⟨⟨⟨more, hm⟩, ⟨[], by simp [normRec]⟩⟩, fun hb => hb, fun _ Rf _ _ hF => ⟨⟨hF.maps, fun f hf => ?_, hF.zero⟩,
    fun j h1 h2 => absurd h2 (by simp only [normRec]; omega)⟩⟩
  simp only [normRec, List.mem_map] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  exact hF.faces f₀ hf₀

end SymPlGH.Paper.Section14Composite
