module

public import SymPlGH.Paper.Section14CompositeDiscsWLP

/-!
# The discs of the move for the term at an unshaded doubled leaf (Lemma 14.11; Section 14.10, Lemma 14.43)

The form of the bigon and the form of the old content of the face beyond are stored forms or the default forms of
their contents, whose map is the first node; in either case their maps are earlier nodes and their maps and nodes are
not loose in a final record whose stored forms and contents of faces are not loose (`fdf_formOf`). The emitted vector
of the kit (`fdGrow_leafRun`) and the content of the face beyond (`wlpContent_fdGrow`) then grow the record with
their forms, on a record between the stages whose items are nodes of its program; so the move for the term grows the
record (`dGrow_wlpStep`): its stored forms are the old ones but those of the bigon and of the face beyond, and the
form of the new content, whose node is the new content of the face beyond.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {letters : List ℕ} {bank : Bool → ℕ → Prop}

/-! ## The forms of the contents -/

/-- **The form of a content of a face**, stored or default, has an earlier map, and its map and node are not loose,
when the stored forms and the contents of the faces are not loose; it is banked when the stored forms are. -/
theorem fdf_formOf {Rf r : Record} (hF : DF Rf r) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hc : f.2.2 < r.exprs.length) :
    FDF Rf r ((r.forms.find? fun h => decide (h.node = f.2.2)).getD ⟨f.2.2, none, none, 0⟩) := by
  cases hfd : r.forms.find? (fun h => decide (h.node = f.2.2)) with
  | none => exact ⟨by show 0 < _; omega, hF.zero, hF.faces f hf⟩
  | some g =>
    have hg := List.mem_of_find?_eq_some hfd
    have hn : g.node = f.2.2 := by simpa using List.find?_some hfd
    refine ⟨(hF.maps g hg).1, (hF.maps g hg).2, ?_⟩
    show ¬ Record.Loose Rf g.node
    rw [hn]; exact hF.faces f hf

theorem banked_formOf {r : Record} (hb : Banked bank r) (c : ℕ) :
    ((r.forms.find? fun h => decide (h.node = c)).getD ⟨c, none, none, 0⟩).Banked bank := by
  cases hfd : r.forms.find? (fun h => decide (h.node = c)) with
  | none => exact banked_none bank c 0
  | some g => exact hb g (List.mem_of_find?_eq_some hfd)

/-- New critical nodes checked over two steps. -/
theorem dCrit_trans_wlp {Rf a b c : Record} (h₁ : DCrit Cat K leg Rf a b) (h₂ : DCrit Cat K leg Rf b c) :
    DCrit Cat K leg Rf a c := by
  intro j hj1 hj2 hlt e he hce
  by_cases hj : j < b.exprs.length
  · exact h₁ j hj1 hj hlt e he hce
  · exact h₂ j (by omega) hj2 hlt e he hce

/-! ## The content of the face beyond -/

section Content

variable {Kt : OpenKit} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
  (hR : RotReadSpec Cat dimE wk m leg ops) (hbl : ∀ σ b, bank σ b → (K.wire b).1 ∈ letters)

include hR hbl in
/-- **The content of the face beyond grows the record with its form**, from the form of the bigon and the form of
the old content, when the items of the rotations are nodes of the program and the far side of `U` is one. -/
theorem wlpContent_fdGrow (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool))
    (new : List RItem)
    (hpre : ∀ it ∈ r.bigonPre d, it.node < r.program.length)
    (hU : ∀ it ∈ leafNear (r.leafU d), it.node < r.program.length)
    (hpreB : ∀ it ∈ r.wlpPre d, it.node < r.program.length)
    (hsuf : ∀ it ∈ new ++ r.wlpSuf d U, it.node < (r.program ++ (leafEmission ops cT dT).prog r d).length)
    (hUp : ∀ k p inv, U = some (k, p, inv) → p < r.program.length) :
    r.Extends (wlpContent ops (leafEmission ops cT dT) r d U new).1 ∧
      (ProgGood letters r.program → (r.bigonForm d).Banked bank → (r.wlpFρ d).Banked bank →
      ProgGood letters (wlpContent ops (leafEmission ops cT dT) r d U new).1.program ∧
      (wlpContent ops (leafEmission ops cT dT) r d U new).2.Banked bank ∧
      ∀ Rf, (wlpContent ops (leafEmission ops cT dT) r d U new).1.Extends Rf →
        Record.DiscHyps Cat dimE K wk m leg Rf → FDF Rf r (r.bigonForm d) → FDF Rf r (r.wlpFρ d) →
        FDF Rf (wlpContent ops (leafEmission ops cT dT) r d U new).1
            (wlpContent ops (leafEmission ops cT dT) r d U new).2 ∧
          DCrit Cat K leg Rf r (wlpContent ops (leafEmission ops cT dT) r d U new).1) := by
  set lk := leafEmission ops cT dT
  set s₀ := r.wlpS₀ lk d
  obtain ⟨⟨more, hmore, -⟩, ⟨es, hes, -, -⟩⟩ := leafRun_grow ops cT r d
  have hE : r.Extends (r.leafRun ops cT d).1 := ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩
  obtain ⟨hp, he⟩ := leafEmission_with ops cT dT r d hE
  have hp' : s₀.program = (r.leafRun ops cT d).1.program := hp
  have he' : s₀.exprs = (r.leafRun ops cT d).1.exprs := he
  have hL : Record.FDGrow Cat dimE K wk m leg letters bank (r, r.bigonForm d) (s₀, (r.leafRun ops cT d).2) :=
    (fdGrow_leafRun ops hR hbl cT r d hpre hU).trans (Record.FDGrow.of_same _ hp' he')
  have h₀ : r.Extends s₀ := ⟨⟨lk.prog r d, rfl⟩, ⟨lk.exprs r d, rfl⟩⟩
  have hfE : (lk.forms r d).getLastD ⟨s₀.exprs.length - 1, none, none, 0⟩ = (r.leafRun ops cT d).2 := rfl
  have hs₀l : r.program.length ≤ s₀.program.length := h₀.programLength_le
  have g₁ := fdGrow_wlpRotStep (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hR s₀ (r.wlpFρ d)
    ((r.wlpPre d).map r.wlpItemPair) (by
      intro x hx; obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
      exact lt_of_lt_of_le (hpreB it hit) hs₀l)
  set x₁ := wlpRotStep ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  obtain ⟨hJe, hJg, hJs⟩ := wlpJuxtStep_fdGrow (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hbl
    x₁.1 (r.leafRun ops cT d).2 x₁.2
  set x₂ := wlpJuxtStep ops x₁.1 (r.leafRun ops cT d).2 x₁.2
  have hl₂ : s₀.program.length ≤ x₂.1.program.length := (extends_trans g₁.ext hJe).programLength_le
  have g₃ := fdGrow_wlpCloseStep (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg)
    (letters := letters) (bank := bank) x₂.1 x₂.2 (itemsLetters s₀.program new) U
    (fun k p inv hk => by have := hUp k p inv hk; omega)
  set x₃ := wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have g₄ := fdGrow_wlpRotStep (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hR x₃.1 x₃.2
    ((new ++ r.wlpSuf d U).map r.wlpItemPair) (by
      intro x hx; obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
      have := hsuf it hit
      have : x₂.1.program.length ≤ x₃.1.program.length := g₃.ext.programLength_le
      show it.node < _
      have : (r.program ++ lk.prog r d).length = s₀.program.length := rfl
      omega)
  have g₃₄ := g₃.trans g₄
  have hdef : wlpContent ops lk r d U new = wlpRotStep ops x₃.1 x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair) := rfl
  rw [hdef]
  refine ⟨extends_trans (extends_trans (extends_trans h₀ g₁.ext) hJe) g₃₄.ext, fun hg hbB hbρ => ?_⟩
  obtain ⟨hgL, hbL⟩ := hL.good hg hbB
  obtain ⟨hg₁, hb₁⟩ := g₁.good hgL hbρ
  obtain ⟨hg₂, hb₂⟩ := hJg hg₁ hbL hb₁
  obtain ⟨hg₄, hb₄⟩ := g₃₄.good hg₂ hb₂
  refine ⟨hg₄, hb₄, fun Rf hRf hH hFB hFρ => ?_⟩
  have hR₂ : x₂.1.Extends Rf := extends_trans g₃₄.ext hRf
  have hR₁ : x₁.1.Extends Rf := extends_trans hJe hR₂
  have hR₀ : s₀.Extends Rf := extends_trans g₁.ext hR₁
  obtain ⟨hFL, hc_l⟩ := hL.step hg hbB Rf hR₀ hH hFB
  obtain ⟨hF₁, hc₁⟩ := g₁.step hgL hbρ Rf hR₁ hH (hFρ.mono h₀.length_le)
  obtain ⟨hF₂, hc₂⟩ := hJs Rf hR₂ hH (FDF.mono hFL g₁.ext.length_le) hF₁
  obtain ⟨hF₄, hc₄⟩ := g₃₄.step hg₂ hb₂ Rf hRf hH hF₂
  refine ⟨hF₄, dCrit_trans_wlp (dCrit_trans_wlp (dCrit_trans_wlp hc_l hc₁) hc₂) hc₄⟩

/-- The rotation step extends the program. -/
theorem wlpRotStep_progLen (s : Record) (fm : BVForm) (l : List (ℕ × Bool)) :
    s.program.length ≤ (wlpRotStep ops s fm l).1.program.length := by
  cases l with
  | nil => exact le_rfl
  | cons y l =>
    obtain ⟨mo, hmo⟩ := wlpDualNode_ext s.program (y :: l)
    show _ ≤ (Record.pushExprs _ _).program.length
    rw [Record.pushExprs_program]
    show _ ≤ (wlpDualNode s.program (y :: l)).2.length
    rw [hmo, List.length_append]; omega

/-- **The readout of the emission is a node of the program with the emitted vector.** -/
theorem leafEmission_readout_lt (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ) :
    ∀ x, (leafEmission ops cT dT).readout r d = some x →
      x.2 < (r.program ++ (leafEmission ops cT dT).prog r d).length := by
  intro x hx
  simp only [leafEmission, Option.map_eq_some_iff] at hx
  obtain ⟨mw, hmw, rfl⟩ := hx
  obtain ⟨⟨more, hmore, -⟩, -⟩ := leafRun_grow ops cT r d
  have h1 := (Record.emitStep_mgGrow ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2 mw hmw
  have h2 := wlpRotStep_progLen ops
    (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1
    (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2
    (r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
      ((r.leafAligned ops d).1.program.length + 1))
  have e : (r.program ++ (leafEmission ops cT dT).prog r d) = (r.leafRun ops cT d).1.program := by
    show r.program ++ (r.leafRun ops cT d).1.program.drop r.program.length = _
    rw [hmore]; simp
  rw [e]
  show _ < (wlpRotStep ops _ _ _).1.program.length
  omega

include hR hbl in
/-- **The move for the term at an unshaded doubled leaf grows the record**, on a record between the stages with the
faces of the leaf. -/
theorem dGrow_wlpStep (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {r r' : Record} {d : ℕ} (hI : StageInv K letters r)
    (hF : LeafFaces r d (r.leafU d)) (h : wlpStep ops (leafEmission ops cT dT) r d = some r') :
    Record.DGrow Cat dimE K wk m leg bank r r' := by
  set lk := leafEmission ops cT dT
  have hU : ∀ it ∈ leafNear (r.leafU d), it.node < r.program.length := by
    intro it hit
    unfold Record.leafU at hit
    split at hit
    · next U cz th hs =>
      cases U with
      | none => simp [leafNear] at hit
      | some x =>
        obtain ⟨k, p, inv⟩ := x
        simp only [leafNear, List.mem_singleton] at hit
        subst hit
        exact hubSplit_U_lt hI hs k p inv rfl
    · simp [leafNear] at hit
  have hpre : ∀ it ∈ r.bigonPre d, it.node < r.program.length := by
    intro it hit
    unfold Record.bigonPre at hit
    split at hit
    · simp at hit
    · exact faceWith_items_lt hI hF.bigon.1 it
        (mem_flatten_of_reverse ((List.take_sublist _ _).subset hit))
  obtain ⟨U, cz, th, hs, -, -, -, -, hprog, hexprs, hfaces, hforms⟩ := wlpStep_all h
  obtain ⟨hx, hc⟩ := wlpContent_fdGrow (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops hR hbl cT dT
    r d U (r.wlpNew lk d) hpre hU (wlpPre_lt hI hF.beyond.1)
    (wlpNewSuf_lt hI hF (leafEmission_readout_lt ops cT dT r d) U) (hubSplit_U_lt hI hs)
  set xF := wlpContent ops lk r d U (r.wlpNew lk d)
  have hg : ProgGood letters r.program := ⟨hI.backward, hI.programOn⟩
  have eB : r.bigonForm d = (r.forms.find? fun h => decide (h.node = (r.faceWith d).2.2)).getD
      ⟨(r.faceWith d).2.2, none, none, 0⟩ := rfl
  have hcon : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := fun f hf => by
    obtain ⟨its, hl, -⟩ := hI.contentItems f hf
    exact Record.exprLegs_lt hl
  have hbF : Banked bank r → (r.bigonForm d).Banked bank ∧ (r.wlpFρ d).Banked bank := fun hb =>
    ⟨by rw [eB]; exact banked_formOf hb _, banked_formOf hb _⟩
  have hext : r.Extends r' := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
    exact ⟨⟨a, by rw [hprog, ha]⟩, ⟨b, by rw [hexprs, hb]⟩⟩
  have hRx : ∀ Rf, r'.Extends Rf → xF.1.Extends Rf := fun Rf hRf => by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hRf
    exact ⟨⟨a, by rw [ha, hprog]⟩, ⟨b, by rw [hb, hexprs]⟩⟩
  refine ⟨hext, fun hb g hg' => ?_, fun hb Rf hRf hH hDF => ?_⟩
  · rw [hforms] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hb g (List.mem_filter.mp hg').1
    · rw [List.mem_singleton] at hg'
      subst hg'
      exact (hc hg (hbF hb).1 (hbF hb).2).2.1
  obtain ⟨-, -, hst⟩ := hc hg (hbF hb).1 (hbF hb).2
  obtain ⟨hFx, hcx⟩ := hst Rf (hRx Rf hRf) hH
    (by rw [eB]; exact fdf_formOf hDF hF.bigon.1 (hcon _ hF.bigon.1))
    (fdf_formOf hDF hF.beyond.1 (hcon _ hF.beyond.1))
  have hlen : r.exprs.length ≤ r'.exprs.length := hext.length_le
  refine ⟨⟨fun g hg' => ?_, fun f hf => ?_, hDF.zero⟩, ?_⟩
  · rw [hforms] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hDF.old hlen (List.mem_filter.mp hg').1
    · rw [List.mem_singleton] at hg'
      subst hg'
      rw [hexprs]; exact ⟨hFx.1, hFx.2.1⟩
  · rw [hfaces, List.mem_filterMap] at hf
    obtain ⟨f₀, hf₀, hfe⟩ := hf
    split_ifs at hfe <;>
      first | (cases hfe; exact hFx.2.2) | (cases hfe; exact hDF.faces f₀ hf₀)
  · intro j hj1 hj2 hlt e he hce
    exact hcx j hj1 (by rw [← hexprs]; exact hj2) hlt e he hce

end Content

end SymPlGH.Paper.Section14Composite
