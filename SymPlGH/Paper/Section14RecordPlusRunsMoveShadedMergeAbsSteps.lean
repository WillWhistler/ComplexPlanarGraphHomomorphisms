module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedExpansion
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareFold

/-!
# Rotations and low cups keep the leaves on good ports (Lemma 14.9(a), proof of Lemma 14.23)

The steps of the contents before the juxtaposition are rotations and cups placed at nodes below a bound `n`
(`SbStepLo`): along rotations and placed cups whose nodes lie below `n` (`Record.FaceLo`), the expansion of a content
goes over by such steps. Rotations, placed cups, rotations past items, the nested cups of the pieces of a string and
the cup of a string with its rotation are such steps when the nodes of their cups lie below `n`.

When the ports of the leaves of an expansion and of its target items lie in the image of a map `σ` that also holds
the empty node and the nodes below `n`, the steps keep this (`SbStepsLo.leavesIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **One step of a content by a rotation or a cup at a node below `n`.** -/
inductive SbStepLo (ws : WordProgram) (n : ℕ) : CExpr P.R.signature × List Item → CExpr P.R.signature × List Item → Prop
  | rot {x : CExpr P.R.signature} {t cY cC : List Item} (k : ℕ) (h : splitItems ws k t = some (cY, cC)) :
      SbStepLo ws n (x, t) (Cat.rotE ws x (Cat.ports ws cY) (Cat.ports ws cC), cC ++ cY)
  | cup {x : CExpr P.R.signature} {t c₁ c₂ : List Item} (p m : ℕ) (hp : p < n) (h : splitItems ws m t = some (c₁, c₂)) :
      SbStepLo ws n (x, t) (.comp x (Cat.cupStepM ws (Cat.ports ws c₁) (Cat.flatAddr ws p, false) (Cat.ports ws c₂)),
        c₁ ++ [Item.node p false, Item.node p true] ++ c₂)

/-- **The content of the face `fi` goes over by rotations and cups below `n`**, on the expansions of every well-typed
record that extends the record after the steps. -/
def Record.FaceLo (s s' : Record) (fi n : ℕ) : Prop :=
  ∀ R : Record, s'.Extends R → R.WellTyped K → ∀ x t, Record.ExpAt Cat K R (s.contentOf fi) x t →
    ∃ x' t', Relation.ReflTransGen (SbStepLo Cat R.program n) (x, t) (x', t') ∧
      Record.ExpAt Cat K R (s'.contentOf fi) x' t'

variable {Cat K}

theorem SbStepsLo.mono {ws : WordProgram} {n n' : ℕ} {a b : CExpr P.R.signature × List Item}
    (st : Relation.ReflTransGen (SbStepLo Cat ws n) a b) (hn : n ≤ n') : Relation.ReflTransGen (SbStepLo Cat ws n') a b := by
  induction st with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    refine ih.tail ?_
    cases hs with
    | rot k h => exact SbStepLo.rot k h
    | cup p m hp h => exact SbStepLo.cup p m (by omega) h


namespace Record.FaceLo

theorem idle (s : Record) (fi n : ℕ) : Record.FaceLo Cat K s s fi n :=
  fun _ _ _ x t h => ⟨x, t, Relation.ReflTransGen.refl, h⟩

theorem andThen {s s' s'' : Record} {fi n : ℕ} (h₁ : Record.FaceLo Cat K s s' fi n) (e : s'.Extends s'')
    (h₂ : Record.FaceLo Cat K s' s'' fi n) : Record.FaceLo Cat K s s'' fi n := by
  intro R hR hT x t hx
  obtain ⟨x₁, t₁, s₁, h₁'⟩ := h₁ R (e.trans_mg hR) hT x t hx
  obtain ⟨x₂, t₂, s₂, h₂'⟩ := h₂ R hR hT x₁ t₁ h₁'
  exact ⟨x₂, t₂, s₁.trans s₂, h₂'⟩

theorem mono {s s' : Record} {fi n n' : ℕ} (h : Record.FaceLo Cat K s s' fi n) (hn : n ≤ n') :
    Record.FaceLo Cat K s s' fi n' := by
  intro R hR hT x t hx
  obtain ⟨x', t', st, h'⟩ := h R hR hT x t hx
  exact ⟨x', t', SbStepsLo.mono st hn, h'⟩

/-- A step of another face leaves the content of `fi`. -/
theorem of_other {s s' : Record} {fi fj n : ℕ} (h : Record.FaceStepE Cat K s s' fj) (hne : fi ≠ fj) :
    Record.FaceLo Cat K s s' fi n := by
  intro R _ _ x t hx
  exact ⟨x, t, Relation.ReflTransGen.refl, by rw [h.other fi hne]; exact hx⟩

end Record.FaceLo

section Steps

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem Record.FaceLo.rotFace {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (fi p k n : ℕ) :
    Record.FaceLo Cat K s (s.rotFace ops fi p k) fi n := by
  unfold Record.rotFace
  split
  · exact Record.FaceLo.idle s fi n
  · next fm hfm =>
    have hnode := Record.find?_node_eq hfm
    have hfmn : fm.node < s.exprs.length := hn fm (List.mem_of_find?_eq_some hfm)
    set N := rotateNodes ops s fm p k
    set m := s.exprs.length
    have hfl : (s.pushExprs N).faces = s.faces := pushExprs_faces s N
    intro R hR hT x t hx
    show ∃ x' t', _ ∧ Record.ExpAt Cat K R (((s.pushExprs N).setContent fi (m + 4)).contentOf fi) x' t'
    rw [Record.setContent_contentOf]
    split
    · have he : (s.pushExprs N).exprs[m + 4]? = some (.rotate fm.node k) := pushExprs_getElem? s N 4 _ rfl
      rw [← hnode] at hx
      obtain ⟨cY, cC, hs, hl, hp⟩ := plusAt_rotate Cat K hT (hR.getElem?_mg he) (by omega) hx.1 hx.2
      exact ⟨_, _, Relation.ReflTransGen.single (SbStepLo.rot k hs), hp, hl⟩
    · refine ⟨x, t, Relation.ReflTransGen.refl, ?_⟩
      unfold Record.contentOf; rw [hfl]; exact hx

/-- A node pushed to the program keeps the contents. -/
theorem Record.FaceLo.pushWord (s : Record) (fi n : ℕ) (w : WordNode ℕ ℕ) : Record.FaceLo Cat K s (s.pushWord w) fi n :=
  fun _ _ _ x t hx => ⟨x, t, Relation.ReflTransGen.refl, hx⟩

theorem Record.FaceLo.rotItemFace {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (fi n : ℕ)
    (it : Item) : Record.FaceLo Cat K s (s.rotItemFace ops fi it) fi n := by
  rcases it with ⟨p, b⟩ | a
  · cases b
    · exact (Record.FaceLo.pushWord s fi n _).andThen
        (Record.FaceStepE.rotFace (Cat := Cat) (K := K) ops (s := s.pushWord (.dual p)) hn fi _ _).ext
        (Record.FaceLo.rotFace ops (s := s.pushWord (.dual p)) hn fi _ _ n)
    · exact Record.FaceLo.rotFace ops hn fi _ _ n
  · exact (Record.FaceLo.pushWord s fi n _).andThen
      (Record.FaceStepE.rotFace (Cat := Cat) (K := K) ops (s := s.pushWord (.letter a.1 (!a.2))) hn fi _ _).ext
      (Record.FaceLo.rotFace ops (s := s.pushWord (.letter a.1 (!a.2))) hn fi _ _ n)

theorem Record.FaceLo.rotItems (fi n : ℕ) : ∀ (its : List Item) {s : Record},
    (∀ h ∈ s.forms, h.node < s.exprs.length) → Record.FaceLo Cat K s (Record.rotItems ops fi its s) fi n
  | [], s, _ => Record.FaceLo.idle s fi n
  | it :: its, s, hn => by
    have h₁ := Record.FaceStepE.rotItemFace (Cat := Cat) (K := K) ops hn fi it
    exact (Record.FaceLo.rotItemFace ops hn fi n it).andThen
      (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops fi its h₁.nodes).ext
      (Record.FaceLo.rotItems fi n its h₁.nodes)

theorem Record.FaceLo.cupFace {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (P' fi pos n : ℕ)
    (hP : P' < n) : Record.FaceLo Cat K s (s.cupFace P' fi pos) fi n := by
  unfold Record.cupFace
  split
  · exact Record.FaceLo.idle s fi n
  · next fm hfm =>
    have hnode := Record.find?_node_eq hfm
    have hfmn : fm.node < s.exprs.length := hn fm (List.mem_of_find?_eq_some hfm)
    set N : List ENode := [.placeCup P' fm.map pos, .placeCup P' fm.node pos]
    set m := s.exprs.length
    have hfl : (s.pushExprs N).faces = s.faces := pushExprs_faces s N
    intro R hR hT x t hx
    show ∃ x' t', _ ∧ Record.ExpAt Cat K R (((s.pushExprs N).setContent fi (m + 1)).contentOf fi) x' t'
    rw [Record.setContent_contentOf]
    split
    · have he : (s.pushExprs N).exprs[m + 1]? = some (.placeCup P' fm.node pos) := pushExprs_getElem? s N 1 _ rfl
      rw [← hnode] at hx
      obtain ⟨c₁, c₂, hs, hl, hp⟩ := plusAt_placeCup (Cat := Cat) (K := K) hT (hR.getElem?_mg he) (by omega) hx.1 hx.2
      exact ⟨_, _, Relation.ReflTransGen.single (SbStepLo.cup P' pos hP hs), hp, hl⟩
    · refine ⟨x, t, Relation.ReflTransGen.refl, ?_⟩
      unfold Record.contentOf; rw [hfl]; exact hx

theorem Record.FaceLo.sbCupsP (fi n : ℕ) (ws : WordProgram) : ∀ (l : List ℕ) (pos : ℕ) {s : Record},
    (∀ h ∈ s.forms, h.node < s.exprs.length) → (∀ p ∈ l, p < n) →
      Record.FaceLo Cat K s (Record.sbCupsP fi ws l pos s) fi n
  | [], _, s, _, _ => Record.FaceLo.idle s fi n
  | x :: l, pos, s, hn, hl => by
    have h₁ := Record.FaceStepE.cupFace (Cat := Cat) (K := K) hn x fi pos
    exact (Record.FaceLo.cupFace hn x fi pos n (hl x List.mem_cons_self)).andThen
      (Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) fi ws l _ h₁.nodes).ext
      (Record.FaceLo.sbCupsP fi n ws l _ h₁.nodes fun p hp => hl p (List.mem_cons_of_mem _ hp))

theorem Record.FaceLo.sbWrapF {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (fi n : ℕ)
    (l : List ℕ) (o : Option ℕ) (hl : ∀ p ∈ l, p < n) : Record.FaceLo Cat K s (Record.sbWrapF ops fi l o s) fi n := by
  cases o with
  | none => exact Record.FaceLo.idle s fi n
  | some p =>
    have h₁ := Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) fi s.program l 0 hn
    exact (Record.FaceLo.sbCupsP fi n s.program l 0 hn hl).andThen
      (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops fi [.node p false] h₁.nodes).ext
      (Record.FaceLo.rotItems ops fi n [.node p false] h₁.nodes)

end Steps

/-! ## Leaves on good ports -/

section Leaves

variable {ws : WordProgram} {σ : ℕ → ℕ}

theorem leavesIn_cupStepM (hE : ∃ a, Cat.emptyAddr ws = σ a) {A B : List (ℕ × Bool)} {y : ℕ × Bool}
    (hA : wordPortsIn σ A) (hy : ∃ a, y.1 = σ a) (hB : wordPortsIn σ B) : LeavesIn ws σ (Cat.cupStepM ws A y B) :=
  LeavesIn.tensor (leavesIn_idPorts hE A hA) (LeavesIn.tensor (leavesIn_cup hy) (leavesIn_idPorts hE B hB))

theorem ports_append_lo (l₁ l₂ : List Item) : Cat.ports ws (l₁ ++ l₂) = Cat.ports ws l₁ ++ Cat.ports ws l₂ := by
  simp [PlusCatalogue.ports]

/-- **Rotations and low cups keep the leaves and the target items on the image of `σ`.** -/
theorem SbStepsLo.leavesIn {n : ℕ} (hE : ∃ a, Cat.emptyAddr ws = σ a) (hlo : ∀ p < n, ∃ a, Cat.flatAddr ws p = σ a)
    {a b : CExpr P.R.signature × List Item} (h : Relation.ReflTransGen (SbStepLo Cat ws n) a b)
    (hx : LeavesIn ws σ a.1) (ht : wordPortsIn σ (Cat.ports ws a.2)) :
    LeavesIn ws σ b.1 ∧ wordPortsIn σ (Cat.ports ws b.2) := by
  induction h with
  | refl => exact ⟨hx, ht⟩
  | tail _ hs ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    cases hs with
    | rot k hsp =>
      have e := splitItems_append (ws := ws) k _ _ _ hsp
      dsimp only at ih₂ ih₁ ⊢
      rw [e, ports_append_lo] at ih₂
      have hY : wordPortsIn σ (Cat.ports ws _) := fun p hp => ih₂ p (List.mem_append_left _ hp)
      have hC : wordPortsIn σ (Cat.ports ws _) := fun p hp => ih₂ p (List.mem_append_right _ hp)
      exact ⟨leavesIn_rotE hE ih₁ hY hC, by rw [ports_append_lo]; exact hC.append hY⟩
    | cup p m hp hsp =>
      have e := splitItems_append (ws := ws) m _ _ _ hsp
      dsimp only at ih₂ ih₁ ⊢
      rw [e, ports_append_lo] at ih₂
      have h₁ : wordPortsIn σ (Cat.ports ws _) := fun p hp => ih₂ p (List.mem_append_left _ hp)
      have h₂ : wordPortsIn σ (Cat.ports ws _) := fun p hp => ih₂ p (List.mem_append_right _ hp)
      obtain ⟨a₀, ha₀⟩ := hlo p hp
      refine ⟨LeavesIn.comp ih₁ (leavesIn_cupStepM hE h₁ ⟨a₀, ha₀⟩ h₂), ?_⟩
      rw [ports_append_lo, ports_append_lo]
      refine (h₁.append ?_).append h₂
      intro w hw
      have hw' : w = (Cat.flatAddr ws p, false) ∨ w = (Cat.flatAddr ws p, true) := by
        simpa [PlusCatalogue.ports, PlusCatalogue.itemPorts] using hw
      rcases hw' with rfl | rfl <;> exact ⟨a₀, ha₀⟩

end Leaves

end SymPlGH.Paper.Section14Record
