module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitStepPre

/-!
# The unshaded bigon on records: the values of the contents after the visit (Theorem 14.10, `The diagram`)

The record after the visit (`WBVisitKeys.visitRecord`) processes the faces one after the other; the content of each
face takes the value `NVal.visitVal` of its old content (`WBVisitKeys.visitRecord_values`): rotated by the items of
the shift, with the cups of `κQ` placed, rotated back when a cup wraps. The later steps keep the values of the
earlier nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem getD_modify_ne {α : Type} (l : List α) (g : α → α) {i j : ℕ} (h : i ≠ j) (x : α) :
    (l.modify i g).getD j x = l.getD j x := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_modify]
  simp [h]

theorem contentOf_modify_ne' (s s' : Record) {i j c : ℕ}
    (h : s'.faces = s.faces.modify i (fun f => (f.1, f.2.1, c))) (hij : i ≠ j) : s'.contentOf j = s.contentOf j := by
  unfold Record.contentOf
  rw [h, getD_modify_ne _ _ hij]

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem Record.GState.content_lt {s : Record} (hg : s.GState K Kt letters bank Gen) {fi : ℕ}
    (hfi : fi < s.faces.length) : s.contentOf fi < s.exprs.length := by
  obtain ⟨fm, hfm, hn⟩ := hg.hasForm _ (List.getElem_mem hfi)
  have := (hg.below.forms fm hfm).1
  unfold Record.contentOf
  rw [List.getD_eq_getElem _ _ hfi, ← hn]
  exact this

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

theorem visitBase_contentOf {fi : ℕ} (h : fi < r.faces.length) : (V.visitBase r).contentOf fi = r.contentOf fi := by
  unfold Record.contentOf visitBase
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h]
  simp [faceAfter]

/-- **The value of the content of a face after its step**: the visit value of its old content. -/
def ValueAt (K : RecordKit) (r : Record) (V : WBVisitKeys) (s : Record) (fi : ℕ) : Prop :=
  (nodeValue K s (s.contentOf fi)).tgt =
      (NVal.visitVal (r.program.word V.PQ) (itemsWord r.program (V.stepItems r fi)).length (V.stepCups r fi)
        (V.stepWraps r fi) (nodeValue K r (r.contentOf fi))).tgt ∧
    ∀ o i, o.length = (nodeValue K s (s.contentOf fi)).tgt.length → (nodeValue K s (s.contentOf fi)).f o i =
      (NVal.visitVal (r.program.word V.PQ) (itemsWord r.program (V.stepItems r fi)).length (V.stepCups r fi)
        (V.stepWraps r fi) (nodeValue K r (r.contentOf fi))).f o i

theorem ValueAt.keep {s s' : Record} {fi : ℕ} (h : ValueAt K r V s fi) (hc : s'.contentOf fi = s.contentOf fi)
    (hv : nodeValue K s' (s.contentOf fi) = nodeValue K s (s.contentOf fi)) : ValueAt K r V s' fi := by
  unfold ValueAt at h ⊢
  rw [hc, hv]; exact h

/-- **The values of the contents of all faces after the visit.** -/
theorem visitRecord_values (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {W : RItem → Word}
    (hlen : ∀ a, (W a).length = (r.program.word a.node).length)
    (hP : V.PQ < r.program.length) (hF : ∀ fi < r.faces.length, V.FaceFacts r W fi)
    (h₀ : (V.visitBase r).GState K Kt letters bank Gen)
    (hO : ∀ fi < r.faces.length, (V.visitBase r).FaceAt K fi (Record.faceReading (faceAt r fi)) W) :
    ∀ fi < r.faces.length, ValueAt K r V (V.visitRecord r ops) fi := by
  set n := r.faces.length with hn
  set step := fun s fi => V.contentStep (K := K) r ops fi s with hstep
  have hbase : V.visitRecord r ops = (List.range n).foldl step (V.visitBase r) := rfl
  have key : ∀ i ≤ n, ((List.range i).foldl step (V.visitBase r)).GState K Kt letters bank Gen ∧
      ((List.range i).foldl step (V.visitBase r)).faces.length = n ∧
      (∀ fj, i ≤ fj → fj < n → ((List.range i).foldl step (V.visitBase r)).FaceAt K fj
        (Record.faceReading (faceAt r fj)) W) ∧
      (∀ fj, i ≤ fj → fj < n → ((List.range i).foldl step (V.visitBase r)).contentOf fj = r.contentOf fj) ∧
      (∀ j < r.exprs.length, nodeValue K ((List.range i).foldl step (V.visitBase r)) j = nodeValue K r j) ∧
      r.exprs.length ≤ ((List.range i).foldl step (V.visitBase r)).exprs.length ∧
      (∀ fj < i, ValueAt K r V ((List.range i).foldl step (V.visitBase r)) fj) ∧
      (∃ more : WordProgram, ((List.range i).foldl step (V.visitBase r)).program = r.program ++ more) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨h₀, by simp [hn, visitBase], fun fj _ h => hO fj h, fun fj _ h => visitBase_contentOf h, fun j _ => rfl, le_rfl,
        fun fj h => by omega, ⟨[], by simp [visitBase]⟩⟩
    | succ i ih =>
      intro hi
      obtain ⟨g, hl, htodo, hcon, hval, hexl, hdone, ⟨more, hprog⟩⟩ := ih (by omega)
      set s := (List.range i).foldl step (V.visitBase r) with hs
      have hfold : (List.range (i + 1)).foldl step (V.visitBase r) = V.contentStep (K := K) r ops i s := by
        rw [List.range_succ, List.foldl_append]; rfl
      rw [hfold]
      have hfi : i < s.faces.length := by rw [hl]; omega
      have Fi := hF i (by omega)
      have hPs : V.PQ < s.program.length := by rw [hprog, List.length_append]; omega
      have hwP : s.program.word V.PQ = r.program.word V.PQ := by rw [hprog]; exact WordProgram.word_append _ _ hP
      have hfa := htodo i le_rfl (by omega)
      -- the typing of the step
      obtain ⟨g', f', st, -, ⟨more', -, hprog'⟩⟩ := contentStep_faceAt r V hK hdim PL ops hrot M hbl g hfi hfa
        Fi.reading
        (fun x hx => by
          obtain ⟨a, b⟩ := Fi.items x hx
          rw [hprog]; exact ⟨a.append more, by rw [Item.word_append _ _ _ a]; exact b⟩)
        Fi.unrename hlen Fi.cupSides hPs (fun c hc a ha e => by rw [hwP]; exact Fi.leave c hc a ha e)
        (fun c hc a ha e => by rw [hwP]; exact Fi.enter c hc a ha e)
      -- the value of the step
      obtain ⟨fm, hfo, hpre, hfit, hwrap⟩ := step_pre g hfa Fi hlen hprog hP
      have hin : ∀ it ∈ V.stepItems r i, it.InProgram s.program := by
        intro it hit
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
        rw [hprog]; exact (Fi.items x hx).1.append more
      have hwire : ∀ it ∈ V.stepItems r i, ∀ a, it = .wire a → a.1 ∈ letters := by
        intro it hit a e
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hit
        revert e; unfold Record.itemOf; split <;> simp
      obtain ⟨fm', -, hn', ht', hf', hkeep, ⟨new, -, hex'⟩, -, hfaces', -, -⟩ :=
        contentStep_spec r V hK hdim PL ops M i (g.faceRot hfi hfo) hin hwire hpre hPs hfit hwrap
      have hsiw : itemsWord s.program (V.stepItems r i) = itemsWord r.program (V.stepItems r i) := by
        unfold itemsWord
        refine List.flatMap_congr fun it hit => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
        rw [hprog, Item.word_append _ _ _ (Fi.items x hx).1]
      have hfmn : fm.node = s.contentOf i := (Record.formOfNode_mem_node hfo).2
      have hcr : s.contentOf i = r.contentOf i := hcon i le_rfl (by omega)
      have hrlt : r.contentOf i < r.exprs.length := by
        have := h₀.content_lt (fi := i) (by simp [visitBase]; omega)
        rwa [visitBase_contentOf (by omega)] at this
      have hvs : nodeValue K s fm.node = nodeValue K r (r.contentOf i) := by
        rw [hfmn, hcr]; exact hval _ hrlt
      rw [hwP, hsiw, hvs] at ht' hf'
      have hslt : ∀ fj < n, s.contentOf fj < s.exprs.length := fun fj h => g.content_lt (by rw [hl]; exact h)
      have hkeep' : ∀ j < s.exprs.length, nodeValue K (V.contentStep (K := K) r ops i s) j = nodeValue K s j := hkeep
      refine ⟨g', by rw [hfaces']; simpa using hl, fun fj h₁ h₂ => ?_, fun fj h₁ h₂ => ?_, fun j hj => ?_,
        by rw [hex']; simp; omega, fun fj hfj => ?_, ⟨more ++ more', by rw [hprog', hprog, List.append_assoc]⟩⟩
      · exact Record.FaceAt.frame g g' st.ext hfi st.faces st.forms (by omega) (by rw [hl]; omega)
          (htodo fj (by omega) h₂)
      · rw [contentOf_modify_ne' s _ hfaces' (by omega)]; exact hcon fj (by omega) h₂
      · rw [hkeep' j (by omega)]; exact hval j hj
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hfj with hfj | rfl
        · have hc : (V.contentStep (K := K) r ops i s).contentOf fj = s.contentOf fj :=
            contentOf_modify_ne' s _ hfaces' (by omega)
          exact (hdone fj hfj).keep hc (hkeep' _ (hslt fj (by omega)))
        · have hc : (V.contentStep (K := K) r ops fj s).contentOf fj = fm'.node := by
            unfold Record.contentOf
            rw [hfaces', List.getD_eq_getElem?_getD, List.getElem?_modify]
            simp only [ite_true]
            rw [List.getElem?_eq_getElem hfi]
            rfl
          unfold ValueAt
          rw [hc]
          exact ⟨ht', fun o i' ho => hf' o i' ho⟩
  intro fi hfi
  rw [hbase]
  exact (key n le_rfl).2.2.2.2.2.2.1 fi hfi

end WBVisitKeys

end SymPlGH.Paper.Section14Record
