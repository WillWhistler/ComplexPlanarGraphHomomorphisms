module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesLists
public import SymPlGH.Paper.Section14RecordMoveM2FacesBoundary
public import SymPlGH.Paper.Section14RecordMoveShadedFacesValue
public import SymPlGH.Paper.Section14OpenUnmarkedCleanSteps

/-!
# The contents of the faces after the rotation, as maps (Lemma 14.8 on records, proof of Lemma 14.23)

The rotation of the content of the white face around `z` (`m2RotStage`) gives that face a content on its view
(`Record.m2View`), the reading of the face rotated by the letters of the items read first: the old content rotated
(`NVal.rotateOut`). So a map that matches the content of a face of the record on its reading, read rotated, matches
the content of the face of the rotated record on its view, read rotated (`m2RotStage_faces_match`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

theorem forall₂_map_self {α : Type} {P : α → α → Prop} {g : α → α} :
    ∀ {l : List α}, (∀ a ∈ l, P a (g a)) → List.Forall₂ P l (l.map g)
  | [], _ => .nil
  | a :: _, h => .cons (h a List.mem_cons_self) (forall₂_map_self fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- A list rotated twice. -/
theorem rotate_rotate_back {α : Type} (N : List α) {p : ℕ} (hp : p ≤ N.length) (t : ℕ) :
    (N.rotate p).rotate (N.length - p + t) = N.rotate t := by
  rw [List.rotate_rotate, show p + (N.length - p + t) = t + N.length by omega, ← List.rotate_mod,
    Nat.add_mod_right, List.rotate_mod]

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {d : ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The contents of the rotated record, as maps on the views of the faces**: face by face, the darts and entries
are kept, and a map matching the old content on the reading read rotated matches the new content on the view read
rotated. -/
theorem m2RotStage_faces_match (hI : RunInv K r) (hFS : r.FormsSound K Kt) (hK : K.DetachedLocal) (nm : Naming)
    (ltr : ℕ → Letter) :
    List.Forall₂ (fun f₀ f₁ : List ℕ × List (List RItem) × ℕ => f₁.1 = f₀.1 ∧ f₁.2.1 = f₀.2.1 ∧
      ∀ (Rm : List ℕ → ℂ) (t₀ : ℕ), (∀ l, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f₀)).map ltr) l →
          Rm (l.rotate t₀) = contentMap K r f₀.2.2 l) →
        ∃ t₁, (readingLegs r.program nm (Record.faceReading f₀)).rotate t₀ =
            (readingLegs (m2RotStage ops r d).program nm (r.m2View d f₁)).rotate t₁ ∧
          ∀ l, Valid K.A.dim ((readingLegs (m2RotStage ops r d).program nm (r.m2View d f₁)).map ltr) l →
            Rm (l.rotate t₁) = contentMap K (m2RotStage ops r d) f₁.2.2 l)
      r.faces (m2RotStage ops r d).faces := by
  have hC := hI.toCore
  cases hw : r.m2Wrap d
  · rw [m2RotStage_of_not ops hw]
    have key := forall₂_map_self (l := r.faces) (g := id) (P := fun f₀ f₁ : List ℕ × List (List RItem) × ℕ =>
      f₁.1 = f₀.1 ∧ f₁.2.1 = f₀.2.1 ∧
      ∀ (Rm : List ℕ → ℂ) (t₀ : ℕ), (∀ l, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f₀)).map ltr) l →
          Rm (l.rotate t₀) = contentMap K r f₀.2.2 l) →
        ∃ t₁, (readingLegs r.program nm (Record.faceReading f₀)).rotate t₀ =
            (readingLegs r.program nm (r.m2View d f₁)).rotate t₁ ∧
          ∀ l, Valid K.A.dim ((readingLegs r.program nm (r.m2View d f₁)).map ltr) l →
            Rm (l.rotate t₁) = contentMap K r f₁.2.2 l) fun f _ => by
      have hv : r.m2View d f = Record.faceReading f := by simp [Record.m2View, hw]
      refine ⟨rfl, rfl, fun Rm t₀ h => ⟨t₀, ?_, ?_⟩⟩
      · simp only [id, hv]
      · simp only [id, hv]; exact h
    rwa [List.map_id] at key
  obtain ⟨fm, hfm, hfn, hex, hfaces, hprog, hT⟩ := m2RotStage_shape ops hw hFS
  have hitems_lt : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := by
    intro x hx
    rw [m2RotItems_eq, List.mem_map] at hx
    obtain ⟨it, hit, rfl⟩ := hx
    have hit' : it ∈ r.allItems := by
      have : it ∈ Record.faceReading (r.m2White d) := by rw [m2White_reading]; exact List.mem_append_left _ hit
      unfold Record.faceReading at this
      exact List.mem_flatMap.mpr ⟨_, m2White_mem hw, (List.reverse_perm _).flatten.subset this⟩
    obtain ⟨t, ht, hit''⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit')
    exact RTree.node_lt_of_ritems_m2r t (hI.treesBelow t ht) it hit''
  obtain ⟨-, ⟨more, hmore⟩, -, hwp⟩ := m2RotDual_spec (d := d) hI.backward (m2RotItems_ne hw) hitems_lt
  set r₁ := m2RotStage ops r d with hr₁
  have hp₁ : r₁.program = r.program ++ more := by rw [hprog, hmore]
  have hE : r.Extends r₁ := ⟨⟨more, hp₁⟩, ⟨_, hex⟩⟩
  have hval : ∀ j < r.exprs.length, nodeValue K r₁ j = nodeValue K r j := fun j hj =>
    nodeValue_extend hK hE hI.backward hI.exprsBelow j hj
  have hcont : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := fun f hf => by
    obtain ⟨its, hl, -⟩ := hI.contentItems f hf
    exact lt_of_exprLegs_some hl
  obtain ⟨hfi, hget⟩ := m2White_get hw
  have hWm := m2White_mem hw
  have hWfi : r.faces[r.m2WhiteIdx d] = r.m2White d := by
    have := List.getElem?_eq_getElem hfi; rw [hget] at this; exact (Option.some.inj this).symm
  have hzW : r.m2z d ∈ (r.m2White d).1 := by
    have := List.findIdx_getElem (xs := r.faces)
      (p := fun f : List ℕ × List (List RItem) × ℕ => decide (r.m2z d ∈ f.1)) (w := hfi)
    rw [← hWfi]; simp only [decide_eq_true_eq] at this; exact this
  have honeZ := filter_mem_length_le r.faces Prod.fst (r.m2z d) hI.facesNodup.1
  have hRL : ∀ f ∈ r.faces, ∀ its : List RItem, (∀ it ∈ its, it ∈ Record.faceReading f) →
      readingLegs r₁.program nm its = readingLegs r.program nm its := fun f hf its h => by
    rw [hp₁]
    exact readingLegs_withProgram hC more nm fun it hit => faceReading_allItems hC hf it (h it hit)
  rw [hfaces, modify_eq_map_ite hC.contentsFree.1 hfi, hWfi]
  refine forall₂_map_self fun f₀ hf₀ => ?_
  by_cases hc : f₀.2.2 = (r.m2White d).2.2
  · -- the white face around `z`
    have hf₀W : f₀ = r.m2White d := List.inj_on_of_nodup_map hC.contentsFree.1 hf₀ hWm hc
    subst hf₀W
    rw [if_pos rfl]
    refine ⟨rfl, rfl, fun Rm t₀ h => ?_⟩
    have hv : r.m2View d ((r.m2White d).1, (r.m2White d).2.1, r.exprs.length + 4) =
        r.m2RotPost d ++ r.m2RotPre d := by
      simp only [Record.m2View, hw, hzW, and_self, ↓reduceIte]; rfl
    rw [hv]
    have hsub : ∀ it ∈ r.m2RotPost d ++ r.m2RotPre d, it ∈ Record.faceReading (r.m2White d) := by
      intro it hit
      rw [m2White_reading]
      rcases List.mem_append.mp hit with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h
    rw [hRL _ hWm _ hsub, m2White_reading, readingLegs_app_fuse, readingLegs_app_fuse]
    rw [m2White_reading, readingLegs_app_fuse] at h
    set A := readingLegs r.program nm (r.m2RotPre d) with hA
    set B := readingLegs r.program nm (r.m2RotPost d) with hB
    have hN : B ++ A = (A ++ B).rotate A.length := (List.rotate_append_length_eq A B).symm
    have hle : A.length ≤ (A ++ B).length := by simp
    refine ⟨(A ++ B).length - A.length + t₀, ?_, fun l hl => ?_⟩
    · rw [hN, rotate_rotate_back _ hle]
    · -- the content of the rotated face
      have hlen : l.length = (A ++ B).length := by
        have := hl.length_eq; simp only [List.length_map, List.length_append] at this ⊢; omega
      have hk : ((r.m2RotDual d).2.word (r.m2RotDual d).1).length = A.length := by
        rw [hwp, length_dualWord', m2RotItems_eq, ← flatMap_itemWord, hA, length_readingLegs, length_flatMap_itemWord_m2r]; rfl
      have hfnl : fm.node < r.exprs.length := (form_lt hC hfm).1
      have hget4 : r₁.exprs[r.exprs.length + 4]? =
          some (.rotate fm.node (((r.m2RotDual d).2.word (r.m2RotDual d).1).length)) := by
        rw [hex, List.getElem?_append_right (by omega)]
        simp [rotateNodes]
      have hrot := nodeValue_rotate_of (K := K) hget4 (by omega)
      have htgt : (nodeValue K r fm.node).tgt.length = (A ++ B).length := by
        rw [hfn, hI.contentWord _ hWm, m2White_reading, List.flatMap_append, List.length_append,
          List.length_append, length_flatMap_itemWord_m2r, length_flatMap_itemWord_m2r, hA, hB,
          length_readingLegs, length_readingLegs]; rfl
      show Rm (l.rotate _) = (nodeValue K r₁ (r.exprs.length + 4)).f l []
      rw [hrot, hval _ hfnl]
      show Rm (l.rotate _) = (nodeValue K r fm.node).f (l.drop ((nodeValue K r fm.node).tgt.length -
        ((r.m2RotDual d).2.word (r.m2RotDual d).1).length) ++ l.take ((nodeValue K r fm.node).tgt.length -
        ((r.m2RotDual d).2.word (r.m2RotDual d).1).length)) []
      rw [htgt, hk, ← hlen, ← List.rotate_eq_drop_append_take (by omega)]
      have hv₀ : Valid K.A.dim ((A ++ B).map ltr) (l.rotate (l.length - A.length)) := by
        have h1 := valid_rotate hl ((A ++ B).length - A.length)
        have e : ∀ (L : List Letter) (n : ℕ), n = L.length → L.rotate n = L := by
          intro L n h; subst h; exact List.rotate_length L
        rw [hN, List.map_rotate, List.rotate_rotate, show A.length + ((A ++ B).length - A.length) = (A ++ B).length
          by simp, e _ _ (by simp)] at h1
        rw [hlen]
        exact h1
      have := h _ hv₀
      rw [List.rotate_rotate, hlen] at this
      rw [hlen]
      unfold contentMap at this
      rw [← hfn] at this
      exact this
  · -- another face
    rw [if_neg hc]
    have hzf : ¬ r.m2z d ∈ f₀.1 := fun hz => hc (by
      rw [eq_of_filter_length_le honeZ hf₀ hWm (by simpa using hz) (by simpa using hzW)])
    have hv : r.m2View d f₀ = Record.faceReading f₀ := by simp [Record.m2View, hzf]
    refine ⟨rfl, rfl, fun Rm t₀ h => ⟨t₀, ?_, fun l hl => ?_⟩⟩
    · rw [hv, hRL _ hf₀ _ fun it hit => hit]
    · rw [hv, hRL _ hf₀ _ fun it hit => hit] at hl
      have := h l hl
      unfold contentMap at this ⊢
      rw [hval _ (hcont f₀ hf₀)]
      exact this

end SymPlGH.Paper.Section14Record
