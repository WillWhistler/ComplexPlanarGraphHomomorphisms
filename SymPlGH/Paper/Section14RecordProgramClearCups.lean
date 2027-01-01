module

public import SymPlGH.Paper.Section14RecordProgramClearEntries
public import SymPlGH.Paper.Section14RecordProgramShadedFaceFolds

/-!
# The cups of the clearing placed in the contents, as a fold of steps on a record (proof of Theorem 14.10,
`Clearing`)

A cup placed in the content of a face (`Record.clearCup`) is the placing of the clearing (`placeOneCup`) on the
expressions, the forms and the content of that face (`clearCup_cupState`); so the cups of a face one after the
other are `placeCups` (`clearCups_fold`), and the cups of all faces, face by face, are the faces, expressions and
forms of the clearing (`clearFaces_fold`). Each step adds at most three of width and small numbers
(`clearCup_bounds`), so the fold is computed by a machine (`clearCupStepP`, `faceFoldP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run isNatProgram isNatProgram_run)

/-! ## One cup -/

/-- **A cup placed in the content of the face `fi`** at the letter `c.1` by the string of the node `c.2`, as the
clearing places it: in the map of the stored form and in the content, or in the content alone without a form. -/
def Record.clearCup (r : Record) (fi : ℕ) (c : ℕ × ℕ) : Record :=
  match r.formOfNode (r.contentOf fi) with
  | some _ => r.cupFace c.2 fi c.1
  | none => (r.pushExprs [.placeCup c.2 (r.contentOf fi) c.1]).setContent fi r.exprs.length

theorem find?_beq_eq (l : List BVForm) (c : ℕ) :
    l.find? (fun fm => fm.node == c) = l.find? (fun fm => decide (fm.node = c)) := by
  congr 1

/-- **A cup on a record is the placing of the clearing** on its expressions, forms and the content of the face. -/
theorem clearCup_cupState (s : Record) (fi : ℕ) (c : ℕ × ℕ) :
    (s.clearCup fi c).exprs = (placeOneCup (s.exprs, s.forms, s.contentOf fi) c).1 ∧
      (s.clearCup fi c).forms = (placeOneCup (s.exprs, s.forms, s.contentOf fi) c).2.1 ∧
      (s.clearCup fi c).faces =
        s.faces.modify fi (fun f => (f.1, f.2.1, (placeOneCup (s.exprs, s.forms, s.contentOf fi) c).2.2)) := by
  unfold Record.clearCup placeOneCup
  simp only [find?_beq_eq]
  rcases h : s.forms.find? (fun fm => decide (fm.node = s.contentOf fi)) with _ | fm
  · have h' : s.formOfNode (s.contentOf fi) = none := h
    simp only [h']
    simp [Record.setContent, Record.pushExprs_eq, h]
  · have h' : s.formOfNode (s.contentOf fi) = some fm := h
    have hn : fm.node = s.contentOf fi := by simpa using List.find?_some h
    simp only [h']
    simp [Record.cupFace, h', Record.setContent, Record.setForm, Record.pushExprs_eq, hn, h]

theorem cdModify_modify {α : Type} (l : List α) (i : ℕ) (f g : α → α) :
    (l.modify i f).modify i g = l.modify i (g ∘ f) := by
  apply List.ext_getElem (by simp)
  intro n h₁ h₂
  simp only [List.getElem_modify]
  split_ifs <;> rfl

theorem contentOf_modify (fs : List (List ℕ × List (List RItem) × ℕ)) (fi c : ℕ) (h : fi < fs.length) :
    ((fs.modify fi fun f => (f.1, f.2.1, c)).getD fi ([], [], 0)).2.2 = c := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_modify]
  simp

/-- **The cups of a face one after the other are `placeCups`.** -/
theorem clearCups_fold (fi : ℕ) : ∀ (cs : List (ℕ × ℕ)) (s : Record), fi < s.faces.length →
    (cs.foldl (fun s c => s.clearCup fi c) s).exprs = (placeCups (s.exprs, s.forms, s.contentOf fi) cs).1 ∧
      (cs.foldl (fun s c => s.clearCup fi c) s).forms = (placeCups (s.exprs, s.forms, s.contentOf fi) cs).2.1 ∧
      (cs.foldl (fun s c => s.clearCup fi c) s).faces =
        s.faces.modify fi (fun f => (f.1, f.2.1, (placeCups (s.exprs, s.forms, s.contentOf fi) cs).2.2))
  | [], s, hfi => by
    refine ⟨rfl, rfl, ?_⟩
    apply List.ext_getElem (by simp)
    intro n h₁ h₂
    simp only [List.getElem_modify, placeCups, List.foldl_nil]
    split_ifs with hn
    · subst hn; simp [Record.contentOf, List.getElem?_eq_getElem hfi]
    · rfl
  | c :: cs, s, h => by
    obtain ⟨h1, h2, h3⟩ := clearCup_cupState s fi c
    have hl : fi < (s.clearCup fi c).faces.length := by rw [h3]; simpa using h
    have hc : (s.clearCup fi c).contentOf fi = (placeOneCup (s.exprs, s.forms, s.contentOf fi) c).2.2 := by
      unfold Record.contentOf; rw [h3]; exact contentOf_modify _ _ _ h
    obtain ⟨k1, k2, k3⟩ := clearCups_fold fi cs (s.clearCup fi c) hl
    simp only [List.foldl_cons]
    rw [h1, h2, hc] at k1 k2 k3
    rw [h3, cdModify_modify] at k3
    have e : placeCups (s.exprs, s.forms, s.contentOf fi) (c :: cs) =
        placeCups (placeOneCup (s.exprs, s.forms, s.contentOf fi) c) cs := rfl
    refine ⟨by rw [e]; exact k1, by rw [e]; exact k2, by rw [k3, e]; rfl⟩

/-! ## The cups of all faces -/

theorem modify_append_length {α : Type} (f : α → α) (b : α) (B : List α) : ∀ A : List α,
    (A ++ b :: B).modify A.length f = A ++ f b :: B
  | [] => by simp
  | a :: A => by simp [modify_append_length f b B A]

theorem getD_append_length {α : Type} (b d : α) (B : List α) (A : List α) : (A ++ b :: B).getD A.length d = b := by
  simp

section Faces

variable (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok))

/-- The faces before the cups: each with its new entries and its old content. -/
def clearFaceStart (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  (f.1, clearEntries r x secs f, f.2.2)

/-- **The cups of the faces, face by face**, each with the place of its face from `k`. -/
def clearEvents (fs : List (List ℕ × List (List RItem) × ℕ)) (k : ℕ) : List (ℕ × (ℕ × ℕ)) :=
  (fs.mapIdx fun i f => (i, f)).flatMap fun p => (clearFaceCups r ws x secs p.2).map fun c => (k + p.1, c)

theorem clearEvents_cons (f : List ℕ × List (List RItem) × ℕ) (fs : List (List ℕ × List (List RItem) × ℕ)) (k : ℕ) :
    clearEvents r ws x secs (f :: fs) k =
      (clearFaceCups r ws x secs f).map (fun c => (k, c)) ++ clearEvents r ws x secs fs (k + 1) := by
  unfold clearEvents
  rw [mapIdx_flatMap_cons]
  simp only [Nat.add_zero]
  congr 1
  congr 1; funext p; congr 1; funext c; congr 1; omega

/-- **The cups of all faces placed one after the other are the clearing of the faces**, its expressions and forms. -/
theorem clearFaces_fold : ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (A : List (List ℕ × List (List RItem) × ℕ))
    (s : Record), s.faces = A ++ fs.map (clearFaceStart r x secs) →
    ((clearEvents r ws x secs fs A.length).foldl (fun s e => s.clearCup e.1 e.2) s).faces =
        A ++ (clearFaces r ws x secs fs (s.exprs, s.forms)).1 ∧
      ((clearEvents r ws x secs fs A.length).foldl (fun s e => s.clearCup e.1 e.2) s).exprs =
        (clearFaces r ws x secs fs (s.exprs, s.forms)).2.1 ∧
      ((clearEvents r ws x secs fs A.length).foldl (fun s e => s.clearCup e.1 e.2) s).forms =
        (clearFaces r ws x secs fs (s.exprs, s.forms)).2.2
  | [], A, s, h => by simp [clearEvents, clearFaces, h]
  | f :: fs, A, s, h => by
    rw [clearEvents_cons, List.foldl_append, List.foldl_map]
    have hl : A.length < s.faces.length := by rw [h]; simp
    have hc : s.contentOf A.length = f.2.2 := by
      unfold Record.contentOf; rw [h, List.map_cons, getD_append_length]; rfl
    obtain ⟨k1, k2, k3⟩ := clearCups_fold A.length (clearFaceCups r ws x secs f) s hl
    rw [hc] at k1 k2 k3
    set t := placeCups (s.exprs, s.forms, f.2.2) (clearFaceCups r ws x secs f)
    set s₁ := (clearFaceCups r ws x secs f).foldl (fun s c => s.clearCup A.length c) s
    have h₁ : s₁.faces = (A ++ [(f.1, clearEntries r x secs f, t.2.2)]) ++ fs.map (clearFaceStart r x secs) := by
      rw [k3, h, List.map_cons, modify_append_length]; simp [clearFaceStart]
    have ih := clearFaces_fold fs (A ++ [(f.1, clearEntries r x secs f, t.2.2)]) s₁ h₁
    simp only [List.length_append, List.length_singleton] at ih
    rw [k1, k2] at ih
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [i1]; simp [clearFaces, t]
    · rw [i2]; rfl
    · rw [i3]; rfl

end Faces

/-! ## The bounds of a cup -/

theorem cdMem_modify_cases {α : Type} {l : List α} {i : ℕ} {g : α → α} {x : α} (h : x ∈ l.modify i g) :
    x ∈ l ∨ ∃ hi : i < l.length, x = g l[i] := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h
  rw [List.getElem_modify]
  split_ifs with h'
  · subst h'; exact Or.inr ⟨by simpa using hn, rfl⟩
  · exact Or.inl (List.getElem_mem _)

/-- **The bounds of a cup without a form**: at most one more of width, numbers below those of the record, the node and
the letter. -/
theorem clearCupNone_bounds {Y : ℕ} (hY : 4 ≤ Y) (r : Record) (fi P pos : ℕ) (h : AllLe Y r.tokens) :
    ((r.pushExprs [.placeCup P (r.contentOf fi) pos]).setContent fi r.exprs.length).width ≤ r.width + 1 ∧
      AllLe (Y + P + pos + 22) ((r.pushExprs [.placeCup P (r.contentOf fi) pos]).setContent fi r.exprs.length).tokens := by
  have h0 : (ENode.placeCup P (r.contentOf fi) pos).width = 0 := rfl
  constructor
  · simp only [Record.setContent, Record.pushExprs_eq, Record.width, Record.faceDarts, Record.faceEntries,
      Record.items, Record.programNodes, Record.exprNodes, Record.exprWidth, Record.treeNodes, Record.hangingTrees,
      List.length_map, List.length_append, List.map_append, List.sum_append, List.length_modify, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, h0, List.length_cons, List.length_nil]
    rw [map_modify_fixed (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1, r.exprs.length))
        (fun f => f.1.length) (fun _ => rfl),
      map_modify_fixed (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1, r.exprs.length))
        (fun f => f.2.1.length) (fun _ => rfl),
      map_modify_fixed (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1, r.exprs.length))
        (fun f => f.2.1.flatten.length) (fun _ => rfl)]
    omega
  · rw [tokens_allLe_iff] at h ⊢
    obtain ⟨hg, hv, hs, hf, hp, he, hb, hq⟩ := h
    rw [allLe_listCode] at hf he
    have hcont : r.contentOf fi ≤ Y := by
      unfold Record.contentOf
      rw [List.getD_eq_getElem?_getD]
      rcases e : r.faces[fi]? with _ | f
      · simp
      · have := hf.2 f (List.mem_of_getElem? e)
        simp only [Option.getD_some]
        simp only [allLe_pairCode, allLe_natCode] at this
        exact this.2.2
    simp only [Record.setContent, Record.pushExprs_eq]
    refine ⟨hg.mono (by omega), hv.mono (by omega), hs.mono (by omega), ?_, hp.mono (by omega), ?_, hb.mono (by omega),
      by omega⟩
    · rw [allLe_listCode]
      refine ⟨by simp; omega, fun f hf' => ?_⟩
      rcases cdMem_modify_cases hf' with hf₀ | ⟨hi, rfl⟩
      · exact (hf.2 f hf₀).mono (by omega)
      · have := hf.2 _ (List.getElem_mem hi)
        simp only [allLe_pairCode, allLe_natCode] at this ⊢
        exact ⟨this.1.mono (by omega), this.2.1.mono (by omega), by omega⟩
    · rw [allLe_listCode]
      refine ⟨by simp; omega, fun e he' => ?_⟩
      rcases List.mem_append.1 he' with he' | he'
      · exact (he.2 e he').mono (by omega)
      · simp only [List.mem_singleton] at he'
        subst he'
        exact (node3_allLe (X := Y + P + pos + 5) (by omega) _ (by simp [ENode.fields, AllLe]; omega)
          (by simp [ENode.fields]) rfl rfl rfl (by simp [ENode.fields])).mono (by omega)

/-- **The bounds of a cup.** -/
theorem clearCup_bounds {Y : ℕ} (hY : 4 ≤ Y) (r : Record) (fi : ℕ) (c : ℕ × ℕ) (h : AllLe Y r.tokens) :
    (r.clearCup fi c).width ≤ r.width + 3 ∧ AllLe (Y + (c.1 + c.2) + (c.1 + c.2) + r.width + 40) (r.clearCup fi c).tokens := by
  unfold Record.clearCup
  split
  · obtain ⟨h1, h2⟩ := cupFace_bounds hY r c.2 fi c.1 h
    exact ⟨by omega, h2.mono (by omega)⟩
  · obtain ⟨h1, h2⟩ := clearCupNone_bounds hY r fi c.2 c.1 h
    exact ⟨by omega, h2.mono (by omega)⟩

/-! ## The machine of a cup -/

/-- The input of a cup step: the record, and the face with the letter and the node. -/
abbrev ClearCupIn := Record × (ℕ × (ℕ × ℕ))
abbrev clearCupInBits : BitEncoding ClearCupIn := prodBitEncoding recordData (prodBitEncoding NB (prodBitEncoding NB NB))

/-- **A cup placed in the content of a face** (`Record.clearCup`), as a step on a record. -/
def clearCupStepP : Program ClearCupIn Record clearCupInBits recordData :=
  let r : Program ClearCupIn Record clearCupInBits recordData := projectFirst recordData _
  let fi : Program ClearCupIn ℕ clearCupInBits NB := (projectFirst NB _).comp (projectSecond recordData _)
  let pos : Program ClearCupIn ℕ clearCupInBits NB :=
    (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond recordData _))
  let P : Program ClearCupIn ℕ clearCupInBits NB :=
    (projectSecond NB NB).comp ((projectSecond NB _).comp (projectSecond recordData _))
  ifProgram (isNatProgram (lengthProgram (formsOfNodeP r (contentOfP r fi))) 0)
    (recordP (graphP r) (vertexTreesP r) (stretchesP r) (setContentFacesP r fi (lengthProgram (exprsP r))) (programP r)
      (appP (exprsP r) (singleProgram (cupNodeP P (contentOfP r fi) pos))) (formsP r) (qP r))
    (cupStepProgram.comp (r.fanout (P.fanout (fi.fanout pos))))

theorem clearCupStepP_run (r : Record) (fi : ℕ) (c : ℕ × ℕ) : clearCupStepP.run (r, (fi, c)) = r.clearCup fi c := by
  unfold Record.clearCup
  rw [formOfNode_eq]
  by_cases h : (r.forms.filter fun fm => decide (fm.node = r.contentOf fi)).length = 0
  · simp only [clearCupStepP, ifProgram_run, isNatProgram_run, lengthProgram_run, formsOfNodeP_run, contentOfP_run, h, if_true,
      decide_true, Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, recordP_run,
      graphP_run, vertexTreesP_run, stretchesP_run, setContentFacesP_run, exprsP_run, programP_run, appP_run,
      singleProgram_run, cupNodeP_run, formsP_run, qProgram_run, Record.setContent, Record.pushExprs_eq]
  · simp only [clearCupStepP, ifProgram_run, isNatProgram_run, lengthProgram_run, formsOfNodeP_run, contentOfP_run, h, if_false,
      decide_false, Bool.false_eq_true, Program.comp_run, Function.comp_apply, Program.fanout_run, projectFirst_run,
      projectSecond_run, cupStepProgram_run]

theorem num_lt_two_pow (x : ℕ × (ℕ × ℕ)) : x.2.1 + x.2.2 < 2 ^ (prodBitEncoding NB (prodBitEncoding NB NB)).size x := by
  obtain ⟨a, b, c⟩ := x
  simp only [prodBitEncoding_size, natBitEncoding_size_eq_natSize] at *
  have hb := Nat.lt_size_self b
  have hc := Nat.lt_size_self c
  have : 2 ^ Nat.size b + 2 ^ Nat.size c ≤ 2 ^ (2 * NB.size a + 1 + (2 * NB.size b + 1 + NB.size c)) := by
    rw [natBitEncoding_size_eq_natSize, natBitEncoding_size_eq_natSize, natBitEncoding_size_eq_natSize]
    have h1 : 2 ^ Nat.size b ≤ 2 ^ (2 * Nat.size a + 2 * Nat.size b + Nat.size c + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ Nat.size c ≤ 2 ^ (2 * Nat.size a + 2 * Nat.size b + Nat.size c + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 2 ^ (2 * Nat.size a + 1 + (2 * Nat.size b + 1 + Nat.size c)) =
        2 * 2 ^ (2 * Nat.size a + 2 * Nat.size b + Nat.size c + 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  rw [natBitEncoding_size_eq_natSize, natBitEncoding_size_eq_natSize, natBitEncoding_size_eq_natSize] at this
  omega

/-- **The cups placed one after the other, by the machine**, on every record and every list of cups. -/
theorem clearCupsP_run (r : Record) (es : List (ℕ × (ℕ × ℕ))) :
    (recordFoldP clearCupStepP emptyRecord faceFoldCap 2).run (r, es) = es.foldl (fun s e => s.clearCup e.1 e.2) r := by
  rw [faceFoldP_run clearCupStepP (fun x => x.2.1 + x.2.2) num_lt_two_pow (fun Y s x hY h => by
    rw [clearCupStepP_run]; exact clearCup_bounds hY s x.1 x.2 h) r es]
  congr 1; funext s e; rw [clearCupStepP_run]

end SymPlGH.Paper.Section14Record
