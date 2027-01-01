module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsRot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergePipe

/-!
# The runs of the shaded doubled leaf: the closings of the merged content on the scratch record (proof of
Lemma 14.23, Lemma 14.39(d))

The closings of the pipeline of the shaded doubled leaf are closings of the content of the first face of the scratch
record (`closeStep_scratch`), at the places that the closings of the shaded bigon read off a reading
(`Record.sbCloses`):

* the closings of the removed crossings of the hub (`slStubCloses`) read their places off the reading as the shaded
  bigon does (`slStubCloses_scratch`);
* the closings of the block `V` against its dual (`slCloseItems`) are the closings of the crossings of a list of
  keys and nodes, when the reading holds, after a part `Z` of `i₀` letters, the near sides of the crossings backwards
  and then their far sides (`slCloseItems_scratch`); the closings then meet the two sides of each crossing next to
  each other (`sbMergeCloses_nested`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit}

/-! ## The near and the far sides of a list of crossings -/

/-- The near sides of a list of crossings (key, node). -/
def slNearIts (ps : List (ℕ × ℕ)) : List RItem := ps.map fun x => ⟨x.1, some false, x.2⟩

/-- The far sides of a list of crossings (key, node). -/
def slFarIts (ps : List (ℕ × ℕ)) : List RItem := ps.map fun x => ⟨x.1, some true, x.2⟩

/-- The closings of a list of crossings (key, node), each against the string of its node. -/
def slCloseList (ps : List (ℕ × ℕ)) : List (ℕ × ℕ × Bool) := ps.map fun x => (x.1, x.2, true)

theorem sbItemsLen_append_sl (ws : WordProgram) (a b : List RItem) :
    sbItemsLen ws (a ++ b) = sbItemsLen ws a + sbItemsLen ws b := by
  simp [sbItemsLen]

theorem sbItemsLen_reverse (ws : WordProgram) (a : List RItem) : sbItemsLen ws a.reverse = sbItemsLen ws a := by
  simp [sbItemsLen, List.sum_reverse]

theorem sbItemsLen_nearIts (ws : WordProgram) (ps : List (ℕ × ℕ)) :
    sbItemsLen ws (slNearIts ps) = ((ps.map fun x => (ws.word x.2).length)).sum := by
  simp [sbItemsLen, slNearIts, Function.comp_def]

theorem slLetters_pairs (ws more : WordProgram) (ps : List (ℕ × ℕ)) (hp : ∀ x ∈ ps, x.2 < ws.length) :
    slLetters (ws ++ more) (ps.map fun x => (x.2, true)) = ((ps.map fun x => (ws.word x.2).length)).sum := by
  unfold slLetters itemsString
  rw [List.length_flatMap, List.map_map]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply, length_crossWord_node]
  rw [WordProgram.word_append _ _ (hp x hx)]

/-! ## The closings on the scratch record -/

section Scratch

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- A closing writes two expressions, the last the closed node. -/
theorem closeStep_facts {forms₀ : List BVForm} (i p : ℕ) (rf : Record × BVForm)
    (hlt : ∀ g ∈ forms₀, g.node < rf.1.exprs.length) :
    (∀ g ∈ forms₀, g.node ≠ (closeStep i p rf).2.node) ∧ (∀ g ∈ forms₀, g.node < (closeStep i p rf).1.exprs.length) ∧
      (closeStep i p rf).1.program = rf.1.program := by
  have e : (closeStep i p rf).1.exprs.length = rf.1.exprs.length + 2 := by
    unfold closeStep; rw [pushExprs_eq_with]; simp
  refine ⟨fun g hg => ?_, fun g hg => ?_, ?_⟩
  · show g.node ≠ rf.1.exprs.length + 1
    have := hlt g hg; omega
  · rw [e]; have := hlt g hg; omega
  · unfold closeStep; rw [pushExprs_eq_with]

theorem slNearNode_extends_sl (ws : WordProgram) (p : ℕ) (inv : Bool) :
    ∃ more, (slNearNode ws p inv).2 = ws ++ more := by
  unfold slNearNode; split
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩

/-- **The closings of the removed crossings on the scratch record** are those of the shaded bigon, at the places
read off the same reading. -/
theorem slStubCloses_scratch {F : List (List ℕ × List (List RItem) × ℕ)} (hF : 0 < F.length) {forms₀ : List BVForm}
    (ws : WordProgram) : ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm),
    (∀ g ∈ forms₀, g.node ≠ rf.2.node) → (∀ g ∈ forms₀, g.node < rf.1.exprs.length) →
    (∃ more, rf.1.program = ws ++ more) → (∀ x ∈ its, x.node < ws.length) →
    Record.slScratch F 0 forms₀ ((slStubCloses l its rf).1, (slStubCloses l its rf).2.1) =
      Record.sbCloses ws 0 l its (Record.slScratch F 0 forms₀ rf)
  | [], _, _, _, _, _, _ => rfl
  | (key, p, inv) :: rest, its, rf, hn, hlt, ⟨more, hmore⟩, hits => by
    set i := slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
      ({ rf.1 with program := rf.1.program } : Record).slItemFlag it) with hi
    have hpos : i = sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key)) := by
      rw [hi]
      unfold slLetters itemsString sbItemsLen
      rw [List.length_flatMap, List.map_map]
      congr 1
      refine List.map_congr_left fun x hx => ?_
      simp only [Function.comp_apply, length_crossWord_node, Record.slItemFlag_node]
      rw [hmore, WordProgram.word_append _ _ (hits x ((List.takeWhile_sublist _).subset hx))]
    set rf' := closeStep i (slNearNode rf.1.program p inv).1
      ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2) with hrf'
    have hstep : Record.slScratch F 0 forms₀ rf' = (Record.slScratch F 0 forms₀ rf).sbClose 0 i p (!inv) :=
      closeStep_scratch hF hn i p inv
    obtain ⟨hn', hlt', hp'⟩ := closeStep_facts (forms₀ := forms₀) i (slNearNode rf.1.program p inv).1
      ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2) hlt
    obtain ⟨m', hm'⟩ := slNearNode_extends_sl rf.1.program p inv
    have hrw : slStubCloses ((key, p, inv) :: rest) its rf =
        slStubCloses rest (its.filter fun it => decide (it.key ≠ key)) rf' := rfl
    have hrw' : Record.sbCloses ws 0 ((key, p, inv) :: rest) its (Record.slScratch F 0 forms₀ rf) =
        Record.sbCloses ws 0 rest (its.filter fun it => decide (it.key ≠ key))
          ((Record.slScratch F 0 forms₀ rf).sbClose 0 (sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key)))
            p (!inv)) := rfl
    rw [hrw, hrw', ← hpos, ← hstep]
    exact slStubCloses_scratch hF ws rest _ rf' hn' hlt'
      ⟨more ++ m', by rw [hp']; show (slNearNode rf.1.program p inv).2 = _; rw [hm', hmore, List.append_assoc]⟩
      (fun x hx => hits x (List.mem_of_mem_filter hx))

/-- **The closings of the block against its dual on the scratch record** are the closings of the crossings of a list
of keys and nodes, when the reading holds, after a part `Z` of `i₀` letters, the near sides of the crossings
backwards and then their far sides. -/
theorem slCloseItems_scratch {F : List (List ℕ × List (List RItem) × ℕ)} (hF : 0 < F.length) {forms₀ : List BVForm}
    (ws : WordProgram) (i₀ : ℕ) (Z : List RItem) (hZ : sbItemsLen ws Z = i₀) :
    ∀ (ps : List (ℕ × ℕ)) (C : List RItem) (rf : Record × BVForm),
    (∀ g ∈ forms₀, g.node ≠ rf.2.node) → (∀ g ∈ forms₀, g.node < rf.1.exprs.length) →
    (∃ more, rf.1.program = ws ++ more) → (∀ x ∈ ps, x.2 < ws.length) →
    (ps.map Prod.fst).Nodup → (∀ x ∈ Z, x.key ∉ ps.map Prod.fst) → (∀ x ∈ C, x.key ∉ ps.map Prod.fst) →
    Record.slScratch F 0 forms₀ (slCloseItems i₀ (ps.map fun x => (x.2, true)) rf) =
      Record.sbCloses ws 0 (slCloseList ps) (Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ C)
        (Record.slScratch F 0 forms₀ rf)
  | [], C, rf, _, _, _, _, _, _, _ => rfl
  | (κ, p) :: ps, C, rf, hn, hlt, ⟨more, hmore⟩, hps, hnd, hZk, hCk => by
    have hnd' := List.nodup_cons.mp hnd
    have hκ : κ ∉ ps.map Prod.fst := hnd'.1
    have hpl : p < ws.length := hps _ List.mem_cons_self
    set i := i₀ + slLetters rf.1.program (ps.map fun x => (x.2, true)) with hi
    have hrw : slCloseItems i₀ (((κ, p) :: ps).map fun x => (x.2, true)) rf =
        slCloseItems i₀ (ps.map fun x => (x.2, true)) (closeStep i (slNearNode rf.1.program p true).1
          ({ rf.1 with program := (slNearNode rf.1.program p true).2 }, rf.2)) := rfl
    set rf' := closeStep i (slNearNode rf.1.program p true).1
      ({ rf.1 with program := (slNearNode rf.1.program p true).2 }, rf.2) with hrf'
    have hstep : Record.slScratch F 0 forms₀ rf' = (Record.slScratch F 0 forms₀ rf).sbClose 0 i p (!true) :=
      closeStep_scratch hF hn i p true
    obtain ⟨hn', hlt', hp'⟩ := closeStep_facts (forms₀ := forms₀) i (slNearNode rf.1.program p true).1
      ({ rf.1 with program := (slNearNode rf.1.program p true).2 }, rf.2) hlt
    have hprog' : rf'.1.program = rf.1.program := by
      rw [hp']; show (slNearNode rf.1.program p true).2 = _; simp [slNearNode]
    -- the reading at the first closing
    have hsplit : Z ++ (slNearIts ((κ, p) :: ps)).reverse ++ slFarIts ((κ, p) :: ps) ++ C =
        (Z ++ (slNearIts ps).reverse) ++ (⟨κ, some false, p⟩ : RItem) :: (⟨κ, some true, p⟩ : RItem) ::
          (slFarIts ps ++ C) := by
      simp [slNearIts, slFarIts, List.append_assoc]
    have hN : ∀ x ∈ Z ++ (slNearIts ps).reverse, x.key ≠ κ := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · intro e; exact hZk x hx (by rw [e]; exact List.mem_cons_self)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
        intro e; exact hκ (by rw [← e]; exact List.mem_map_of_mem (f := Prod.fst) hy)
    have hC' : ∀ x ∈ slFarIts ps ++ C, x.key ≠ κ := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        intro e; exact hκ (by rw [← e]; exact List.mem_map_of_mem (f := Prod.fst) hy)
      · intro e; exact hCk x hx (by rw [e]; exact List.mem_cons_self)
    have hpos : sbItemsLen ws (((Z ++ (slNearIts ps).reverse) ++ (⟨κ, some false, p⟩ : RItem) ::
        (⟨κ, some true, p⟩ : RItem) :: (slFarIts ps ++ C)).takeWhile fun it => decide (it.key ≠ κ)) = i := by
      rw [takeWhile_split hN rfl, sbItemsLen_append_sl, hZ, sbItemsLen_reverse, sbItemsLen_nearIts, hi, hmore,
        slLetters_pairs ws more ps fun x hx => hps x (List.mem_cons_of_mem _ hx)]
    have hrw' : Record.sbCloses ws 0 (slCloseList ((κ, p) :: ps))
        ((Z ++ (slNearIts ps).reverse) ++ (⟨κ, some false, p⟩ : RItem) :: (⟨κ, some true, p⟩ : RItem) ::
          (slFarIts ps ++ C)) (Record.slScratch F 0 forms₀ rf) =
        Record.sbCloses ws 0 (slCloseList ps)
          (((Z ++ (slNearIts ps).reverse) ++ (⟨κ, some false, p⟩ : RItem) :: (⟨κ, some true, p⟩ : RItem) ::
            (slFarIts ps ++ C)).filter fun it => decide (it.key ≠ κ))
          ((Record.slScratch F 0 forms₀ rf).sbClose 0 (sbItemsLen ws (((Z ++ (slNearIts ps).reverse) ++
            (⟨κ, some false, p⟩ : RItem) :: (⟨κ, some true, p⟩ : RItem) :: (slFarIts ps ++ C)).takeWhile
              fun it => decide (it.key ≠ κ))) p (!true)) := rfl
    rw [hrw, hsplit, hrw', hpos, filter_split hN rfl rfl hC', ← hstep]
    have e : Z ++ (slNearIts ps).reverse ++ (slFarIts ps ++ C) = Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ C := by
      simp [List.append_assoc]
    rw [e]
    exact slCloseItems_scratch hF ws i₀ Z hZ ps C rf' hn' hlt' ⟨more, by rw [hprog', hmore]⟩
      (fun x hx => hps x (List.mem_cons_of_mem _ hx)) hnd'.2
      (fun x hx hm => hZk x hx (List.mem_cons_of_mem _ hm)) (fun x hx hm => hCk x hx (List.mem_cons_of_mem _ hm))

end Scratch

/-! ## The two sides of each crossing next to each other -/

/-- **The closings of a list of crossings meet the two sides of each next to each other**, when the reading holds,
after a part `Z`, the near sides of the crossings backwards and then their far sides. -/
theorem sbMergeCloses_nested (s : Record) (Z : List RItem) :
    ∀ (ps : List (ℕ × ℕ)) (C : List RItem), (ps.map Prod.fst).Nodup → (∀ x ∈ Z, x.key ∉ ps.map Prod.fst) →
    (∀ x ∈ C, x.key ∉ ps.map Prod.fst) → (∀ x ∈ ps, (x.1, x.2) ∈ Record.crossingItems s) →
    SbMergeCloses s (slCloseList ps) (Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ C) ∧
      stubsFilter (slCloseList ps) (Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ C) = Z ++ C
  | [], C, _, _, _, _ => ⟨trivial, by simp [slCloseList, slNearIts, slFarIts, stubsFilter]⟩
  | (κ, p) :: ps, C, hnd, hZk, hCk, hcr => by
    have hnd' := List.nodup_cons.mp hnd
    have hκ : κ ∉ ps.map Prod.fst := hnd'.1
    have hsplit : Z ++ (slNearIts ((κ, p) :: ps)).reverse ++ slFarIts ((κ, p) :: ps) ++ C =
        (Z ++ (slNearIts ps).reverse) ++ (⟨κ, some false, p⟩ : RItem) :: (⟨κ, some true, p⟩ : RItem) ::
          (slFarIts ps ++ C) := by
      simp [slNearIts, slFarIts, List.append_assoc]
    have hN : ∀ x ∈ Z ++ (slNearIts ps).reverse, x.key ≠ κ := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · intro e; exact hZk x hx (by rw [e]; exact List.mem_cons_self)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
        intro e; exact hκ (by rw [← e]; exact List.mem_map_of_mem (f := Prod.fst) hy)
    have hC' : ∀ x ∈ slFarIts ps ++ C, x.key ≠ κ := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        intro e; exact hκ (by rw [← e]; exact List.mem_map_of_mem (f := Prod.fst) hy)
      · intro e; exact hCk x hx (by rw [e]; exact List.mem_cons_self)
    have e : Z ++ (slNearIts ps).reverse ++ (slFarIts ps ++ C) = Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ C := by
      simp [List.append_assoc]
    obtain ⟨ih₁, ih₂⟩ := sbMergeCloses_nested s Z ps C hnd'.2 (fun x hx hm => hZk x hx (List.mem_cons_of_mem _ hm))
      (fun x hx hm => hCk x hx (List.mem_cons_of_mem _ hm)) (fun x hx => hcr x (List.mem_cons_of_mem _ hx))
    rw [hsplit]
    refine ⟨⟨Z ++ (slNearIts ps).reverse, slFarIts ps ++ C, rfl, hN, hC', hcr _ List.mem_cons_self, ?_⟩, ?_⟩
    · rw [e]; exact ih₁
    · show stubsFilter (slCloseList ps) (_) = _
      rw [filter_split hN rfl rfl hC', e]; exact ih₂

end SymPlGH.Paper.Section14Record
