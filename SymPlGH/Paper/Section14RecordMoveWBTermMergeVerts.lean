module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeOp
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeState
public import SymPlGH.Paper.Section14OpenUnmarkedCleanIter

/-!
# The unshaded bigon on records: the trees after the merge (Theorem 14.10)

The trees of the vertices of the cleaned state after the merge are those of the record after the merge
(`merge_verts`): the vertex of the deleted `P` and that of the deleted `Q` lose the chains of their corners on both
sides, the other vertices keep their trees, and the roots are renumbered by rank.

* `MergeShape`: the shape of the trees of the two vertices in the record before the merge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)

/-- **A record tree with the structure of the cleaned state tree matches the state tree.** -/
theorem matches_of_merged' {Kt : OpenKit} {s : Bool} {T t : CTree} (h : CTree.Merged t T.clean) :
    CTree.Matches Kt s T t := by
  refine ⟨?_, h⟩
  have h₂ := CTree.Merged.agrees Kt s h
  refine ⟨?_, ?_, fun p hp κ ℓ => ?_⟩
  · rw [← CTree.items_clean T]; exact h₂.1
  · rw [← CTree.word_clean _ T]; exact h₂.2.1
  · rw [← CTree.val_clean _ T p hp]; exact h₂.2.2 p hp κ ℓ

/-- A tree below the root crossing `ρ`, when there is one. -/
def wrapRoot : Option (ℕ × ℕ × Bool) → RTree → RTree
  | some x, t => .crossing x.1 x.2.1 x.2.2 t
  | none, t => t

theorem dropAt_wrapRoot (ρ : Option (ℕ × ℕ × Bool)) (k : ℕ) (t : RTree) :
    (wrapRoot ρ t).dropAt ρ.isSome k = wrapRoot ρ (t.dropEq k) := by
  cases ρ with
  | none => rfl
  | some x => rfl

/-- The root crossing `ρ` of the record stands for the root strip `W, a, b` of the state (absent when it is empty). -/
def MergeRootOK (ws : WordProgram) (nm : Naming) (ρ : Option (ℕ × ℕ × Bool)) (W : Word) (a b : List ℕ) : Prop :=
  match ρ with
  | some x => crossWord ws x.2.1 x.2.2 = W ∧ names nm x.1 nearSide 0 W.length = a ∧
      names nm x.1 farSide 0 W.length = b ∧ ¬ (W = [] ∧ a = [] ∧ b = [])
  | none => W = [] ∧ a = [] ∧ b = []

/-- **The shape of the trees of the two vertices of the bigon in the record before the merge**, at the dart `i`: the
tree of the vertex of `i` is the root crossing `ρ` of the visit (reading the root strip `W, a, b`, absent when it is
empty) above a tree whose first child is the chain of the deleted `P` (or that chain alone); the tree of the vertex of
`F i` has the bare corner of the deleted `Q` as its first child (or is that corner). -/
structure MergeShape (r : Record) (nm : Naming) (i : ℕ) (ρ : Option (ℕ × ℕ × Bool)) (W : Word) (a b : List ℕ) :
    Prop where
  treeX : ∀ w ∈ r.vertexTrees, w.1 = i → ∃ (body Ar : RTree) (rest : RForest), w.2 = wrapRoot ρ body ∧
    (body = .equality (.cons Ar rest) ∨ body = Ar) ∧ Ar.chainTo (r.mgKzN i) = true
  treeY : ∀ w ∈ r.vertexTrees, w.1 = r.graph.F i → ∃ (body : RTree) (rest : RForest), w.2 = body ∧
    (body = .equality (.cons (.corner (r.mgKbN i)) rest) ∨ body = .corner (r.mgKbN i))
  root : MergeRootOK r.program nm ρ W a b

/-! ## Cleaning the trees of the two vertices -/

theorem stackOn_open (C : CTree) : ∀ ps : StripStack,
    SymPlGH.Decision.Even.Open.stackOn ps C = stackOn ps C
  | [] => rfl
  | (W, a, b) :: ps => by
      simp only [SymPlGH.Decision.Even.Open.stackOn, stackOn, stackOn_open C ps]

/-- The cleaned record of a vertex: the marks stripped, every ghost removed. -/
def cleanV {D : Type} (v : VRec D) : VRec D := ⟨v.root, v.ds, v.tree.stripMarks.gclean⟩

theorem stripMarks_stackOn_leaf_of_ne {k : ℕ} (h₁ : k ≠ markOne) (h₂ : k ≠ markTwo) :
    ∀ ps : StripStack, (stackOn ps (.leaf k)).stripMarks = stackOn ps (.leaf k)
  | [] => by simp [CTree.stripMarks, stackOn, CTree.substAt, h₁, h₂]
  | (W, a, b) :: ps => by
      have := stripMarks_stackOn_leaf_of_ne h₁ h₂ ps
      simp only [CTree.stripMarks, stackOn, CTree.substAt] at this ⊢
      rw [this]

theorem gclean_stackOn_leaf (k : ℕ) : ∀ ps : StripStack,
    (stackOn ps (.leaf k)).gclean = stackOn ps (.leaf k) ∧ (stackOn ps (.leaf k)).isGhost = false
  | [] => ⟨rfl, rfl⟩
  | (W, a, b) :: ps => by
      obtain ⟨h₁, h₂⟩ := gclean_stackOn_leaf k ps
      exact ⟨by simp only [stackOn, CTree.gclean, h₁], by simpa [stackOn, CTree.isGhost] using h₂⟩

theorem clean_stackOn_leaf_ne_copy (k : ℕ) : ∀ (ps : StripStack) (inner : CForest),
    (stackOn ps (.leaf k)).clean ≠ .copy inner
  | [], inner => by simp [stackOn, CTree.clean]
  | (W, a, b) :: ps, inner => by
      simp only [stackOn, CTree.clean]
      split
      · exact clean_stackOn_leaf_ne_copy k ps inner
      · simp

/-- The marks and ghosts of a COPY vertex whose first child is a chain on a leaf. -/
theorem cleanTree_copy {A : CTree} (hA : A.stripMarks = A) (hg : A.gclean = A) (hng : A.isGhost = false)
    (Tr : CForest) :
    (CTree.copy (.cons A Tr)).stripMarks.gclean =
      .copy (.cons A ((Tr.substAt markOne (.copy .nil)).substAt markTwo (.copy .nil)).gclean) ∧
    (CTree.copy Tr).stripMarks.gclean = .copy ((Tr.substAt markOne (.copy .nil)).substAt markTwo (.copy .nil)).gclean := by
  have hA' : (A.substAt markOne (.copy .nil)).substAt markTwo (.copy .nil) = A := hA
  refine ⟨?_, rfl⟩
  simp only [CTree.stripMarks, CTree.substAt, CForest.substAt, CTree.gclean, CForest.gclean]
  rw [hA', hg, if_neg (by simpa using hng)]

/-- **The tree of the vertex of the deleted `P` after the merge** matches the record tree without the chain. -/
theorem matches_dropX {Kt : OpenKit} {sh sh' : Bool} {ws : WordProgram} {nm : Naming} {ρ : Option (ℕ × ℕ × Bool)}
    {W : Word} {a b : List ℕ} {ps : StripStack} {k : ℕ} (hk₁ : k ≠ markOne) (hk₂ : k ≠ markTwo) {Tr : CForest}
    {body Ar : RTree} {rest : RForest} {kN : ℕ}
    (hroot : MergeRootOK ws nm ρ W a b)
    (hbody : body = .equality (.cons Ar rest) ∨ body = Ar) (hAr : Ar.chainTo kN = true)
    (h : CTree.Matches Kt sh (CTree.strip W a b (.copy (.cons (stackOn ps (.leaf k)) Tr))).stripMarks.gclean
      ((wrapRoot ρ body).toCTree ws nm)) :
    CTree.Matches Kt sh' (CTree.strip W a b (.copy Tr)).stripMarks.gclean
      ((wrapRoot ρ (body.dropEq kN)).toCTree ws nm) := by
  set A := stackOn ps (.leaf k)
  obtain ⟨hg, hng⟩ := gclean_stackOn_leaf k ps
  obtain ⟨e₁, e₂⟩ := cleanTree_copy (stripMarks_stackOn_leaf_of_ne hk₁ hk₂ ps) hg hng Tr
  have hs₁ : (CTree.strip W a b (.copy (.cons A Tr))).stripMarks.gclean =
      .strip W a b (CTree.copy (.cons A Tr)).stripMarks.gclean := rfl
  have hs₂ : (CTree.strip W a b (.copy Tr)).stripMarks.gclean = .strip W a b (CTree.copy Tr).stripMarks.gclean := rfl
  rw [hs₁, e₁] at h
  rw [hs₂, e₂]
  have hA := clean_stackOn_leaf_ne_copy k ps
  refine matches_of_merged' ?_
  have hm := h.2
  cases ρ with
  | some x =>
      obtain ⟨hW, ha, hb, hne⟩ := hroot
      exact merged_dropEq_root hW ha hb hne hAr hbody hA hm
  | none =>
      obtain ⟨rfl, rfl, rfl⟩ := hroot
      simp only [CTree.clean, true_and, if_true] at hm ⊢
      exact merged_dropEq hAr hbody hA hm

/-- **The tree of the vertex of the deleted `Q` after the merge** matches the record tree without its corner. -/
theorem matches_dropY {Kt : OpenKit} {sh sh' : Bool} {ws : WordProgram} {nm : Naming} {k : ℕ} (hk₁ : k ≠ markOne)
    (hk₂ : k ≠ markTwo) {Ty : CForest} {body : RTree} {rest : RForest}
    (hbody : body = .equality (.cons (.corner k) rest) ∨ body = .corner k)
    (h : CTree.Matches Kt sh (CTree.copy (.cons (.leaf k) Ty)).stripMarks.gclean (body.toCTree ws nm)) :
    CTree.Matches Kt sh' (CTree.copy Ty).stripMarks.gclean ((body.dropEq k).toCTree ws nm) := by
  obtain ⟨hg, hng⟩ := gclean_stackOn_leaf k []
  obtain ⟨e₁, e₂⟩ := cleanTree_copy (stripMarks_stackOn_leaf_of_ne hk₁ hk₂ []) hg hng Ty
  simp only [stackOn] at e₁ e₂
  rw [e₁] at h
  rw [e₂]
  refine matches_of_merged' ?_
  have hAr : (RTree.corner k).chainTo k = true := by simp [RTree.chainTo]
  have hA : ∀ inner, (CTree.leaf k).clean ≠ .copy inner := fun inner => by simp [CTree.clean]
  exact merged_dropEq (A := .leaf k) hAr hbody hA h.2

theorem forall₂_mono_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (∀ x ∈ l, ∀ y ∈ m, R x y → S x y) → List.Forall₂ S l m
  | _, _, .nil, _ => .nil
  | _, _, .cons h r, H => .cons (H _ List.mem_cons_self _ List.mem_cons_self h)
      (forall₂_mono_mem r fun x hx y hy hxy => H x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)

/-- A permutation of the image of a list is the image of a permutation of the list. -/
theorem perm_lift {α β : Type} {f : β → α} {l : List β} {m : List α} (h : (l.map f).Perm m) :
    ∃ l' : List β, l'.Perm l ∧ l'.map f = m := by
  have F : List.Forall₂ (fun (a : α) (b : β) => f b = a) (l.map f) l := by
    clear h; induction l with
    | nil => exact .nil
    | cons x l ih => exact .cons rfl ih
  obtain ⟨m₁, f₁, p₁⟩ := SymPlGH.Decision.Even.Open.perm_forall₂ h.symm F
  refine ⟨m₁, p₁, ?_⟩
  clear p₁ F h
  induction f₁ with
  | nil => rfl
  | cons hab _ ih => simp only [List.map_cons, hab, ih]

theorem forall₂_of_map_eq_map {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l : List α} {l' : List β}, l.map f = l'.map g → List.Forall₂ (fun a b => f a = g b) l l'
  | [], [], _ => .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: l', h => by
      simp only [List.map_cons, List.cons.injEq] at h
      exact .cons h.1 (forall₂_of_map_eq_map h.2)

section Verts

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **The trees after the merge**: the cleaned records of the vertices after the merge, up to order, are those of the
record after the merge, at the roots renumbered by rank. -/
theorem merge_verts {st : OState D} {pl : MergePlan D} (inv : StateInv Kt letters decs PM st)
    (dat : MergeData st pl) (move : BigonAt st.S st.OuterP pl.d) {r : Record} {nm : Naming}
    {e : D ≃ Fin r.graph.count} {ρ : Option (ℕ × ℕ × Bool)}
    (hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0)
    (hR : ∀ x, (e (st.S.right x)).val = r.graph.right.getD (e x) 0)
    (hN : ∀ x, st.black x = true → st.cname x = r.graph.cornerNames.getD (e x) 0)
    {vs : List (VRec D)} (hvp : vs.Perm (st.verts.map cleanV))
    (hvf : List.Forall₂ (fun (v : VRec D) (w : ℕ × RTree) => (e v.root).val = w.1 ∧
      CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm)) vs r.vertexTrees)
    (hshape : MergeShape r nm (e pl.d).val ρ pl.W pl.a pl.b) {m : ℕ} (e' : (move.cut st.C).Dart ≃ Fin m)
    (he' : ∀ y, (e' y).val = rankBelow (ubKeep r.graph (e pl.d)) (e ((move.cut st.C).flag y))) :
    ∃ vs' : List (VRec (move.cut st.C).Dart), vs'.Perm ((st.mgNext Kt move).verts.map cleanV) ∧
      List.Forall₂ (fun (v : VRec (move.cut st.C).Dart) (w : ℕ × RTree) => (e' v.root).val = w.1 ∧
        CTree.Matches Kt ((st.mgNext Kt move).C.shore v.root) v.tree (w.2.toCTree r.program nm)) vs'
        (r.mgBase (e pl.d) ρ).vertexTrees := by
  set flag := (move.cut st.C).flag with hflag
  set toD : VRec (move.cut st.C).Dart → VRec D := fun v => ⟨flag v.root, v.ds.map flag, v.tree⟩ with htoD
  have hX : (st.mgNext Kt move).verts.map toD =
      ⟨st.mgKz pl, pl.dsX, .strip pl.W pl.a pl.b (.copy pl.Tr)⟩ :: ⟨st.mgKb pl, pl.dsY, .copy pl.Ty⟩ :: pl.restV :=
    dat.frameD_verts inv move (Kt := Kt)
  set i := (e pl.d).val with hi
  set ψ : VRec D → VRec D := fun u =>
    if u.root = pl.d then ⟨st.mgKz pl, pl.dsX, (CTree.strip pl.W pl.a pl.b (.copy pl.Tr)).stripMarks.gclean⟩
    else if u.root = facePerm st.S pl.d then ⟨st.mgKb pl, pl.dsY, (CTree.copy pl.Ty).stripMarks.gclean⟩ else u
    with hψ
  have hne : facePerm st.S pl.d ≠ pl.d := fun h =>
    dat.xy_apart inv (z := pl.d) List.mem_cons_self (by rw [h]; exact List.mem_cons_self)
  -- the images of the records
  have hroots : ∀ u ∈ pl.restV, u.root ≠ pl.d ∧ u.root ≠ facePerm st.S pl.d := fun u hu =>
    ⟨fun h => dat.rest_apart inv (z := u.root) (List.mem_append_left _ (by rw [h]; exact List.mem_cons_self))
        (List.mem_flatMap.mpr ⟨u, hu, by rw [h]; exact List.mem_cons_self⟩),
     fun h => dat.rest_apart inv (z := u.root) (List.mem_append_right _ (by rw [h]; exact List.mem_cons_self))
        (List.mem_flatMap.mpr ⟨u, hu, by rw [h]; exact List.mem_cons_self⟩)⟩
  have himg : (st.verts.map cleanV).map ψ = ((st.mgNext Kt move).verts.map cleanV).map toD := by
    have e₁ : ((st.mgNext Kt move).verts.map cleanV).map toD = ((st.mgNext Kt move).verts.map toD).map cleanV := by
      simp only [List.map_map]; rfl
    rw [e₁, hX, dat.verts]
    simp only [List.map_cons, List.map_map]
    refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, ?_⟩⟩
    · simp [hψ, cleanV, OState.mgX]
    · have hne' : st.S.left (st.S.right pl.d) ≠ pl.d := hne
      simp [hψ, cleanV, OState.mgY, hne']
    · refine List.map_congr_left fun u hu => ?_
      have h₂ : u.root ≠ st.S.left (st.S.right pl.d) := (hroots u hu).2
      simp [hψ, cleanV, (hroots u hu).1, h₂]
  obtain ⟨vs', hp', hmap⟩ := perm_lift (f := toD) (l := (st.mgNext Kt move).verts.map cleanV)
    (m := vs.map ψ) (by rw [← himg]; exact (hvp.map ψ).symm)
  refine ⟨vs', hp', ?_⟩
  have hF₁ : List.Forall₂ (fun v₃ v => toD v₃ = ψ v) vs' vs := forall₂_of_map_eq_map hmap
  have hvf' := forall₂_mono_mem hvf (S := fun (v : VRec D) (w : ℕ × RTree) => v ∈ st.verts.map cleanV ∧
      w ∈ r.vertexTrees ∧ (e v.root).val = w.1 ∧
      CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm))
    fun v hv w hw h => ⟨hvp.subset hv, hw, h⟩
  show List.Forall₂ _ vs' (r.vertexTrees.map _)
  rw [List.forall₂_map_right_iff]
  refine forall₂_comp (fun v₃ v w h₁ h₂ => ?_) hF₁ hvf'
  obtain ⟨hvm, hwm, hroot, hmat⟩ := h₂
  have hfl : flag v₃.root = (ψ v).root := by rw [← h₁]
  have htr : v₃.tree = (ψ v).tree := by rw [← h₁]
  have hsh : (st.mgNext Kt move).C.shore v₃.root = st.C.shore (flag v₃.root) := (move.cut st.C).shore _
  have hdi : ∀ x y : D, (e x).val = (e y).val → x = y := fun x y h => e.injective (Fin.ext h)
  have hkz : (e (st.mgKz pl)).val = r.graph.mgKz i := by
    show _ = r.graph.Linv (r.graph.Linv (e pl.d).val)
    rw [DartCode.Linv_enum e hL, DartCode.Linv_enum e hL]
    rfl
  have hkb : (e (st.mgKb pl)).val = r.graph.mgKb i := by
    show _ = r.graph.Linv (r.graph.R (e pl.d).val)
    have : r.graph.R (e pl.d).val = (e (st.S.right pl.d)).val := (hR pl.d).symm
    rw [this, DartCode.Linv_enum e hL]
    rfl
  have hFi : (e (facePerm st.S pl.d)).val = r.graph.F i := (DartCode.F_enum e hL hR pl.d).symm
  rw [dat.verts] at hvm
  simp only [List.map_cons, List.mem_cons, List.mem_map] at hvm
  rcases hvm with rfl | rfl | ⟨u, hu, rfl⟩
  · -- the vertex of the deleted `P`
    have hw1 : w.1 = i := by rw [← hroot]; rfl
    have hψv : ψ (cleanV (st.mgX pl)) =
        ⟨st.mgKz pl, pl.dsX, (CTree.strip pl.W pl.a pl.b (.copy pl.Tr)).stripMarks.gclean⟩ := by
      simp [hψ, cleanV, OState.mgX]
    rw [hψv] at hfl htr
    simp only [Record.mgVertex, hw1, if_true]
    refine ⟨by rw [he', hfl, hkz], ?_⟩
    obtain ⟨body, Ar, rest, hw2, hbody, hAr⟩ := hshape.treeX w hwm hw1
    rw [htr, hw2, dropAt_wrapRoot]
    rw [hw2] at hmat
    have hmat' : CTree.Matches Kt (st.C.shore pl.d) (CTree.strip pl.W pl.a pl.b
        (.copy (.cons (stackOn pl.ps (.leaf (st.cname (st.mgKz pl)))) pl.Tr))).stripMarks.gclean
        ((wrapRoot ρ body).toCTree r.program nm) := by
      rw [← stackOn_open]; exact hmat
    replace hmat := hmat'
    obtain ⟨hk₁, hk₂⟩ := inv.cname_mark _ (dat.black_kz inv)
    exact matches_dropX (ps := pl.ps) hk₁ hk₂ hshape.root hbody hAr hmat
  · -- the vertex of the deleted `Q`
    have hw1 : w.1 = r.graph.F i := by rw [← hroot, ← hFi]; rfl
    have hwi : w.1 ≠ i := by
      rw [hw1, ← hFi]
      exact fun h => hne (hdi _ _ h)
    have hne' : st.S.left (st.S.right pl.d) ≠ pl.d := hne
    have hψv : ψ (cleanV (st.mgY pl)) = ⟨st.mgKb pl, pl.dsY, (CTree.copy pl.Ty).stripMarks.gclean⟩ := by
      simp [hψ, cleanV, OState.mgY, hne']
    rw [hψv] at hfl htr
    have hFne : r.graph.F i ≠ i := hw1 ▸ hwi
    simp only [Record.mgVertex, hw1, hFne, ite_false, ite_true]
    refine ⟨by rw [he', hfl, hkb], ?_⟩
    obtain ⟨body, rest, hw2, hbody⟩ := hshape.treeY w hwm hw1
    have hN' : r.mgKbN i = st.cname (st.mgKb pl) := by
      show r.graph.cornerNames.getD (r.graph.mgKb i) 0 = _
      rw [← hkb, ← hN _ (dat.black_kb inv)]
    rw [hN'] at hbody
    rw [htr, hw2, hN']
    rw [hw2] at hmat
    obtain ⟨hk₁, hk₂⟩ := inv.cname_mark _ (dat.black_kb inv)
    exact matches_dropY hk₁ hk₂ hbody hmat
  · -- another vertex
    obtain ⟨h₁', h₂'⟩ := hroots u hu
    have h₂'' : u.root ≠ st.S.left (st.S.right pl.d) := h₂'
    have hψv : ψ (cleanV u) = cleanV u := by simp [hψ, cleanV, h₁', h₂'']
    rw [hψv] at hfl htr
    have hw1 : w.1 = (e u.root).val := hroot.symm
    have hwi : w.1 ≠ i := by rw [hw1]; exact fun h => h₁' (hdi _ _ h)
    have hwF : w.1 ≠ r.graph.F i := by rw [hw1, ← hFi]; exact fun h => h₂' (hdi _ _ h)
    simp only [Record.mgVertex, hwi, hwF, ite_false]
    refine ⟨by rw [he', hfl, hw1]; rfl, ?_⟩
    rw [hsh, hfl, htr]
    exact hmat

end Verts

end SymPlGH.Paper.Section14Record
