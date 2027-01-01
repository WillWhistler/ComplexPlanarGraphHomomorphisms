module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitKeys
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitState

/-!
# The unshaded bigon on records: a vertex tree after the visit (Theorem 14.10, `The diagram`)

A vertex tree of the record after the visit (`WBVisitKeys.vertexTree`) matches the state tree after the visit
(`OState.visTree`) when the old trees match, the strips put in place of the corner leaves of the state are those that
the crossings on the legs of the record stand for (`vertexTree_merged`), and the root crossing reads the sides of the
visit of the root corner; for the vertex of `φ d` the crossing of `Q` is dropped first (`vertexTree_merged_Q`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

mutual
/-- **Trees in place of leaves depend only on the trees given at the leaves.** -/
theorem CTree.substFn_congr {F G : ℕ → Option CTree} : ∀ t : CTree, (∀ j ∈ t.leaves, F j = G j) →
    CTree.substFn F t = CTree.substFn G t
  | .copy cs, h => by
    simp only [CTree.substFn]; rw [CForest.substFn_congr cs (by simpa [CTree.leaves] using h)]
  | .strip W a b c, h => by
    simp only [CTree.substFn]; rw [CTree.substFn_congr c (by simpa [CTree.leaves] using h)]
  | .decoder _ _, _ => rfl
  | .leaf j, h => by simp [CTree.substFn, h j (by simp [CTree.leaves])]

theorem CForest.substFn_congr {F G : ℕ → Option CTree} : ∀ cs : CForest, (∀ j ∈ cs.leaves, F j = G j) →
    CForest.substFn F cs = CForest.substFn G cs
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.substFn]
    rw [CTree.substFn_congr t (fun j hj => h j (by simp [CForest.leaves, hj])),
      CForest.substFn_congr rest (fun j hj => h j (by simp [CForest.leaves, hj]))]
end

/-- Leaf after leaf is all at once, for strips of visits on distinct leaves. -/
theorem substMany_eq_lookup (σ : List (ℕ × CTree)) (t : CTree) (hnd : (σ.map Prod.fst).Nodup)
    (hl : ∀ p ∈ σ, p.2.leaves = [p.1]) : t.substMany σ = CTree.substFn (lookupFn σ) t := by
  have := CTree.substMany_eq_substFn σ (fun _ => none) t hnd hl (fun _ _ => rfl) (fun _ _ h => by cases h)
  rw [CTree.substFn_of_none _ t (fun _ _ => rfl)] at this
  rw [this]; rfl

variable (r : Record) (V : WBVisitKeys)

/-- **A vertex tree of the record after the visit has the structure of the cleaned state tree after the visit**: the
old trees have it; the crossing `κQ` is not in the tree; the old keys keep their names; the strips put in the place of
the leaves of the state tree are those of the crossings on the legs; the root crossing exactly when the state visits
the root corner, with its sides. -/
theorem vertexTree_merged_drop {nm nm' : Naming} {w : ℕ × RTree} {T : CTree}
    (hold : CTree.Merged ((RTree.dropKey V.kQ w.2).toCTree r.program nm) T.clean)
    (hnm : ∀ κ ∈ (RTree.dropKey V.kQ w.2).keys, nm' κ = nm κ) (hW : r.program.word V.PQ ≠ [])
    (σ : List (ℕ × CTree)) (hnd : (σ.map Prod.fst).Nodup) (hl : ∀ p ∈ σ, p.2.leaves = [p.1])
    (hleaf : ∀ c ∈ T.leaves, lookupFn σ c = (V.leafKey r c).map fun κ => visitAt r.program nm' V.PQ κ c)
    (cv : Option (List ℕ × List ℕ)) (hcv : V.visited r w.1 = true ↔ cv.isSome = true)
    (hsides : ∀ xy, cv = some xy → xy.1 = names nm' (V.cornerKey w.1) nearSide 0 (r.program.word V.PQ).length ∧
      xy.2 = names nm' (V.cornerKey w.1) farSide 0 (r.program.word V.PQ).length) :
    CTree.Merged ((V.vertexTree r w).2.toCTree r.program nm')
      (rootVisit (r.program.word V.PQ) cv (T.substMany σ)).clean := by
  rw [substMany_eq_lookup σ T hnd hl, CTree.substFn_congr T hleaf]
  have key := visit_merged hold hnm hW (V.leafKey r) (if V.visited r w.1 then some (V.cornerKey w.1) else none) cv
    (fun κ h => by
      split at h
      · next hv =>
        cases h
        obtain ⟨xy, hxy⟩ := Option.isSome_iff_exists.mp (hcv.mp hv)
        exact ⟨xy, hxy, hsides xy hxy⟩
      · cases h)
    (by
      constructor
      · intro h
        split at h
        · cases h
        · next hv =>
          cases hc : cv with
          | none => rfl
          | some _ => exact absurd (hcv.mpr (by rw [hc]; rfl)) hv
      · intro h
        have hv : V.visited r w.1 = false := by
          cases hv' : V.visited r w.1
          · rfl
          · have := hcv.mp hv'; rw [h] at this; cases this
        simp [hv])
  unfold WBVisitKeys.vertexTree
  split
  · next hv => simpa [hv] using key
  · next hv => simpa [hv] using key

/-- **A vertex tree other than that of `φ d`**, without the crossing `κQ`. -/
theorem vertexTree_merged {nm nm' : Naming} {w : ℕ × RTree} {T : CTree}
    (hold : CTree.Merged (w.2.toCTree r.program nm) T.clean) (hκQ : V.kQ ∉ w.2.keys)
    (hnm : ∀ κ ∈ w.2.keys, nm' κ = nm κ) (hW : r.program.word V.PQ ≠ [])
    (σ : List (ℕ × CTree)) (hnd : (σ.map Prod.fst).Nodup) (hl : ∀ p ∈ σ, p.2.leaves = [p.1])
    (hleaf : ∀ c ∈ T.leaves, lookupFn σ c = (V.leafKey r c).map fun κ => visitAt r.program nm' V.PQ κ c)
    (cv : Option (List ℕ × List ℕ)) (hcv : V.visited r w.1 = true ↔ cv.isSome = true)
    (hsides : ∀ xy, cv = some xy → xy.1 = names nm' (V.cornerKey w.1) nearSide 0 (r.program.word V.PQ).length ∧
      xy.2 = names nm' (V.cornerKey w.1) farSide 0 (r.program.word V.PQ).length) :
    CTree.Merged ((V.vertexTree r w).2.toCTree r.program nm')
      (rootVisit (r.program.word V.PQ) cv (T.substMany σ)).clean := by
  have hd : RTree.dropKey V.kQ w.2 = w.2 := RTree.dropKey_of_not_mem _ _ hκQ
  exact vertexTree_merged_drop r V (by rw [hd]; exact hold) (by rw [hd]; exact hnm) hW σ hnd hl hleaf cv hcv hsides

/-- **The vertex tree of `φ d`**: the crossing `κQ` above the corner leaf `k` of the deleted `Q`, first child of the
tree, is dropped, and the state tree has the stack taken off that leaf. -/
theorem vertexTree_merged_Q {nm nm' : Naming} {w : ℕ × RTree} {k : ℕ} {rest : RForest} {ps : StripStack}
    {R : CForest} (hk : k ∉ (rest.toCForest r.program nm).leaves) (hκ : V.kQ ∉ rest.keys) (hR : k ∉ R.leaves)
    (ht : w.2 = .equality (.cons (.crossing V.kQ V.PQ false (.corner k)) rest) ∨
      (w.2 = .crossing V.kQ V.PQ false (.corner k) ∧ rest = .nil))
    (hold : CTree.Merged (w.2.toCTree r.program nm) (CTree.copy (.cons (stackOn ps (.leaf k)) R)).clean)
    (hnm : ∀ κ ∈ (RTree.dropKey V.kQ w.2).keys, nm' κ = nm κ) (hW : r.program.word V.PQ ≠ [])
    (σ : List (ℕ × CTree)) (hnd : (σ.map Prod.fst).Nodup) (hl : ∀ p ∈ σ, p.2.leaves = [p.1])
    (hleaf : ∀ c ∈ (CTree.copy (.cons (.leaf k) R)).leaves,
      lookupFn σ c = (V.leafKey r c).map fun κ => visitAt r.program nm' V.PQ κ c)
    (hcv : V.visited r w.1 = false) :
    CTree.Merged ((V.vertexTree r w).2.toCTree r.program nm')
      (rootVisit (r.program.word V.PQ) none ((CTree.copy (.cons (.leaf k) R)).substMany σ)).clean :=
  vertexTree_merged_drop r V (dropKey_merged hk hκ hR w.2 ht hold) hnm hW σ hnd hl hleaf none
    (by simp [hcv]) (fun _ h => by cases h)

/-! ## The keys of the crossings on the legs -/

/-- The first number below `n` with a property that holds at exactly one of them. -/
theorem find?_range_unique {p : ℕ → Bool} {n a : ℕ} (ha : a < n) (h : ∀ y < n, p y = true ↔ y = a) :
    (List.range n).find? p = some a := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨(h a ha).mpr rfl, a, by simpa using ha, by simp, fun j hj => ?_⟩
  simp only [List.getElem_range, Bool.not_eq_true']
  cases hp : p j
  · rfl
  · exact absurd ((h j (by omega)).mp hp) (by omega)

/-- **The key of the crossing on the leg of a corner leaf** of the state: the key of the visit of its corner when the
state visits it, none otherwise. -/
theorem leafKey_eq {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {t : OState Dt}
    {csd : Dt → Option (List ℕ × List ℕ)} (hvis : ∀ x, V.visited r (e x).val = true ↔ (csd x).isSome = true)
    (hblack : ∀ x, (csd x).isSome = true → t.black x = true)
    (hcn : ∀ x, t.black x = true → t.cname x = r.graph.cornerNames.getD (e x) 0)
    (hinj : ∀ x y, t.black x = true → t.black y = true → t.cname x = t.cname y → x = y)
    {x : Dt} (hx : t.black x = true) (hnr : WBVisitKeys.isRoot r (e x).val = false) :
    V.leafKey r (t.cname x) = (csd x).map fun _ => V.cornerKey (e x).val := by
  unfold WBVisitKeys.leafKey
  have key : ∀ y < r.graph.count, (V.visited r y && !WBVisitKeys.isRoot r y &&
      r.graph.cornerNames.getD y 0 == t.cname x) = true ↔ (y = (e x).val ∧ (csd x).isSome = true) := by
    intro y hy
    set y' := e.symm ⟨y, hy⟩ with hy'
    have hey : (e y').val = y := by simp [hy']
    constructor
    · intro hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp
      obtain ⟨⟨hv, -⟩, hn⟩ := hp
      rw [← hey] at hv hn
      have hv' := (hvis y').mp hv
      rw [← hcn y' (hblack y' hv')] at hn
      have := hinj y' x (hblack y' hv') hx hn
      subst this
      exact ⟨hey.symm, hv'⟩
    · rintro ⟨rfl, hc⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      exact ⟨⟨(hvis x).mpr hc, hnr⟩, (hcn x hx).symm⟩
  cases hc : csd x with
  | none =>
    simp only [Option.map_none, Option.map_eq_none_iff]
    rw [List.find?_eq_none]
    intro y hy hp
    have := (key y (List.mem_range.mp hy)).mp hp
    rw [hc] at this
    exact absurd this.2 (by simp)
  | some xy =>
    rw [find?_range_unique (e x).isLt (fun y hy => by rw [key y hy, hc]; simp)]
    rfl

/-- **The strip put in the place of a corner leaf by the state**: the strip of the visit of its corner, when the
other visited corners of the list have other names. -/
theorem lookup_leafVisits {Dt : Type} [Fintype Dt] [DecidableEq Dt] (t : OState Dt) (W : Word)
    (csd : Dt → Option (List ℕ × List ℕ)) : ∀ (ds : List Dt) (x : Dt),
    (∀ y ∈ ds, (csd y).isSome = true → t.cname y = t.cname x → y = x) →
    lookupFn (t.leafVisits W csd ds) (t.cname x) =
      if x ∈ ds then (csd x).map fun xy => visitStrip W xy.1 xy.2 (t.cname x) else none
  | [], x, _ => by simp [OState.leafVisits, lookupFn]
  | y :: ds, x, hu => by
    have ih := lookup_leafVisits t W csd ds x fun z hz => hu z (List.mem_cons_of_mem _ hz)
    unfold OState.leafVisits lookupFn at ih ⊢
    rw [List.filterMap_cons]
    cases hc : csd y with
    | none =>
      simp only [hc, Option.map_none]
      rw [ih]
      by_cases hxy : x = y
      · subst hxy; simp [hc]
      · simp [hxy, Ne.symm hxy]
    | some xy =>
      simp only [hc, Option.map_some]
      by_cases hn : t.cname y = t.cname x
      · have hyx := hu y List.mem_cons_self (by rw [hc]; rfl) hn
        subst hyx
        simp [List.lookup, hc]
      · have hb : (t.cname x == t.cname y) = false := by simpa using fun h => hn h.symm
        have hxy : x ≠ y := fun h => hn (by rw [h])
        simp only [List.lookup, hb]
        rw [ih]
        simp [hxy]

/-- **The strips put in the place of the leaves of a vertex tree are those of the crossings on the legs**, when the
leaves are the names of black corners of the vertex, none of them a root, the visited ones with distinct names, and
the new crossings name the sides of the visits. -/
theorem leaves_visited {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {t : OState Dt}
    {csd : Dt → Option (List ℕ × List ℕ)} {nm' : Naming} {ds : List Dt} {T : CTree}
    (hvis : ∀ x, V.visited r (e x).val = true ↔ (csd x).isSome = true)
    (hblack : ∀ x, (csd x).isSome = true → t.black x = true)
    (hcn : ∀ x, t.black x = true → t.cname x = r.graph.cornerNames.getD (e x) 0)
    (hinj : ∀ x y, t.black x = true → t.black y = true → t.cname x = t.cname y → x = y)
    (hT : ∀ c ∈ T.leaves, ∃ x ∈ ds, t.black x = true ∧ t.cname x = c)
    (hnr : ∀ x ∈ ds, WBVisitKeys.isRoot r (e x).val = false)
    (hnames : ∀ x xy, csd x = some xy → WBVisitKeys.isRoot r (e x).val = false →
      names nm' (V.cornerKey (e x).val) farSide 0 (r.program.word V.PQ).length = xy.1 ∧
      names nm' (V.cornerKey (e x).val) nearSide 0 (r.program.word V.PQ).length = xy.2) :
    ∀ c ∈ T.leaves, lookupFn (t.leafVisits (r.program.word V.PQ) csd ds) c =
      (V.leafKey r c).map fun κ => visitAt r.program nm' V.PQ κ c := by
  intro c hc
  obtain ⟨x, hx, hbx, rfl⟩ := hT c hc
  rw [lookup_leafVisits t _ csd ds x (fun y _ hy hn => hinj y x (hblack y hy) hbx hn), if_pos hx,
    leafKey_eq r V hvis hblack hcn hinj hbx (hnr x hx)]
  cases hcx : csd x with
  | none => rfl
  | some xy =>
    obtain ⟨h₁, h₂⟩ := hnames x xy hcx (hnr x hx)
    simp only [Option.map_some, visitAt, h₁, h₂]

/-! ## The vertex trees after the visit -/

/-- A relation `Forall₂` holds with the members of the second list. -/
theorem forall₂_tag_mem_right_visit {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → List.Forall₂ (fun a b => R a b ∧ b ∈ m) l m
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons ⟨h, List.mem_cons_self⟩
      (forall₂_imp_mem (forall₂_tag_mem_right_visit t) fun _ _ _ hab => ⟨hab.1, List.mem_cons_of_mem _ hab.2⟩)

/-- **The vertex records after the visit match the vertex trees of the record after the visit**: the old records,
the record of the vertex of `q` with its tree `T₀` in place, each visited, are a permutation of the new ones, and
each matches its record tree when the old one matched. -/
theorem verts_after {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {Kt : OpenKit}
    {nm nm' : Naming} {shore : Dt → Bool} {old new : List (VRec Dt)} {pre post : List (VRec Dt)} {X X₀ : VRec Dt}
    (visitV : VRec Dt → VRec Dt) (hroot : ∀ v, (visitV v).root = v.root) (hX : X₀.root = X.root)
    (hold : old = pre ++ X :: post) (hnew : new.Perm ((pre ++ X₀ :: post).map visitV))
    (hroots : (old.map VRec.root).Nodup)
    (hV : ∃ vs : List (VRec Dt), vs.Perm old ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (shore v.root) v.tree (w.2.toCTree r.program nm)) vs r.vertexTrees)
    (hmatch : ∀ v ∈ old, ∀ w ∈ r.vertexTrees, (e v.root).val = w.1 →
      CTree.Matches Kt (shore v.root) v.tree (w.2.toCTree r.program nm) →
      CTree.Matches Kt (shore v.root) (if v.root = X.root then visitV X₀ else visitV v).tree
        ((V.vertexTree r w).2.toCTree r.program nm')) :
    ∃ vs : List (VRec Dt), vs.Perm new ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (shore v.root) v.tree (w.2.toCTree r.program nm'))
        vs (r.vertexTrees.map (V.vertexTree r)) := by
  obtain ⟨vs, hvp, hvf⟩ := hV
  set h : VRec Dt → VRec Dt := fun v => if v.root = X.root then visitV X₀ else visitV v with hh
  have hmap : old.map h = (pre ++ X₀ :: post).map visitV := by
    rw [hold] at hroots ⊢
    have hn := hroots
    simp only [List.map_append, List.map_cons] at hn
    have hpre : ∀ v ∈ pre, v.root ≠ X.root := fun v hv e' =>
      (List.nodup_append.mp hn).2.2 v.root (List.mem_map_of_mem hv) X.root List.mem_cons_self e'
    have hpost : ∀ v ∈ post, v.root ≠ X.root := fun v hv e' =>
      (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1 (e' ▸ List.mem_map_of_mem hv)
    simp only [List.map_append, List.map_cons, hh, if_pos rfl]
    congr 1
    · exact List.map_congr_left fun v hv => if_neg (hpre v hv)
    · congr 1
      exact List.map_congr_left fun v hv => if_neg (hpost v hv)
  refine ⟨vs.map h, ((hvp.map h).trans (by rw [hmap])).trans hnew.symm, ?_⟩
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine forall₂_imp_mem (forall₂_tag_mem_right_visit hvf) fun v hv w hw => ?_
  have hvo : v ∈ old := hvp.subset hv
  have hroot' : (h v).root = v.root := by
    simp only [hh]; split
    · next e' => rw [hroot, hX, e']
    · exact hroot v
  refine ⟨by rw [hroot']; exact hw.1.1, ?_⟩
  rw [hroot']
  exact hmatch v hvo w hw.2 hw.1.1 hw.1.2

end SymPlGH.Paper.Section14Record
