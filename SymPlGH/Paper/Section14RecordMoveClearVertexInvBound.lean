module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvStage

/-!
# The expression nodes of the clearing of a vertex (proof of Lemma 14.23, `Boxes`)

The clearing writes two expression nodes for each cup it places (`clearVertex_cups`). Each sector of the cleared tree
is read at most once, and its cups are those of its gaps; so all the cups are at most the gaps between the chains,
one fewer than the chains, which are the leaves of the tree of the vertex (`Record.clearVertex_exprNodes`): at most
`2λ` new expression nodes for `λ` tree leaves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped List

/-- A gap with a node. -/
def CAtom.isGapSome : CAtom → Bool
  | .gapM (some _) => true
  | _ => false

/-- The gaps with a node among atoms. -/
def gapCount (A : List CAtom) : ℕ := (A.filter CAtom.isGapSome).length

theorem gapCount_append (A B : List CAtom) : gapCount (A ++ B) = gapCount A + gapCount B := by
  simp [gapCount, List.filter_append]

theorem length_atomCups (ws : WordProgram) : ∀ (A : List CAtom) (n : ℕ), (atomCups ws A n).length = gapCount A
  | [], _ => rfl
  | .gapM (some P) :: A, n => by simp [atomCups, gapCount, List.filter_cons, CAtom.isGapSome, length_atomCups ws A]
  | .gapM none :: A, n => by simp [atomCups, gapCount, List.filter_cons, CAtom.isGapSome, length_atomCups ws A]
  | .old _ _ :: A, n => by simp [atomCups, gapCount, List.filter_cons, CAtom.isGapSome, length_atomCups ws A]
  | .cupA _ :: A, n => by simp [atomCups, gapCount, List.filter_cons, CAtom.isGapSome, length_atomCups ws A]
  | .cupB _ :: A, n => by simp [atomCups, gapCount, List.filter_cons, CAtom.isGapSome, length_atomCups ws A]
  | .corner _ :: A, n => by simp [atomCups, gapCount, List.filter_cons, CAtom.isGapSome, length_atomCups ws A]

theorem gapCount_olds (g : RItem → Bool) (L : List RItem) : gapCount (L.map fun it => CAtom.old it (g it)) = 0 := by
  induction L with
  | nil => rfl
  | cons it L ih => simpa [gapCount, List.filter_cons, CAtom.isGapSome] using ih

/-- The gaps with a node among tokens. -/
def CTok.isGapSome : CTok → Bool
  | .gap (some _) => true
  | _ => false

theorem TA.gapCount {ws : WordProgram} : ∀ {T : List CTok} {A : List CAtom}, TA ws T A →
    Section14Record.gapCount A = (T.filter CTok.isGapSome).length
  | _, _, .nil => rfl
  | _, _, .item it ch T A _ hl h => by
    have : Section14Record.gapCount ch = 0 := by
      unfold Section14Record.gapCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro a ha
      have := hl a ha
      cases a <;> simp_all [CAtom.IsLetter, CAtom.isGapSome]
    rw [gapCount_append, this, h.gapCount]
    simp [List.filter_cons, CTok.isGapSome]
  | _, _, .corner c T A h => by
    rw [show Section14Record.gapCount (.corner c :: A) = Section14Record.gapCount A by
      simp [Section14Record.gapCount, List.filter_cons, CAtom.isGapSome], h.gapCount]
    simp [List.filter_cons, CTok.isGapSome]
  | _, _, .gap g T A h => by
    cases g with
    | none =>
      rw [show Section14Record.gapCount (.gapM none :: A) = Section14Record.gapCount A by
        simp [Section14Record.gapCount, List.filter_cons, CAtom.isGapSome], h.gapCount]
      simp [List.filter_cons, CTok.isGapSome]
    | some P =>
      rw [show Section14Record.gapCount (.gapM (some P) :: A) = Section14Record.gapCount A + 1 by
        simp [Section14Record.gapCount, List.filter_cons, CAtom.isGapSome], h.gapCount]
      simp [List.filter_cons, CTok.isGapSome]

theorem toks_gapSome (c : RTree) : c.toks.filter CTok.isGapSome = [] := by
  rw [List.filter_eq_nil_iff]
  intro t ht
  cases t with
  | gap g => exact absurd ht (toks_no_gap c g)
  | _ => simp [CTok.isGapSome]

theorem chainToks_gapSome : ∀ (ch : List RTree) (gp : List (Option ℕ)),
    ((chainToks ch gp).filter CTok.isGapSome).length ≤ gp.length
  | [], _ => by simp [chainToks]
  | [c], _ => by simp [chainToks, toks_gapSome]
  | c :: c' :: cs, g :: gs => by
    simp only [chainToks, List.filter_append, toks_gapSome, List.nil_append, List.filter_cons, List.length_cons]
    have := chainToks_gapSome (c' :: cs) gs
    split <;> simp <;> omega
  | c :: c' :: cs, [] => by
    simp only [chainToks, List.filter_append, toks_gapSome, List.nil_append]
    exact chainToks_gapSome (c' :: cs) []

theorem gapCount_sectors : ∀ A : List CAtom, ((splitAC A).map gapCount).sum = gapCount A
  | [] => rfl
  | .corner c :: A => by
    simp only [splitAC, List.map_cons, List.sum_cons]
    rw [gapCount_sectors A]
    simp [gapCount, List.filter_cons, CAtom.isGapSome]
  | a :: A => by
    by_cases ha : a.isCorner = true
    · cases a <;> simp [CAtom.isCorner] at ha
      simp only [splitAC, List.map_cons, List.sum_cons]
      rw [gapCount_sectors A]
      simp [gapCount, List.filter_cons, CAtom.isGapSome]
    · rw [splitAC_cons (by simpa using ha)]
      obtain ⟨s, ss, e⟩ := splitAC_eq_cons A
      have ih := gapCount_sectors A
      rw [e] at ih ⊢
      simp only [List.headD_cons, List.tail_cons, List.map_cons, List.sum_cons] at ih ⊢
      rw [show gapCount (a :: s) = gapCount [a] + gapCount s from gapCount_append [a] s,
        show gapCount (a :: A) = gapCount [a] + gapCount A from gapCount_append [a] A, ← ih]
      omega

mutual
theorem RTree.bare_length : ∀ (t : RTree) (acc : Option ℕ) (s : BState),
    (t.bare acc s).1.length = t.leaves + t.emptyEqs
  | .equality .nil, none, _ => rfl
  | .equality .nil, some _, _ => rfl
  | .equality (.cons t rest), acc, s => by
    rw [RTree.bare_equality_cons, RForest.bare_length]; rfl
  | .crossing _ p inv c, acc, s => by
    rw [RTree.bare_crossing, RTree.bare_length]; rfl
  | .readout _ _ _ _, none, _ => rfl
  | .readout _ _ _ _, some _, _ => rfl
  | .corner _, none, _ => rfl
  | .corner _, some _, _ => rfl

theorem RForest.bare_length : ∀ (cs : RForest) (acc : Option ℕ) (s : BState),
    (cs.bare acc s).1.length = cs.leaves + cs.emptyEqs
  | .nil, _, _ => rfl
  | .cons t rest, acc, s => by
    rw [RForest.bare_cons, List.length_append, RTree.bare_length, RForest.bare_length]
    simp only [RForest.leaves, RForest.emptyEqs]
    omega
end

theorem sum_sublist_le {α : Type} (c : α → ℕ) : ∀ {J K : List α}, J <+ K → (J.map c).sum ≤ (K.map c).sum
  | _, _, .slnil => le_rfl
  | _, _, .cons a h => by simp only [List.map_cons, List.sum_cons]; have := sum_sublist_le c h; omega
  | _, _, .cons₂ a h => by simp only [List.map_cons, List.sum_cons]; have := sum_sublist_le c h; omega

theorem sum_option_eq {α : Type} (g : α → Option ℕ) (c : ℕ → ℕ) : ∀ l : List α,
    (l.map fun a => match g a with | some j => c j | none => 0).sum = ((l.filterMap g).map c).sum
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons, List.filterMap_cons, sum_option_eq g c l]
    cases g a <;> simp

theorem le_sum_of_mem' {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h; simp; omega

section Bound

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {x : ℕ}

/-- **The clearing of a vertex writes at most two expression nodes for each tree leaf.** -/
theorem Record.clearVertex_exprNodes (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f) (hS : StageInv K letters r)
    (hF : r.FormsSound K Kt) (hs : ClearSpot r x) :
    (r.clearVertex x).exprNodes ≤ r.exprNodes + 2 * r.treeLeaves := by
  have hd := Record.clearData_eq hs.hub_lt
  obtain ⟨m, hm, hx⟩ := hs.x_at
  -- the gaps against the leaves
  have hgl : ((r.cvTree x).bareGaps none r.cvState).length ≤ (r.hubTree x).leaves := by
    have h₁ := RTree.bareGaps_length (r.cvTree x) none r.cvState
    have h₂ := RTree.bare_length (r.cvTree x) none r.cvState
    have hc := rerootAt_counts r.graph r.freshKey x (r.hubRoot x) (r.hubTree x)
    have h₃ : (r.cvTree x).leaves = (r.hubTree x).leaves := by
      unfold Record.cvTree; rw [RTree.leaves_eq, RTree.leaves_eq, hc.2.2.1, hc.2.1]
    have h₄ : (r.cvTree x).emptyEqs = (r.hubTree x).emptyEqs := hc.2.2.2
    rcases hs.hubNormal with hn | hn
    · have := hn.emptyEqs; omega
    · rw [hn] at h₃ h₄
      simp [RTree.leaves, RForest.leaves, RTree.emptyEqs] at h₃ h₄
      omega
  have htl : (r.hubTree x).leaves ≤ r.treeLeaves :=
    le_sum_of_mem' (List.mem_map_of_mem (hubTree_mem hs))
  obtain ⟨hl₁, hl₂⟩ := hub_secs_length hs hS hd hm hx
  have hTA := hub_TA hs hS hd
  obtain ⟨-, -, -, -, -, ⟨new, e, l⟩, -⟩ := clearVertex_cups hK hdim PL M hs hS hF hd
  set ch := ((r.cvTree x).bare none r.cvState).1
  set gp := (r.cvTree x).bareGaps none r.cvState
  set ws := ((r.cvTree x).bare none r.cvState).2.1
  set secs := splitCorners (chainToks ch gp)
  set A := (r.cvTree x).midA none r.cvState
  set g : ℕ → Option ℕ := fun a' => r.graph.sectorOf x secs.length (r.graph.R a')
  set c : ℕ → ℕ := fun j => gapCount ((splitAC A).getD j [])
  set D := r.faces.flatMap fun f => (faceSlots f).map fun q => q.1.2
  -- the cups of a face
  have hface : ∀ i (hi : i < r.faces.length), (r.clearCupsOf ws x secs i).length =
      (((faceSlots (r.faces[i]'hi)).map fun q => q.1.2).map fun a => match g a with | some j => c j | none => 0).sum := by
    intro i hi
    have hcl : r.clearCupsOf ws x secs i = clearFaceCups r ws x secs r.faces[i] := by
      simp [Record.clearCupsOf, List.getElem?_eq_getElem hi]
    obtain ⟨-, -, -, -, a₅⟩ := face_atoms hs hS hd (r'' := r.clearBase x ch gp ws) rfl rfl hm hx
      (List.getElem_mem hi) 0
    rw [hcl, ← a₅, length_atomCups]
    unfold Record.faceAtoms
    rw [List.map_map]
    generalize (faceSlots r.faces[i]) = L
    have key : ∀ L : List ((ℕ × ℕ) × List RItem),
        gapCount (L.flatMap (r.slotAtoms x secs (splitAC A))) =
          (L.map ((fun a => match g a with | some j => c j | none => 0) ∘ fun q => q.1.2)).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons q L ih =>
        rw [List.flatMap_cons, gapCount_append, ih, List.map_cons, List.sum_cons]
        congr 1
        unfold Record.slotAtoms
        simp only [Function.comp_apply, g]
        cases hq : r.graph.sectorOf x secs.length (r.graph.R q.1.2) with
        | none => exact gapCount_olds _ _
        | some j => rw [gapCount_append, gapCount_olds]; simp [c]
    rw [key, List.map_reverse, List.sum_reverse]
  -- each sector read at most once
  have hDnd : D.Nodup := by
    have hp : D ~ r.faces.flatMap Prod.fst :=
      flatMap_perm_congr _ fun f hf => by
        rw [faceSlots_prev (hS.facesNodup.2.2 f hf)]; exact List.rotate_perm _ _
    exact hp.nodup_iff.mpr hS.facesNodup.1
  have hDlt : ∀ a ∈ D, a < r.graph.count := by
    intro a ha
    obtain ⟨f, hf, ha⟩ := List.mem_flatMap.mp ha
    rw [faceSlots_prev (hS.facesNodup.2.2 f hf)] at ha
    exact hS.facesNodup.2.1 f hf a ((List.rotate_perm _ _).subset ha)
  have hJ : (D.filterMap g).Nodup := nodup_filterMap_inj hDnd fun a ha a' ha' j h₁ h₂ => by
    have hR := (sectorOf_some h₁).2.symm.trans (sectorOf_some h₂).2
    have := congrArg r.graph.R hR
    rwa [(hs.R_inv a (hDlt a ha)).2, (hs.R_inv a' (hDlt a' ha')).2] at this
  have hsub : D.filterMap g ⊆ List.range secs.length := fun j hj => by
    obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp hj
    exact List.mem_range.mpr (sectorOf_some ha).1
  obtain ⟨J', hJ', hJs⟩ := hJ.subperm hsub
  have hsum : ((List.range r.faces.length).map fun i => (r.clearCupsOf ws x secs i).length).sum =
      ((D.filterMap g).map c).sum := by
    rw [← sum_option_eq g c D]
    have : (List.range r.faces.length).map (fun i => (r.clearCupsOf ws x secs i).length) =
        r.faces.map fun f => (((faceSlots f).map fun q => q.1.2).map fun a => match g a with
          | some j => c j | none => 0).sum := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      rw [List.getElem_map, List.getElem_range, List.getElem_map]
      exact hface i (by simpa using h₁)
    rw [this]
    simp only [D, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun f _ => ?_
    simp [Function.comp_def]
  have hle₁ : ((D.filterMap g).map c).sum ≤ ((List.range secs.length).map c).sum := by
    rw [← (hJ'.map c).sum_eq]; exact sum_sublist_le c hJs
  have hle₂ : ((List.range secs.length).map c).sum = gapCount A := by
    rw [← gapCount_sectors A]
    congr 1
    refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_map]; omega) fun j h₁ h₂ => ?_
    rw [List.getElem_map, List.getElem_range, List.getElem_map]
    rw [List.length_map, List.length_range] at h₁
    simp only [c]
    rw [List.getD_eq_getElem _ _ (by omega)]
  have hle₃ : gapCount A ≤ gp.length := by
    rw [hTA.gapCount]; exact chainToks_gapSome ch gp
  unfold Record.exprNodes
  rw [e, List.length_append, l, hsum]
  omega

end Bound

end SymPlGH.Paper.Section14Record
