module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvItems
public import SymPlGH.Paper.Section14RecordMoveClearVertexHub
public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreMatch

/-!
# The place of the clearing of a vertex, read from the state (proof of Theorem 14.10, `Clearing`; Lemma 14.23)

For a record that describes an unmarked open state, at a black corner `x` of a vertex of the state, the place of the
clearing (`ClearSpot`) holds once the tree of the vertex is in normal form (`clearSpot_of_denotesE`): the vertex
record found at `x` is that of the vertex of `x` in the state; the rotation `L⁻¹` runs round it from its root through
its darts, which alternate black and white; the contour of its tree, cut at its corner leaves, is the list of the
contents of its white corners; the entries of the faces read these contents after the fringes, and the items of the
entries are determined by their legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-! ## Alternating darts -/

/-- The entries at the odd places of a list (the black corners of alternating darts). -/
def odds {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | _ :: b :: rest => b :: odds rest

theorem odds_getElem? {α : Type} : ∀ (l : List α) (j : ℕ), (odds l)[j]? = l[2 * j + 1]?
  | [], j => by simp [odds]
  | [a], j => by simp [odds]
  | a :: b :: rest, 0 => by simp [odds]
  | a :: b :: rest, j + 1 => by
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring]
    simp only [odds, List.getElem?_cons_succ]
    exact odds_getElem? rest j

omit [Fintype Dt] [DecidableEq Dt] in
/-- Alternating darts, white first and last, are one fewer than twice their white ones. -/
theorem altDarts_length {black : Dt → Bool} : ∀ {l : List Dt}, AltDarts black l → l.length + 1 = 2 * (evens l).length
  | [], h => absurd h id
  | [_], _ => by simp [evens]
  | _ :: _ :: rest, h => by
    have := altDarts_length h.2.2
    simp only [evens, List.length_cons]
    omega

omit [Fintype Dt] [DecidableEq Dt] in
/-- **The leaves of alternating corners** are the leaves of the black ones, in order. -/
theorem altDarts_rights {black : Dt → Bool} {ci : Dt → List Decision.Even.Open.Item} {cn : Dt → ℕ}
    (hb : ∀ y, black y = true → ci y = [Sum.inr (cn y)]) (hw : ∀ y, black y = false → ∀ z ∈ ci y, ∃ n, z = Sum.inl n) :
    ∀ {l : List Dt}, AltDarts black l → (l.map ci).flatten.filterMap Sum.getRight? = (odds l).map cn
  | [], h => absurd h id
  | [w], h => by
    have hw' := hw w h
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, odds]
    rw [List.filterMap_eq_nil_iff]
    intro z hz
    obtain ⟨n, rfl⟩ := hw' z hz
    rfl
  | w :: b :: rest, h => by
    obtain ⟨h₁, h₂, h₃⟩ := h
    have ih := altDarts_rights hb hw h₃
    have hw' := hw w h₁
    have e₀ : (ci w).filterMap Sum.getRight? = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro z hz
      obtain ⟨n, rfl⟩ := hw' z hz
      rfl
    simp only [List.map_cons, List.flatten_cons, List.filterMap_append, e₀, hb b h₂, odds, ih]
    rfl

/-- The darts of a vertex from a black root alternate in colour along `L⁻¹`. -/
theorem black_pow_leftInv {S : OState Dt} {ρ : Dt} (hρ : S.black ρ = true) :
    ∀ k : ℕ, S.black ((S.S.left⁻¹ ^ k) ρ) = decide (k % 2 = 0)
  | 0 => by simpa using hρ
  | k + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, OState.black_leftInv, black_pow_leftInv hρ k]
    rcases Nat.mod_two_eq_zero_or_one k with h₀ | h₀
    · rw [h₀, show (k + 1) % 2 = 1 by omega]; rfl
    · rw [h₀, show (k + 1) % 2 = 0 by omega]; rfl

omit [Fintype Dt] in
/-- Every entry of a nonempty list is the second of a pair of its slots. -/
theorem mem_slot_snd {D : List Dt} {d : Dt} (hd : d ∈ D) : ∃ a, (a, d) ∈ D.zip (D.rotate (D.length - 1)) := by
  have hm : d ∈ (D.zip (D.rotate (D.length - 1))).map Prod.snd := by
    rw [List.map_snd_zip (by simp)]
    exact List.mem_rotate.mpr hd
  obtain ⟨⟨a, d'⟩, h, rfl⟩ := List.mem_map.mp hm
  exact ⟨a, h⟩

omit [Fintype Dt] [DecidableEq Dt] in
theorem mem_zip_fst {β γ : Type} {A : List β} {B : List γ} (hl : A.length ≤ B.length) {a : β} (ha : a ∈ A) :
    ∃ b, (a, b) ∈ A.zip B := by
  have hm : a ∈ (A.zip B).map Prod.fst := by rw [List.map_fst_zip hl]; exact ha
  obtain ⟨⟨a', b⟩, h, rfl⟩ := List.mem_map.mp hm
  exact ⟨b, h⟩

/-! ## The items of entries are determined by their legs -/

theorem eq_of_flatMap_nodup_spot {α β : Type} (g : α → List β) :
    ∀ {U : List α}, (U.flatMap g).Nodup → ∀ {x y : α}, x ∈ U → y ∈ U → ∀ {a : β}, a ∈ g x → a ∈ g y → x = y
  | [], _, _, _, hx, _, _, _, _ => absurd hx List.not_mem_nil
  | u :: U, hnd, x, y, hx, hy, a, hax, hay => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd rfl (hnd.2.2 a hax a (List.mem_flatMap.mpr ⟨y, hy', hay⟩))
    · exact absurd rfl (hnd.2.2 a hay a (List.mem_flatMap.mpr ⟨x, hx', hax⟩))
    · exact eq_of_flatMap_nodup_spot g hnd.2.1 hx' hy' hax hay

/-- **Lists of items of a pool with distinct nonempty legs are determined by their legs.** -/
theorem items_eq_of_readingLegs_spot (ws : WordProgram) (nm : Naming) {U : List RItem}
    (hnd : (readingLegs ws nm U).Nodup) (hne : ∀ it ∈ U, it.legs ws nm ≠ []) :
    ∀ l₁ l₂ : List RItem, (∀ x ∈ l₁, x ∈ U) → (∀ x ∈ l₂, x ∈ U) →
      readingLegs ws nm l₁ = readingLegs ws nm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: l₂, _, h₂, h => by
    have := hne b (h₂ b List.mem_cons_self)
    simp only [readingLegs, List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 this
  | a :: l₁, [], h₁, _, h => by
    have := hne a (h₁ a List.mem_cons_self)
    simp only [readingLegs, List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 this
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    have ha := h₁ a List.mem_cons_self
    have hb := h₂ b List.mem_cons_self
    simp only [readingLegs, List.flatMap_cons] at h
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (hne a ha)
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (hne b hb)
    have hxy : x = y := by
      rw [hx, hy] at h
      exact (List.cons.inj h).1
    have hab : a = b := eq_of_flatMap_nodup_spot (RItem.legs ws nm) hnd ha hb (a := x) (by rw [hx]; simp)
      (by rw [hy, hxy]; simp)
    subst hab
    have ih := items_eq_of_readingLegs_spot ws nm hnd hne l₁ l₂ (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
      (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) (List.append_cancel_left h)
    rw [ih]

/-! ## The faces of the record -/

section Faces

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {S : OState Dt}

/-- **Every face of the record is a face of the state**: matched, a cycle of the face walk, unshaded. -/
theorem face_matched_spot (hD : DenotesE Kt K r nm e S) (hu : UInv Kt letters decs PM S)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    ∃ (dsf : List Dt) (R : List ℕ → ℂ) (rd : List Decision.Even.Open.Item),
      FaceMatch K r nm e S.frame.dc.entry S.ltr f dsf R rd ∧ IsCycleList (SymPlGH.Decision.Even.Open.facePerm S.S) dsf ∧
        ∀ d ∈ dsf, S.C.faceColour d = false := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp₀, hfo⟩, ws, hwp, hwf⟩, -⟩ := hD
  have key : ∀ g ∈ inner, ∃ w ∈ ws, FaceMatch K r nm e S.frame.dc.entry S.ltr g w.ds w.R
      (S.frame.dc.reading w.ds) := by
    clear hwp hfo hp₀ hfaces hf
    induction hwf with
    | nil => intro g hg; exact absurd hg List.not_mem_nil
    | @cons f₀ w₀ fs ws₀ h₁ _ ih =>
      intro g hg
      rcases List.mem_cons.mp hg with rfl | h
      · exact ⟨w₀, List.mem_cons_self, h₁⟩
      · obtain ⟨w', hw', hgw⟩ := ih g h
        exact ⟨w', List.mem_cons_of_mem _ hw', hgw⟩
  rw [hfaces] at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · have hL : ds₀ ∈ facePieces S.pieces := by rw [hp₀]; simp [facePieces]
    exact ⟨_, _, _, hfo, hu.records.outerCycle ds₀ hL⟩
  · obtain ⟨w, hw, hfw⟩ := key f hf
    have hw' : w ∈ S.whites := hwp.subset hw
    exact ⟨_, _, _, hfw, hu.records.whiteCycle w.ds (List.mem_map_of_mem hw')⟩

/-- **Every unshaded dart lies in a face of the record.** -/
theorem face_of_dart_spot (hD : DenotesE Kt K r nm e S) (hu : UInv Kt letters decs PM S) {x : Dt}
    (hx : S.C.faceColour x = false) : ∃ f ∈ r.faces, (e x).val ∈ f.1 := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp₀, hfo⟩, ws, hwp, hwf⟩, -⟩ := hD
  have hcov := hu.records.face_cover x
  rw [List.flatten_append, List.flatten_append, List.mem_append, List.mem_append] at hcov
  rcases hcov with (hb | hw) | ho
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hb
    have := (hu.records.blackCycle L hL).2 x hxL
    rw [hx] at this; exact absurd this (by decide)
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hw
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hL
    have hw'' : w ∈ ws := hwp.symm.subset hw'
    obtain ⟨f, hf, hfw⟩ : ∃ f ∈ inner, FaceMatch K r nm e S.frame.dc.entry S.ltr f w.ds w.R
        (S.frame.dc.reading w.ds) := by
      clear hwp hfo hp₀ hfaces
      induction hwf with
      | nil => exact absurd hw'' List.not_mem_nil
      | @cons f w₀ fs ws₀ h₁ _ ih =>
          rcases List.mem_cons.mp hw'' with rfl | h
          · exact ⟨f, List.mem_cons_self, h₁⟩
          · obtain ⟨g, hg, hgw⟩ := ih h
            exact ⟨g, List.mem_cons_of_mem _ hg, hgw⟩
    refine ⟨f, by rw [hfaces]; exact List.mem_cons_of_mem _ hf, ?_⟩
    obtain ⟨-, j, -, hj, -⟩ := hfw
    rw [hj, List.mem_rotate, mem_dartsOf] at hxL
    exact hxL
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp ho
    rw [hp₀] at hL
    simp only [facePieces, List.mem_singleton] at hL
    subst hL
    refine ⟨outer, by rw [hfaces]; exact List.mem_cons_self, ?_⟩
    obtain ⟨-, j, -, hj, -⟩ := hfo
    rw [hj, List.mem_rotate, mem_dartsOf] at hxL
    exact hxL

end Faces

/-! ## The place of the clearing -/

section Spot

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {S : OState Dt}

/-- **The place of the clearing of a vertex, read from the state** (proof of Theorem 14.10, `Clearing`; proof of
Lemma 14.23): for a record describing an unmarked open state, at a black corner `x` of a vertex of the state whose
tree in the record is in normal form or dead, the clearing of the vertex of `x` has its place. -/
theorem clearSpot_of_denotesE (hu : UInv Kt letters decs PM S) (hD : DenotesE Kt K r nm e S)
    (hI : StageInv K letters r) {v : VRec Dt} (hv : v ∈ S.verts) {x : Dt} (hx : x ∈ v.root :: v.ds)
    (hxb : S.black x = true)
    (hN : ∀ hi : r.hubIndex (e x).val < r.vertexTrees.length, (r.vertexTrees[r.hubIndex (e x).val]'hi).2.VertexNormal) :
    ClearSpot r (e x).val := by
  obtain ⟨v', hv', hx', hlt, hroot₀, hM⟩ := hub_lookup hD hu x
  obtain rfl := vert_unique hu hv' hv hx' hx
  have hL := hD.2.1.1
  set i := r.hubIndex (e x).val with hi
  set t := (r.vertexTrees[i]'hlt).2 with ht
  set ρ := v'.root with hρ
  set ds := v'.ds with hds
  have hrec := Record.hubRec_eq hlt
  have hroot : r.hubRoot (e x).val = (e ρ).val := by
    unfold Record.hubRoot; rw [hrec]; exact hroot₀
  have htree : r.hubTree (e x).val = t := by
    unfold Record.hubTree; rw [hrec]
  have cyc : IsCycleList S.S.left⁻¹ (ρ :: ds) := hu.records.vertCycle (v'.root, v'.ds) (List.mem_map_of_mem hv')
  have hρb : S.black ρ = true := hu.records.rootBlack (v'.root, v'.ds) (List.mem_map_of_mem hv')
  have alt : AltDarts S.black ds := altDarts_cycle cyc hρb
  have htT : t ∈ r.trees := by
    simp only [Record.trees, List.mem_append, List.mem_map]
    exact .inl ⟨_, List.getElem_mem hlt, rfl⟩
  have hfit : t.ReadoutsFit r.program := hI.fit t htT
  have hit : v'.tree.items = (t.toCTree r.program nm).items := hM.1.1
  have hcont : (ds.map S.cornerItems).flatten = t.toks.flatMap (tokLegs r.program nm) := by
    rw [← hu.items v' hv', hit, RTree.items_toks _ _ t hfit]
  have hbci : ∀ y, S.black y = true → S.cornerItems y = [Sum.inr (S.cname y)] := fun y hy => by
    simp [OState.cornerItems, hy]
  have hwci : ∀ y, S.black y = false → ∀ z ∈ S.cornerItems y, ∃ n, z = Sum.inl n := fun y hy z hz => by
    simp only [OState.cornerItems, hy, Bool.false_eq_true, ↓reduceIte] at hz
    exact hu.seg_legs y hy z hz
  have hsecs : (r.hubSecs (e x).val).map (fun s => s.flatMap (tokLegs r.program nm)) =
      (evens ds).map S.cornerItems := by
    unfold Record.hubSecs
    rw [htree, splitCorners_legs, ← hcont,
      splitInr_corners S.black S.cornerItems (fun y hy => ⟨S.cname y, hbci y hy⟩) hwci ds alt]
  have hn : (r.hubSecs (e x).val).length = (evens ds).length := by
    simpa using congrArg List.length hsecs
  set n := (evens ds).length with hnd
  have hlen : (ρ :: ds).length = 2 * n := by
    have := altDarts_length alt
    simp only [List.length_cons]
    omega
  have hLinv : ∀ (k : ℕ) (y : Dt), r.graph.Linv^[k] (e y).val = (e ((S.S.left⁻¹ ^ k) y)).val :=
    Linv_iter_enum e hL
  have hpow : ∀ k : ℕ, (S.S.left⁻¹ ^ k) ρ = (ρ :: ds)[k % (2 * n)]'(by
      rw [hlen]; exact Nat.mod_lt _ (by have := cyc.length_pos; omega)) := by
    intro k
    have := cyc.getElem_add 0 (by simp) k
    simp only [List.getElem_cons_zero, Nat.zero_add] at this
    rw [this]
    congr 1
    rw [hlen]
  have hcn : ∀ y, S.black y = true → r.graph.cname (e y).val = S.cname y := fun y hy =>
    (hD.2.1.2.2.2.2.1 y hy).symm
  have hleaves : t.cornerNames = v'.tree.leaves := by
    rw [← RTree.leaves_toCTree r.program nm, CTree.leaves_eq_items, CTree.leaves_eq_items, hit]
  have hR : ∀ y : Dt, r.graph.R (e y).val = (e (S.S.right y)).val := fun y => (hD.2.1.2.1 y).symm
  -- the items of the trees read distinct nonempty legs
  have hTL : (readingLegs r.program nm (r.rtrees.flatMap RTree.ritems)).Nodup := by
    have e₁ : r.ctrees nm = r.rtrees.map fun t => t.toCTree r.program nm := by
      simp [Record.ctrees, Record.rtrees, List.map_flatMap, List.map_append, List.map_map, Function.comp_def]
    have : readingLegs r.program nm (r.rtrees.flatMap RTree.ritems) = (r.ctrees nm).flatMap CTree.legs := by
      rw [e₁, List.flatMap_map]
      unfold readingLegs
      rw [List.flatMap_assoc]
      exact List.flatMap_congr fun t ht => RTree.readingLegs_ritems_fit r.program nm t (hI.fit t ht)
    rw [this]
    exact hD.denotes.legs.nodup_iff.mp hu.legs_nodup
  have hne : ∀ it ∈ r.rtrees.flatMap RTree.ritems, it.legs r.program nm ≠ [] := fun it hit => by
    obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp hit
    have hnode := (RTree.mem_ritems T (hI.treesBelow T hT) it hiT).2
    simp [RItem.legs, names, hI.wordsNonempty _ hnode]
  have hFr := hD.2.1.2.2.2.2.2.2.1
  have hslots : ∀ f ∈ r.faces, ∀ p ∈ faceSlots f, ∃ a a' : Dt, p.1 = ((e a).val, (e a').val) ∧
      S.S.left (S.S.right a') = a ∧
      r.stretchItems (r.graph.R p.1.1) <+: p.2 ∧
      readingLegs r.program nm (r.stretchItems (r.graph.R p.1.1)) = S.deco.fringeLegs (S.S.right a) ∧
      S.frame.dc.entry a a' = (readingLegs r.program nm p.2).map Sum.inl := by
    intro f hf p hp
    obtain ⟨dsf, Rf, rd, hFM, hcyc, hwh⟩ := face_matched_spot hD hu hf
    obtain ⟨j, -, hdsj, -⟩ := hFM.2
    obtain ⟨hA, hB⟩ := slot_facts (S := S) hI hI.itemsOfTrees hD.2.1.2.1 hFr hf hcyc hwh hdsj
    rw [faceSlots_eq e f (hI.facesNodup.2.1 f hf)] at hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    have hz₁ := (List.of_mem_zip hz).1
    obtain ⟨-, hfw, -⟩ := hA z.1 hz₁
    obtain ⟨h₁, h₂, -⟩ := hB z hz
    exact ⟨z.1.1, z.1.2, rfl, hfw, h₁, h₂, forall₂_mem_zip hFM.1 z hz⟩
  have hRinv : ∀ i < r.graph.count, r.graph.R i < r.graph.count ∧ r.graph.R (r.graph.R i) = i := by
    intro i hi
    have hxi : (e (e.symm ⟨i, hi⟩)).val = i := by simp
    rw [← hxi, hR, hR, S.C.pairInvolutive]
    exact ⟨(e _).isLt, rfl⟩
  refine ⟨hlt, hRinv, (e x).isLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the edge of `x` lies on a shaded face
    rw [hR, ← hD.2.1.2.2.2.1]
    have h₁ := S.C.colourAtFace (S.S.right x)
    have h₂ : (S.S.left * S.S.right) (S.S.right x) = S.S.left x := by
      simp only [Equiv.Perm.mul_apply, S.C.pairInvolutive x]
    rw [h₂] at h₁
    rw [← h₁]; exact hxb
  · rw [htree]; exact hN hlt
  · intro k
    rw [hroot, hn, hLinv, hLinv, hpow, hpow]
    congr 2
    simp
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [hroot, hLinv, hLinv] at heq
    rw [hn] at hk₁ hk₂
    have h' := e.injective (Fin.ext heq)
    rw [hpow, hpow] at h'
    have := (List.Nodup.getElem_inj_iff cyc.nodup).mp h'
    rwa [Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at this
  · -- the corner leaves are those of the black corners after the root
    rw [htree, hleaves, hroot, hn, CTree.leaves_eq_items, hu.items v' hv',
      altDarts_rights hbci hwci alt]
    refine List.ext_getElem? fun k => ?_
    rw [List.getElem?_map, odds_getElem?, List.getElem?_map]
    have hdl : ds.length + 1 = 2 * n := altDarts_length alt
    by_cases hk : k < n - 1
    · rw [List.getElem?_range hk, cycle_getElem? cyc (2 * k + 1) (by omega)]
      simp only [Option.map_some]
      rw [hLinv, hcn _ (by rw [black_pow_leftInv hρb]; simp)]
    · rw [List.getElem?_eq_none (l := List.range (n - 1)) (by simp; omega), List.getElem?_eq_none (by omega)]
      rfl
  · rw [htree, hleaves]; exact (List.nodup_flatMap.mp hu.leaves_nodup).1 v' hv'
  · -- `x` is a black corner of the vertex
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
    have hk' : k < 2 * n := hlen ▸ hk
    have hxk : (S.S.left⁻¹ ^ k) ρ = x := by
      rw [hpow]
      simp only [Nat.mod_eq_of_lt hk']
      exact hkx
    have hev : k % 2 = 0 := by
      have := black_pow_leftInv hρb k
      rw [hxk, hxb] at this
      simpa using this.symm
    refine ⟨k / 2, by rw [hn]; omega, ?_⟩
    rw [hroot, hLinv, show 2 * (k / 2) = k by omega, hxk]
  · -- the entries of the white corners of the vertex
    intro f hf p hp j hj
    obtain ⟨a, a', hpa, hfw, hpre, hfl, hen⟩ := hslots f hf p hp
    rw [hpa] at hj hpre hfl ⊢
    simp only at hj hpre hfl ⊢
    rw [hroot, hn, hR] at hj
    have hy := (sectorOf_evens hL cyc (S.S.right a') j).mp hj
    have hyw : S.black (S.S.right a') = false := evens_white alt _ (List.mem_of_getElem? hy)
    have hjn : j < n := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hy
      cases hy
    have hsj : ((r.hubSecs (e x).val).getD j []).flatMap (tokLegs r.program nm) = S.seg (S.S.right a') := by
      have h₁ := congrArg (fun L => L[j]?) hsecs
      simp only [List.getElem?_map, hy, Option.map_some] at h₁
      rw [List.getD_eq_getElem?_getD]
      cases hs : (r.hubSecs (e x).val)[j]? with
      | none => rw [hs] at h₁; cases h₁
      | some s =>
        rw [hs] at h₁
        simp only [Option.map_some, Option.some.injEq] at h₁
        simp only [Option.getD_some, h₁, OState.cornerItems, hyw, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨q, hq⟩ := hpre
    have hentry : S.frame.dc.entry a a' =
        (S.deco.fringeLegs (S.S.right a)).map Sum.inl ++ S.seg (S.S.right a') := rfl
    rw [hentry, ← hq, readingLegs, List.flatMap_append, ← readingLegs, ← readingLegs, hfl, List.map_append] at hen
    have hq' : (readingLegs r.program nm q).map Sum.inl = S.seg (S.S.right a') := (List.append_cancel_left hen).symm
    rw [← hq, List.drop_left]
    refine items_eq_of_readingLegs_spot r.program nm hTL hne q _ (fun it hit => ?_) (fun it hit => ?_) ?_
    · have hall : it ∈ r.allItems := List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr
        ⟨p.2, (List.of_mem_zip hp).2, by rw [← hq]; exact List.mem_append_right _ hit⟩⟩
      exact hI.itemsOfTrees it hall
    · -- an item of a sector of the tree is an item of the tree
      have htr : t ∈ r.rtrees := by
        simp only [Record.rtrees, List.mem_append, List.mem_map]
        exact .inl ⟨_, List.getElem_mem hlt, rfl⟩
      refine List.mem_flatMap.mpr ⟨t, htr, ?_⟩
      rw [← secItems_toks]
      have hsm : (r.hubSecs (e x).val).getD j [] ∈ splitCorners t.toks := by
        have h₀ : (r.hubSecs (e x).val).getD j [] ∈ r.hubSecs (e x).val := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hn]; exact hjn), Option.getD_some]
          exact List.getElem_mem _
        unfold Record.hubSecs at h₀ ⊢
        rw [htree] at h₀ ⊢
        exact h₀
      obtain ⟨tok, htok, htk⟩ := List.mem_filterMap.mp hit
      refine List.mem_filterMap.mpr ⟨tok, splitCorners_sub _ _ hsm tok htok, htk⟩
    · rw [readingLegs_secItems, hsj, ← hq', itemLegs_map_inl]
  · -- the dart before `x` in its face
    intro f hf p hp hpx
    obtain ⟨a, a', hpa, hfw, -, -, -⟩ := hslots f hf p hp
    rw [hpa] at hpx ⊢
    simp only at hpx ⊢
    have hax : a = x := e.injective (Fin.ext hpx)
    subst hax
    rw [hR, Linv_enum_cv e hL, ← hfw]
    simp
  · -- every white corner of the vertex is read
    intro j hj
    rw [hn] at hj
    obtain ⟨y, hy⟩ : ∃ y, (evens ds)[j]? = some y := ⟨_, List.getElem?_eq_getElem hj⟩
    have hyw : S.black y = false := evens_white alt _ (List.mem_of_getElem? hy)
    have hcol : S.C.faceColour (S.S.right y) = false := by
      have h₁ := S.C.colourAtFace (S.S.right y)
      have h₂ : (S.S.left * S.S.right) (S.S.right y) = S.S.left y := by
        simp only [Equiv.Perm.mul_apply, S.C.pairInvolutive y]
      rw [h₂] at h₁
      rw [← h₁]; exact hyw
    obtain ⟨f, hf, hdf⟩ := face_of_dart_spot hD hu hcol
    have hlt' := hI.facesNodup.2.1 f hf
    set D := dartsOf e f.1 with hDd
    have hdD : S.S.right y ∈ D := mem_dartsOf e |>.mpr hdf
    obtain ⟨a, ha⟩ := mem_slot_snd hdD
    have hDl : D.length = f.1.length := by rw [hDd, ← List.length_map, dartsOf_map_val e f.1 hlt']
    obtain ⟨en, hen⟩ := mem_zip_fst (B := f.2.1)
      (by rw [List.length_zip, hI.facesNodup.2.2 f hf, List.length_rotate, hDl]; omega) ha
    refine ⟨f, hf, (((e a).val, (e (S.S.right y)).val), en), ?_, ?_⟩
    · rw [faceSlots_eq e f hlt']
      exact List.mem_map.mpr ⟨_, hen, rfl⟩
    · simp only
      rw [hroot, hn, hR, S.C.pairInvolutive y]
      exact (sectorOf_evens hL cyc y j).mpr hy

end Spot

end SymPlGH.Paper.Section14Record
