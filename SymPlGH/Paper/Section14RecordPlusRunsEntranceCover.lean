module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFold
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceReduce
public import SymPlGH.Paper.Section14RecordEntranceRunInvSectors

/-!
# Every letter of the diagram of the entrance lies on the run of an end, and every end on a run with a second end

The crossings of the trees of `D₀` are the class wires that cross the legs of the corners `2, …, m` of a vertex; the
near side of the crossing on the leg of the corner `j + 1` is read in the sector `j` of the vertex, the far side in the
sector `j + 1`, and the readout in the last sector. Every sector index of a vertex is the index of an unshaded dart
(`exists_sectorDart`), and every unshaded dart lies on the walk of a face (`exists_faceStart_mem`). So every side of a
crossing and every readout is read by a face of the record of the entrance with forms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

section Darts

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R} (x : Input D)

theorem siteDarts_shaded (v : PublicExteriorSite (seedGraph x)) (k : ℕ) :
    icol x (((rotP x)⁻¹ ^ (2 * k)) (firstBlack x v)) = true ∧ ihost x (((rotP x)⁻¹ ^ (2 * k)) (firstBlack x v)) = v := by
  refine ⟨by rw [icol_rot_inv_pow_two_mul, firstBlack_col], ?_⟩
  have : ∀ j : ℕ, ihost x (((rotP x)⁻¹ ^ j) (firstBlack x v)) = v := by
    intro j
    induction j with
    | zero => exact firstBlack_host x v
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, ihost_rot_inv, ih]
  exact this _

theorem siteDarts_nodup (v : PublicExteriorSite (seedGraph x)) : (siteDarts x v).Nodup := by
  have hsub : siteBlacks x v ⊆ siteDarts x v := by
    intro d hd
    obtain ⟨h, hc, hv⟩ := (mem_siteBlacks x v d).mp hd
    have := mem_siteDarts x ⟨d, h⟩ hc
    rwa [show ihost x ⟨d, h⟩ = v from hv] at this
  have hp := ((siteBlacks_nodup x v).subperm hsub).perm_of_length_le (by
    rw [length_siteDarts]; rfl)
  exact hp.nodup_iff.mp (siteBlacks_nodup x v)

/-- **Every sector index of a vertex is the index of an unshaded dart of the vertex.** -/
theorem exists_sectorDart (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (hj : j < halfDegree x v) :
    ∃ d : IDart x, icol x d = false ∧ ihost x d = v ∧ sectorIndex x d = j := by
  set b := ((rotP x)⁻¹ ^ (2 * j)) (firstBlack x v)
  obtain ⟨hc, hv⟩ := siteDarts_shaded x v j
  refine ⟨rotP x b, by rw [icol_rot, hc]; rfl, by rw [ihost_rot, hv], ?_⟩
  rw [sectorIndex_eq, ihost_rot, hv]
  have hb : ((rotP x)⁻¹ (rotP x b)) = b := by simp
  rw [hb]
  have hget : (siteDarts x v)[j]'(by rw [length_siteDarts]; exact hj) = b.val := by
    simp [siteDarts_eq, b]
  rw [← hget]
  exact (siteDarts_nodup x v).idxOf_getElem _ _

/-- **Every unshaded dart lies on the walk of a face of the entrance.** -/
theorem exists_faceStart_mem (d : IDart x) (hd : icol x d = false) :
    ∃ d₀ ∈ faceStarts x, d ∈ faceWalk x d₀ := by
  obtain ⟨d₀, hs, hc⟩ := exists_start x d
  rw [hd] at hs
  refine ⟨d₀, by rw [faceStarts_eq, mem_starts]; exact hs, ?_⟩
  rw [faceWalk_eq, mem_orbitList]
  exact hc

end Darts

/-! ## The trees and the faces of the entrance with forms -/

section Instance

variable {P : PlusData} {K : RecordKit}
variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

theorem pushExprs_fields' (r : Record) : ∀ es : List ENode,
    (r.pushExprs es).vertexTrees = r.vertexTrees ∧ (r.pushExprs es).stretches = r.stretches ∧
      (r.pushExprs es).program = r.program
  | [] => ⟨rfl, rfl, rfl⟩
  | e :: es => pushExprs_fields' (r.pushExpr e) es

theorem facesStep_fields : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    (facesStep C x wt ops B banks first ds r).1.vertexTrees = r.vertexTrees ∧
      (facesStep C x wt ops B banks first ds r).1.stretches = r.stretches ∧
      (facesStep C x wt ops B banks first ds r).1.program = r.program := by
  intro first ds r
  obtain ⟨es, he⟩ := facesStep_ext C x wt ops B banks first ds r
  rw [he]
  exact pushExprs_fields' r es

theorem ewf_trees : (entranceWithForms C x wt ops B banks).trees = (entranceAt C x wt).trees := by
  obtain ⟨h1, h2, -⟩ := facesStep_fields C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)
  unfold Record.trees
  show (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).1.vertexTrees.map _ ++
    (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).1.stretches.flatMap _ = _
  rw [h1, h2]; rfl

theorem ewf_program :
    (entranceWithForms C x wt ops B banks).program = (entranceBase C x wt K banks).program :=
  (facesStep_fields C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).2.2

theorem facesStep_shape : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    List.Forall₂ (fun (f : List ℕ × List (List RItem) × ℕ) d => f.2.1 = (faceWalk x d).map (dartItems x))
      (facesStep C x wt ops B banks first ds r).2.1 ds
  | _, [], r => by simp [facesStep]
  | first, d :: ds, r => by
    simp only [facesStep]
    exact .cons rfl (facesStep_shape false ds _)

theorem ewf_faceShape :
    List.Forall₂ (fun (f : List ℕ × List (List RItem) × ℕ) d => f.2.1 = (faceWalk x d).map (dartItems x))
      (entranceWithForms C x wt ops B banks).faces (faceStarts x) :=
  facesStep_shape C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)

theorem RForest.crossingsKN_ofList' : ∀ ts : List RTree, (RForest.ofList ts).crossingsKN = ts.flatMap RTree.crossingsKN
  | [] => rfl
  | t :: ts => by simp [RForest.ofList, RForest.crossingsKN, RForest.crossingsKN_ofList' ts]

theorem RForest.readoutsKND_ofList' : ∀ ts : List RTree, (RForest.ofList ts).readoutsKND = ts.flatMap RTree.readoutsKND
  | [] => rfl
  | t :: ts => by simp [RForest.ofList, RForest.readoutsKND, RForest.readoutsKND_ofList' ts]

theorem mem_crossingsKN_siteTree {o k κ p : ℕ} {bs : List ℕ} (h : (κ, p) ∈ (siteTree o k bs).crossingsKN) :
    ∃ j, 1 ≤ j ∧ j < bs.length ∧ κ = o + j ∧ p = o + j := by
  match bs, h with
  | [], h => simp [siteTree, RTree.crossingsKN] at h
  | [_], h => simp [siteTree, RTree.crossingsKN] at h
  | b :: c :: cs, h =>
    simp only [siteTree, RTree.crossingsKN, RForest.crossingsKN_ofList', List.flatMap_append, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      simp only [RTree.crossingsKN, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      have hq2 := (List.mem_zipIdx hq).2.1
      have hq1 := (List.mem_zipIdx hq).1
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨q.2, hq1, ?_, rfl, rfl⟩
      simp at hq2 ⊢; omega
    · simp [RTree.crossingsKN] at h

theorem readoutsKND_siteTree (o k : ℕ) (bs : List ℕ) : (siteTree o k bs).readoutsKND = [(o, o, 0)] := by
  match bs with
  | [] => rfl
  | [_] => rfl
  | b :: c :: cs =>
    simp only [siteTree, RTree.readoutsKND, RForest.readoutsKND_ofList', List.flatMap_append]
    have : ∀ l : List (ℕ × ℕ), (l.map fun q => RTree.crossing (o + q.2) (o + q.2) true (.corner (q.1 + 2))).flatMap
        RTree.readoutsKND = [] := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp [RTree.readoutsKND, ih]
    rw [this]; simp [RTree.readoutsKND]

/-- **The crossings of the trees of the entrance**: the class wires across the legs of the corners `2, …, m`. -/
theorem entranceWithForms_crossing {κ p : ℕ} (h : (κ, p) ∈ Record.crossingItems (entranceWithForms C x wt ops B banks)) :
    ∃ v, ∃ j, 1 ≤ j ∧ j < halfDegree x v ∧ κ = siteOffset x v + j ∧ p = siteOffset x v + j := by
  unfold Record.crossingItems at h
  rw [ewf_trees, entrance_trees] at h
  obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp ht
  obtain ⟨j, h1, h2, h3, h4⟩ := mem_crossingsKN_siteTree h
  exact ⟨v, j, h1, by rwa [length_siteDarts] at h2, h3, h4⟩

/-- **The readout leaves of the trees of the entrance**: one at each vertex, with no absorbed crossing. -/
theorem entranceWithForms_readout {κ p d : ℕ}
    (h : (κ, p, d) ∈ Record.readoutItems (entranceWithForms C x wt ops B banks)) :
    ∃ v, κ = siteOffset x v ∧ p = siteOffset x v ∧ d = 0 := by
  unfold Record.readoutItems at h
  rw [ewf_trees, entrance_trees] at h
  obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp ht
  rw [readoutsKND_siteTree] at h
  simp only [List.mem_singleton, Prod.mk.injEq] at h
  exact ⟨v, h.1, h.2.1, h.2.2⟩

theorem forall₂_index {α β : Type} {Rl : α → β → Prop} [Inhabited α] :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rl l₁ l₂ → ∀ b ∈ l₂, ∃ i < l₁.length, Rl (l₁.getD i default) b
  | _, _, .nil, b, hb => by simp at hb
  | a :: l₁, b' :: l₂, .cons h hr, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨0, by simp, h⟩
    · obtain ⟨i, hi, hR⟩ := forall₂_index hr b hb
      exact ⟨i + 1, by simp; omega, by simpa using hR⟩

theorem forall₂_getD' {α β : Type} {Rl : α → β → Prop} [Inhabited α] [Inhabited β] :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rl l₁ l₂ → ∀ i < l₁.length, Rl (l₁.getD i default) (l₂.getD i default)
  | _, _, .nil, i, hi => by simp at hi
  | a :: l₁, b :: l₂, .cons h hr, i, hi => by
    cases i with
    | zero => exact h
    | succ i => simpa using forall₂_getD' hr i (by simp at hi; omega)

theorem forall₂_get {α β : Type} {Rl : α → β → Prop} [Inhabited α] :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rl l₁ l₂ → ∀ i (hi : i < l₁.length),
      ∃ h2 : i < l₂.length, Rl (l₁.getD i default) l₂[i]
  | _, _, .nil, i, hi => by simp at hi
  | a :: l₁, b :: l₂, .cons h hr, i, hi => by
    cases i with
    | zero => exact ⟨by simp, h⟩
    | succ i =>
      obtain ⟨h2, hR⟩ := forall₂_get hr i (by simp at hi; omega)
      exact ⟨by simp; omega, by simpa using hR⟩

variable (Cat : PlusCatalogue P)

/-- **A face reads every item of the darts of its walk**, letter by letter. -/
theorem read_of_walk {f : ℕ} {d₀ d : Fin (board D x).dartCount}
    (hf : ((entranceWithForms C x wt ops B banks).faces.getD f ([], [], 0)).2.1 = (faceWalk x d₀).map (dartItems x))
    (hd : d ∈ faceWalk x d₀) {it : RItem} (hit : it ∈ dartItems x d) {k : ℕ}
    (hk : k < Record.itemLen Cat (entranceWithForms C x wt ops B banks) it.node) :
    ∃ j : ℕ, (Record.readingSlots Cat (entranceWithForms C x wt ops B banks) f)[j]? = some (it.key, it.sideCode, k) := by
  apply List.mem_iff_getElem?.mp
  unfold Record.readingSlots Record.faceReading
  rw [hf]
  refine List.mem_flatMap.mpr ⟨it, ?_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩
  rw [List.mem_flatten]
  exact ⟨dartItems x d, List.mem_reverse.mpr (List.mem_map_of_mem hd), hit⟩

/-- **Every side of a crossing and every readout of the trees of the entrance is read by a face.** -/
theorem side_read {κ c k : ℕ} (h : Record.WLetter Cat K (entranceWithForms C x wt ops B banks) (.side κ c k)) :
    ∃ f < (entranceWithForms C x wt ops B banks).faces.length,
      ∃ j : ℕ, (Record.readingSlots Cat (entranceWithForms C x wt ops B banks) f)[j]? = some (κ, c, k) := by
  have key : ∀ (v : PublicExteriorSite (seedGraph x)) (i : ℕ) (it : RItem), i < halfDegree x v →
      it ∈ sectorItems (siteOffset x v) (halfDegree x v) i → it.key = κ → it.sideCode = c →
      k < Record.itemLen Cat (entranceWithForms C x wt ops B banks) it.node →
      ∃ f < (entranceWithForms C x wt ops B banks).faces.length,
        ∃ j : ℕ, (Record.readingSlots Cat (entranceWithForms C x wt ops B banks) f)[j]? = some (κ, c, k) := by
    intro v i it hi hit hkey hcode hk
    obtain ⟨d, hdc, hdv, hdi⟩ := exists_sectorDart x v i hi
    obtain ⟨d₀, hd₀, hdw⟩ := exists_faceStart_mem x d hdc
    obtain ⟨f, hf, hR⟩ := forall₂_index (ewf_faceShape C x wt ops B banks) d₀ hd₀
    have hit' : it ∈ dartItems x d := by
      unfold dartItems; rw [dartSite_eq, hdv, hdi]; exact hit
    obtain ⟨j, hj⟩ := read_of_walk C x wt ops B banks Cat hR hdw hit' hk
    exact ⟨f, hf, j, by rw [hj, hkey, hcode]⟩
  rcases h with ⟨p, hp, hc, hk⟩ | ⟨p, dd, hp, hc, hk⟩
  · obtain ⟨v, j, h1, h2, rfl, rfl⟩ := entranceWithForms_crossing C x wt ops B banks hp
    interval_cases c
    · exact key v (j - 1) ⟨siteOffset x v + j, some false, siteOffset x v + j⟩ (by omega)
        ((mem_sectorItems _ _ _ _).mpr (Or.inr (Or.inr ⟨by omega, by congr 2 <;> omega⟩))) rfl rfl hk
    · exact key v j ⟨siteOffset x v + j, some true, siteOffset x v + j⟩ h2
        ((mem_sectorItems _ _ _ _).mpr (Or.inl ⟨h1, rfl⟩)) rfl rfl hk
  · obtain ⟨v, rfl, rfl, rfl⟩ := entranceWithForms_readout C x wt ops B banks hp
    subst hc
    have hm := halfDegree_pos x v
    exact key v (halfDegree x v - 1) ⟨siteOffset x v, none, siteOffset x v⟩ (by omega)
      ((mem_sectorItems _ _ _ _).mpr (Or.inr (Or.inl ⟨by omega, rfl⟩))) rfl rfl hk

theorem length_flatW_of_dual {ws : WordProgram} {a b : ℕ} (h : ws.word a = WordNode.dualWord (ws.word b)) :
    (Cat.flatW (ws.word a)).length = (Cat.flatW (ws.word b)).length := by
  rw [h, length_flatW_dualWord]

/-- **The letters that a sector reads are the letters of its content after its incidence leg.** -/
theorem sector_len (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (hkm : k < halfDegree x v) :
    ((sectorItems (siteOffset x v) (halfDegree x v) k).map fun it =>
      Record.itemLen Cat (entranceWithForms C x wt ops B banks) it.node).sum =
      flatLenItems (Cat := Cat) (ws := (entranceWithForms C x wt ops B banks).program)
        (secTail (halfDegree x v) (siteOffset x v) k) := by
  set m := halfDegree x v
  set o := siteOffset x v
  have hr := ewf_program C x wt ops B banks (K := K)
  set ws := (entranceWithForms C x wt ops B banks).program
  have lt : ∀ j, j < nodesPerSite m → o + j < (entranceAt C x wt).program.length := fun j hj => siteNode_lt v hj
  have hnps : nodesPerSite m = 2 * m + 1 + 2 * (m - 1) + min 1 (m - 1) := rfl
  have wc : ∀ j, 1 ≤ j → j ≤ m → ws.word (o + j) = [(C.classWire (shoreSide v) m j, false)] := fun j h1 h2 => by
    rw [hr, baseWord_lt (lt j (by omega))]; exact efWord_class C x wt v j h1 h2
  have wcd : ∀ j, 1 ≤ j → j ≤ m → ws.word (o + (m + j)) = WordNode.dualWord (ws.word (o + j)) := fun j h1 h2 => by
    rw [hr, baseWord_lt (lt (m + j) (by omega)), efWord_classDual C x wt v j h1 h2, ← hr, wc j h1 h2]; rfl
  have hlen1 : ∀ it : RItem, Record.itemLen Cat (entranceWithForms C x wt ops B banks) it.node =
      (Cat.flatW (ws.word it.node)).length := fun _ => rfl
  unfold secTail
  simp only [hlen1]
  by_cases h1 : m = 1
  · have hk0 : k = 0 := by omega
    simp [sectorItems, h1, hk0, flatLenItems, itemsWord, Item.word]
  · by_cases h0 : k = 0
    · simp only [h1, h0, if_false, if_true, sectorItems, show ¬ (1 ≤ 0) by omega, show ¬ (0 + 1 = m) by omega,
        show 0 + 1 < m by omega, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, flatLenItems, itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word,
        keepDual]
      have wfd : ws.word (o + (2 * m + 1 + 2 * (m - 1))) = WordNode.dualWord (ws.word (o + 1)) := by
        rw [hr, baseWord_lt (lt _ (by omega)), efWord_firstDual C x wt v (by omega), ← hr, wc 1 le_rfl (by omega)]; rfl
      rw [if_pos (by omega), wfd, Nat.zero_add]
      rw [length_flatW_dualWord, length_flatW_dualWord]
    · by_cases h2 : k + 1 < m
      · simp only [h1, h0, h2, if_false, if_true, sectorItems, show 1 ≤ k by omega, show ¬ (k + 1 = m) by omega,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, flatLenItems, itemsWord, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, Item.word, List.cons_append, List.nil_append, List.singleton_append,
          Cat.flatW_append, List.length_append]
        rw [show o + m + k = o + (m + k) by omega, wcd k (by omega) (by omega), length_flatW_dualWord,
          show o + (k + 1) = o + k + 1 by omega]
        omega
      · have hk' : k + 1 = m := by omega
        simp only [h1, h0, h2, if_false, if_true, sectorItems, show 1 ≤ k by omega, hk', lt_self_iff_false,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, flatLenItems, itemsWord, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, Item.word, List.cons_append, List.nil_append, List.singleton_append,
          Cat.flatW_append, List.length_append]
        rw [show o + 2 * m - 1 = o + (m + k) by omega, wcd k (by omega) (by omega), length_flatW_dualWord]
        omega

theorem dart_len (d : Fin (board D x).dartCount) (hd : icol x d = false) :
    ((dartItems x d).map fun it => Record.itemLen Cat (entranceWithForms C x wt ops B banks) it.node).sum =
      flatLenItems (Cat := Cat) (ws := (entranceWithForms C x wt ops B banks).program) (dartTail x d) :=
  sector_len C x wt ops B banks Cat (dartSite x d) (sectorIndex x d) (ef_sectorIndex_lt x d hd)

theorem pairsItems_eq : ∀ l : List (Fin (board D x).dartCount), RLPairs x l → pairsItems x l = l.flatMap (dartTail x)
  | [], _ => rfl
  | [_], h => absurd h (by simp [RLPairs])
  | a :: b :: l, h => by
    simp only [pairsItems, List.flatMap_cons, pairsItems_eq l h.2.2, List.append_assoc]

theorem faceContentItems_eq {d₀ : Fin (board D x).dartCount} (hd₀ : d₀ ∈ faceStarts x) :
    faceContentItems x d₀ = (faceWalk x d₀).reverse.flatMap (dartTail x) := by
  have hrl := rlPairs_reverse x d₀ (start_props hd₀).2
  have hne : (faceWalk x d₀).reverse ≠ [] := by simpa using faceWalk_ne_nil d₀
  unfold faceContentItems
  revert hrl hne
  cases (faceWalk x d₀).reverse with
  | nil => intro _ h; exact absurd rfl h
  | cons a l =>
    cases l with
    | nil => intro h; simp [RLPairs] at h
    | cons b l => intro hrl _; exact pairsItems_eq x _ hrl

/-- **A face reads as many letters as its content has target letters.** -/
theorem face_len {f : ℕ} {d₀ : Fin (board D x).dartCount} (hd₀ : d₀ ∈ faceStarts x)
    (hf : ((entranceWithForms C x wt ops B banks).faces.getD f ([], [], 0)).2.1 = (faceWalk x d₀).map (dartItems x)) :
    (Record.readingSlots Cat (entranceWithForms C x wt ops B banks) f).length =
      flatLenItems (Cat := Cat) (ws := (entranceWithForms C x wt ops B banks).program) (faceContentItems x d₀) := by
  have hcol := icol_faceWalk x d₀ (start_props hd₀).1
  rw [faceContentItems_eq x hd₀]
  unfold Record.readingSlots Record.faceReading
  rw [hf, ← List.map_reverse]
  have key : ∀ l : List (Fin (board D x).dartCount), (∀ d ∈ l, icol x d = false) →
      ((l.map (dartItems x)).flatten.flatMap fun it => (List.range (Record.itemLen Cat
        (entranceWithForms C x wt ops B banks) it.node)).map fun k => (it.key, it.sideCode, k)).length =
      flatLenItems (Cat := Cat) (ws := (entranceWithForms C x wt ops B banks).program) (l.flatMap (dartTail x)) := by
    intro l hl
    induction l with
    | nil => simp [flatLenItems, itemsWord, PlusCatalogue.flatW]
    | cons d l ih =>
      rw [List.map_cons, List.flatten_cons, List.flatMap_append, List.length_append, List.flatMap_cons,
        flatLenItems_append, ih (fun e he => hl e (by simp [he])), ← dart_len C x wt ops B banks Cat d (hl d (by simp))]
      simp [List.length_flatMap]
  exact key _ (fun d hd => hcol d (List.mem_reverse.mp hd))

theorem crossing_mem (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < halfDegree x v) :
    (siteOffset x v + j, siteOffset x v + j) ∈ Record.crossingItems (entranceWithForms C x wt ops B banks) := by
  unfold Record.crossingItems
  rw [ewf_trees, entrance_trees]
  refine List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (mem_seedSites x v), ?_⟩
  have hb : 2 ≤ (siteDarts x v).length := by rw [length_siteDarts]; omega
  have h2' : j < (siteDarts x v).length := by rw [length_siteDarts]; exact h2
  generalize siteDarts x v = bs at hb h2' ⊢
  match bs, hb, h2' with
  | b :: c :: cs, _, h2' =>
    have h3 : j < cs.length + 2 := by simp at h2'; omega
    simp only [siteTree, RTree.crossingsKN, RForest.crossingsKN_ofList', List.flatMap_append, List.mem_append]
    left
    have hj : j ∈ ((c :: cs).zipIdx 1).map Prod.snd := by
      rw [map_snd_zipIdx, List.mem_range'_1]; simp
      constructor <;> omega
    obtain ⟨q, hq, hqj⟩ := List.mem_map.mp hj
    refine List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hq, ?_⟩
    simp [RTree.crossingsKN, hqj]

theorem readout_mem (v : PublicExteriorSite (seedGraph x)) :
    (siteOffset x v, siteOffset x v, 0) ∈ Record.readoutItems (entranceWithForms C x wt ops B banks) := by
  unfold Record.readoutItems
  rw [ewf_trees, entrance_trees]
  refine List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (mem_seedSites x v), ?_⟩
  rw [readoutsKND_siteTree]; simp

/-- **Every letter that a face reads is a side of a crossing or a letter of a readout of the trees.** -/
theorem slot_item {f j κ c k : ℕ} {d₀ : Fin (board D x).dartCount} (hd₀ : d₀ ∈ faceStarts x)
    (hf : ((entranceWithForms C x wt ops B banks).faces.getD f ([], [], 0)).2.1 = (faceWalk x d₀).map (dartItems x))
    (hj : (Record.readingSlots Cat (entranceWithForms C x wt ops B banks) f)[j]? = some (κ, c, k)) :
    (c = 2 ∧ ∃ p, (κ, p, 0) ∈ Record.readoutItems (entranceWithForms C x wt ops B banks) ∧
      k < Record.itemLen Cat (entranceWithForms C x wt ops B banks) p) ∨
    (c < 2 ∧ ∃ p, (κ, p) ∈ Record.crossingItems (entranceWithForms C x wt ops B banks) ∧
      k < Record.itemLen Cat (entranceWithForms C x wt ops B banks) p) := by
  have hm := List.mem_of_getElem? hj
  unfold Record.readingSlots Record.faceReading at hm
  rw [hf] at hm
  obtain ⟨it, hit, hk⟩ := List.mem_flatMap.mp hm
  obtain ⟨kk, hkk, he⟩ := List.mem_map.mp hk
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rw [List.mem_flatten] at hit
  obtain ⟨l, hl, hit⟩ := hit
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
  have hdc := icol_faceWalk x d₀ (start_props hd₀).1 d hd
  have hkm := ef_sectorIndex_lt x d hdc
  unfold dartItems at hit
  rw [mem_sectorItems] at hit
  have hkk' := List.mem_range.mp hkk
  rcases hit with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · right
    exact ⟨by simp [RItem.sideCode, farSide], _, crossing_mem C x wt ops B banks _ _ h1 hkm, hkk'⟩
  · left
    exact ⟨rfl, _, readout_mem C x wt ops B banks _, hkk'⟩
  · right
    exact ⟨by simp [RItem.sideCode, nearSide], _, crossing_mem C x wt ops B banks _ _ (by omega) h1, hkk'⟩

/-! ## The runs of the diagram: every letter on the run of an end, every end on a run with a second end -/

theorem endsAt_zero (c : CExpr P.R.signature) (y : ℕ × ℕ) : y ∈ endsAt c 0 ↔ ∃ e ∈ markers c, y = (e.1, 0) := by
  unfold endsAt markers
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    split at h
    · rename_i l s t heq
      split at h
      · simp only [Option.some.injEq] at h
        refine ⟨(e.1, l, s), ⟨e, he, ?_⟩, h.symm⟩
        rw [heq]; simp_all
      · cases h
    · cases h
  · rintro ⟨e', ⟨e, he, h⟩, rfl⟩
    refine ⟨e, he, ?_⟩
    split at h
    · rename_i l s t heq
      rw [heq]
      split at h
      · simp only [Option.some.injEq] at h; subst h; simp_all
      · cases h
    · cases h

variable (K)

theorem face_state (hC : EntranceClassWires C) (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks))
    {f : ℕ} (hf : f < (entranceWithForms C x wt ops B banks).faces.length) :
    ∃ d₀ ∈ faceStarts x, ((entranceWithForms C x wt ops B banks).faces.getD f ([], [], 0)).2.1 =
        (faceWalk x d₀).map (dartItems x) ∧
      ∃ π, Strands (Cat.plusProgram (entranceWithForms C x wt ops B banks).program)
          (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
            (Record.faceContent (entranceWithForms C x wt ops B banks) f)) 0 π ∧
        StrandAnchored (Cat.plusProgram (entranceWithForms C x wt ops B banks).program)
          (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
            (Record.faceContent (entranceWithForms C x wt ops B banks) f)) 0 π ∧
        (runTgt (Cat.plusProgram (entranceWithForms C x wt ops B banks).program)
          (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
            (Record.faceContent (entranceWithForms C x wt ops B banks) f)) 0).length =
          flatLenItems (Cat := Cat) (ws := (entranceWithForms C x wt ops B banks).program) (faceContentItems x d₀) := by
  have h1 := entranceWithForms_faces_is (Cat := Cat) (K := K) C x wt ops B banks hC hcov
  have h2 := ewf_faceShape C x wt ops B banks (K := K)
  obtain ⟨hlt, hsh⟩ := forall₂_get h2 f hf
  refine ⟨_, List.getElem_mem hlt, hsh, ?_⟩
  obtain ⟨hlt1, hn⟩ := forall₂_get h1 f hf
  obtain ⟨-, -, -, c, hc, hs⟩ := hn
  have he : Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
      (Record.faceContent (entranceWithForms C x wt ops B banks) f) = c := by
    unfold Record.nodeTagged Record.faceContent
    unfold EL at hc
    rw [show ((entranceWithForms C x wt ops B banks).faces.getD f ([], [], 0)) =
      (entranceWithForms C x wt ops B banks).faces.getD f default from rfl, hc]
    rfl
  rw [he]
  obtain ⟨hl, π, hst, ha⟩ := hs 0
  exact ⟨π, hst, ha, hl⟩

end Instance

section Diagram

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

theorem content_linked {f : ℕ} (hf : f < r.faces.length) {x y : ℕ × ℕ}
    (h : LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 x y) :
    Record.WLinked Cat K r (.content f x) (.content f y) := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel _ _ ⟨rfl, hf, hab⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem tgt_letter {c : CExpr P.R.signature} {j : ℕ} {z : ℕ × ℕ} {b : Bool} {ws : WordProgram}
    (h : (runTgt ws c 0)[j]? = some (z, b)) : (BPt.t j).letter ws c 0 = z := by
  simp [BPt.letter, tgtL, List.getD_eq_getElem?_getD, h]

theorem slot_join {f j κ c k : ℕ} (hf : f < r.faces.length) {z : ℕ × ℕ} {b : Bool}
    (hz : (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0)[j]? = some (z, b))
    (hs : (Record.readingSlots Cat r f)[j]? = some (κ, c, k)) :
    Record.WJoin Cat K r (.content f z) (.side κ c k) := ⟨hf, j, b, hz, hs⟩

theorem exists_tgt {c : CExpr P.R.signature} {ws : WordProgram} {j : ℕ} (hj : j < (runTgt ws c 0).length) :
    ∃ z b, (runTgt ws c 0)[j]? = some (z, b) := ⟨_, _, List.getElem?_eq_getElem hj⟩

end Diagram

section Instance2

variable {P : PlusData} {K : RecordKit}
variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ) (Cat : PlusCatalogue P)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-- A target position of an anchored state of a face lies on the run of the end it is paired with. -/
theorem content_tgt_end {r : Record} {f j : ℕ} (hf : f < r.faces.length) {π : BPt → BPt}
    (hst : Strands (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 π)
    (ha : StrandAnchored (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 π)
    {z : ℕ × ℕ} {b : Bool}
    (hz : (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0)[j]? = some (z, b)) :
    ∃ y, π (.t j) = .e y ∧ Record.WEnd Cat K r (.content f y) ∧
      Record.WLinked Cat K r (.content f z) (.content f y) := by
  have hj : j < (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).length :=
    (List.getElem?_eq_some_iff.mp hz).1
  obtain ⟨y, hy⟩ := ha j hj
  have hv := hst.valid (.t j) hj
  rw [hy] at hv
  have hlk := hst.link (.t j) hj
  rw [hy, tgt_letter hz] at hlk
  exact ⟨y, hy, ⟨hf, (endsAt_zero _ y).mp hv⟩, content_linked hf hlk⟩

/-- A letter of the content of a face lies on the run of an end of the content. -/
theorem content_cover {r : Record} {f : ℕ} (hf : f < r.faces.length) {π : BPt → BPt}
    (hst : Strands (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 π)
    (ha : StrandAnchored (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 π)
    {z : ℕ × ℕ} (hz : LetterAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 z) :
    ∃ y, Record.WEnd Cat K r (.content f y) ∧ Record.WLinked Cat K r (.content f z) (.content f y) := by
  obtain ⟨b, hb, hl⟩ := hst.cover z hz
  cases b with
  | e y => exact ⟨y, ⟨hf, (endsAt_zero _ y).mp hb⟩, content_linked hf hl⟩
  | t j =>
    obtain ⟨z', b', hz'⟩ := exists_tgt (ws := Cat.plusProgram r.program) hb
    obtain ⟨y, -, hy, hly⟩ := content_tgt_end Cat hf hst ha hz'
    rw [tgt_letter hz'] at hl
    exact ⟨y, hy, (content_linked hf hl).trans _ _ _ hly⟩

variable (hC : EntranceClassWires C) (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks))
include hC hcov

/-- **Every letter of the diagram of the entrance lies on the run of an end.** -/
theorem entrance_cover : ∀ y, Record.WLetter Cat K (entranceWithForms C x wt ops B banks) y →
    ∃ a, Record.WEnd Cat K (entranceWithForms C x wt ops B banks) a ∧
      Record.WLinked Cat K (entranceWithForms C x wt ops B banks) y a := by
  intro y hy
  cases y with
  | content f z =>
    obtain ⟨hf, hz⟩ := hy
    obtain ⟨d₀, hd₀, hsh, π, hst, ha, hl⟩ := face_state (K := K) (Cat := Cat) (C := C) (x := x) (wt := wt) (ops := ops) (B := B) (banks := banks) hC hcov hf
    obtain ⟨y, hy, hly⟩ := content_cover Cat hf hst ha hz
    exact ⟨_, hy, hly⟩
  | side κ c k =>
    have hy' := hy
    rcases hy with ⟨p, hp, hc, hk⟩ | ⟨p, dd, hp, hc, hk⟩
    · obtain ⟨f, hf, j, hj⟩ := side_read C x wt ops B banks Cat hy'
      obtain ⟨d₀, hd₀, hsh, π, hst, ha, hl⟩ := face_state (K := K) (Cat := Cat) (C := C) (x := x) (wt := wt) (ops := ops) (B := B) (banks := banks) hC hcov hf
      have hjl : j < (runTgt (Cat.plusProgram (entranceWithForms C x wt ops B banks).program)
          (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
            (Record.faceContent (entranceWithForms C x wt ops B banks) f)) 0).length := by
        rw [hl, ← face_len C x wt ops B banks Cat hd₀ hsh]; exact (List.getElem?_eq_some_iff.mp hj).1
      obtain ⟨z, b, hz⟩ := exists_tgt hjl
      obtain ⟨yy, -, hyy, hlyy⟩ := content_tgt_end Cat hf hst ha hz
      exact ⟨_, hyy, (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (slot_join hf hz hj))).trans _ _ _ hlyy⟩
    · obtain ⟨v, rfl, rfl, rfl⟩ := entranceWithForms_readout C x wt ops B banks hp
      exact ⟨.side _ c k, (⟨_, 0, hp, hc, hk, fun ij hij => by simp [Record.readoutPairs] at hij⟩ :
        Record.WEnd Cat K (entranceWithForms C x wt ops B banks) (.side _ c k)), Relation.EqvGen.refl _⟩

/-- **Every end of the diagram of the entrance lies on one run with a second end.** -/
theorem entrance_pair : ∀ a, Record.WEnd Cat K (entranceWithForms C x wt ops B banks) a →
    ∃ b, Record.WEnd Cat K (entranceWithForms C x wt ops B banks) b ∧ b ≠ a ∧
      Record.WLinked Cat K (entranceWithForms C x wt ops B banks) a b := by
  intro a ha
  have across : ∀ (f k : ℕ) (hf : f < (entranceWithForms C x wt ops B banks).faces.length) (π : BPt → BPt),
      Strands (Cat.plusProgram (entranceWithForms C x wt ops B banks).program)
        (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
          (Record.faceContent (entranceWithForms C x wt ops B banks) f)) 0 π →
      StrandAnchored (Cat.plusProgram (entranceWithForms C x wt ops B banks).program)
        (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
          (Record.faceContent (entranceWithForms C x wt ops B banks) f)) 0 π →
      ∀ (z : ℕ × ℕ) (bb : Bool), (runTgt (Cat.plusProgram (entranceWithForms C x wt ops B banks).program)
          (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
            (Record.faceContent (entranceWithForms C x wt ops B banks) f)) 0)[k]? = some (z, bb) →
      ∀ y, π (.e y) = .t k → ∃ b, Record.WEnd Cat K (entranceWithForms C x wt ops B banks) b ∧
        b ≠ .content f y ∧ Record.WLinked Cat K (entranceWithForms C x wt ops B banks) (.content f z) b := by
    intro f k hf π hst ha' z bb hz y hyk
    obtain ⟨d₀, hd₀, hsh, π₀, hst₀, ha₀, hl₀⟩ := face_state (K := K) (Cat := Cat) (C := C) (x := x) (wt := wt)
      (ops := ops) (B := B) (banks := banks) hC hcov hf
    have hk : k < (Record.readingSlots Cat (entranceWithForms C x wt ops B banks) f).length := by
      rw [face_len C x wt ops B banks Cat hd₀ hsh, ← hl₀]; exact (List.getElem?_eq_some_iff.mp hz).1
    obtain ⟨⟨κ, c', kk⟩, hs⟩ : ∃ t, (Record.readingSlots Cat (entranceWithForms C x wt ops B banks) f)[k]? = some t :=
      ⟨_, List.getElem?_eq_getElem hk⟩
    have hj1 := slot_join hf hz hs
    rcases slot_item C x wt ops B banks Cat hd₀ hsh hs with ⟨rfl, p, hp, hkk⟩ | ⟨hc', p, hp, hkk⟩
    · exact ⟨.side κ 2 kk, (⟨p, 0, hp, rfl, hkk, fun ij hij => by simp [Record.readoutPairs] at hij⟩ :
        Record.WEnd Cat K (entranceWithForms C x wt ops B banks) (.side κ 2 kk)), by simp,
        Relation.EqvGen.rel _ _ hj1⟩
    · set L := Record.itemLen Cat (entranceWithForms C x wt ops B banks) p
      have hjoin : Record.WLinked Cat K (entranceWithForms C x wt ops B banks) (.side κ c' kk)
          (.side κ (1 - c') (L - 1 - kk)) := by
        interval_cases c'
        · exact Relation.EqvGen.rel _ _ ⟨rfl, Or.inl ⟨p, hp, rfl, rfl, hkk, rfl⟩⟩
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨rfl, Or.inl ⟨p, hp, rfl, rfl, by omega, by omega⟩⟩)
      have hlet : Record.WLetter Cat K (entranceWithForms C x wt ops B banks) (.side κ (1 - c') (L - 1 - kk)) :=
        Or.inl ⟨p, hp, by omega, by omega⟩
      obtain ⟨f', hf', j', hj'⟩ := side_read C x wt ops B banks Cat hlet
      obtain ⟨d₁, hd₁, hsh₁, π₁, hst₁, ha₁, hl₁⟩ := face_state (K := K) (Cat := Cat) (C := C) (x := x) (wt := wt)
        (ops := ops) (B := B) (banks := banks) hC hcov hf'
      have hj'l : j' < (runTgt (Cat.plusProgram (entranceWithForms C x wt ops B banks).program)
          (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
            (Record.faceContent (entranceWithForms C x wt ops B banks) f')) 0).length := by
        rw [hl₁, ← face_len C x wt ops B banks Cat hd₁ hsh₁]; exact (List.getElem?_eq_some_iff.mp hj').1
      obtain ⟨z', b', hz'⟩ := exists_tgt hj'l
      have hpath : Record.WLinked Cat K (entranceWithForms C x wt ops B banks) (.content f z) (.content f' z') :=
        (Relation.EqvGen.rel _ _ hj1).trans _ _ _ (hjoin.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (slot_join hf' hz' hj'))))
      by_cases hff : f' = f
      · subst hff
        obtain ⟨y', hy', hwy', hly'⟩ := content_tgt_end Cat hf' hst ha' hz'
        refine ⟨_, hwy', fun he => ?_, hpath.trans _ _ _ hly'⟩
        simp only [WPos.content.injEq, true_and] at he
        subst he
        have h1 : π (.e y') = .t j' := by rw [← hy', hst.invol (.t j') hj'l]
        rw [hyk] at h1
        simp only [BPt.t.injEq] at h1
        subst h1
        rw [hs] at hj'
        simp only [Option.some.injEq, Prod.mk.injEq] at hj'
        omega
      · obtain ⟨y', -, hwy', hly'⟩ := content_tgt_end Cat hf' hst₁ ha₁ hz'
        exact ⟨_, hwy', fun he => hff (by simp only [WPos.content.injEq] at he; exact he.1), hpath.trans _ _ _ hly'⟩
  cases a with
  | content f y =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    obtain ⟨d₀, hd₀, hsh, π, hst, ha', hl⟩ := face_state (K := K) (Cat := Cat) (C := C) (x := x) (wt := wt)
      (ops := ops) (B := B) (banks := banks) hC hcov hf
    have hv : (BPt.e (e.1, 0)).Valid (Cat.plusProgram (entranceWithForms C x wt ops B banks).program)
        (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
          (Record.faceContent (entranceWithForms C x wt ops B banks) f)) 0 := (endsAt_zero _ _).mpr ⟨e, he, rfl⟩
    have hlk := hst.link _ hv
    have hne := hst.ne _ hv
    have hvv := hst.valid _ hv
    cases hπ : π (.e (e.1, 0)) with
    | e y' =>
      rw [hπ] at hlk hne hvv
      exact ⟨.content f y', ⟨hf, (endsAt_zero _ _).mp hvv⟩, fun h => hne (by simp at h ⊢; exact h),
        content_linked hf hlk⟩
    | t k =>
      rw [hπ] at hlk hvv
      obtain ⟨z, bb, hz⟩ := exists_tgt hvv
      rw [tgt_letter hz] at hlk
      obtain ⟨b, hb, hba, hlb⟩ := across f k hf π hst ha' z bb hz _ hπ
      exact ⟨b, hb, hba, (content_linked hf hlk).trans _ _ _ hlb⟩
  | side κ c k =>
    have hlet : Record.WLetter Cat K (entranceWithForms C x wt ops B banks) (.side κ c k) := by
      obtain ⟨p, dd, hp, hc, hk, -⟩ := ha
      exact Or.inr ⟨p, dd, hp, hc, hk⟩
    obtain ⟨f, hf, j, hj⟩ := side_read C x wt ops B banks Cat hlet
    obtain ⟨d₀, hd₀, hsh, π, hst, ha', hl⟩ := face_state (K := K) (Cat := Cat) (C := C) (x := x) (wt := wt)
      (ops := ops) (B := B) (banks := banks) hC hcov hf
    have hjl : j < (runTgt (Cat.plusProgram (entranceWithForms C x wt ops B banks).program)
        (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
          (Record.faceContent (entranceWithForms C x wt ops B banks) f)) 0).length := by
      rw [hl, ← face_len C x wt ops B banks Cat hd₀ hsh]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨z, bb, hz⟩ := exists_tgt hjl
    obtain ⟨y, -, hy, hly⟩ := content_tgt_end Cat hf hst ha' hz
    exact ⟨_, hy, by simp, (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (slot_join hf hz hj))).trans _ _ _ hly⟩

end Instance2

end SymPlGH.Paper.Section14Record
