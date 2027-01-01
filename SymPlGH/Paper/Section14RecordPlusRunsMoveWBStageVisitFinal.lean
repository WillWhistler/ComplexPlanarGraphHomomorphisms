module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitKeySwap
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageFlip
public import SymPlGH.Paper.Section14RecordPlusRunsGrowSame

/-!
# The end of the visit, followed (Lemma 14.40)

At the end of the row of the visit of the unshaded bigon (Theorem 14.10, `The diagram`) every cup is placed, the
crossing of the block starting at the visit `a` has the key of the visit `a`, but `κQ` for the first visit, and all
the new crossings take the passage. The record `R` after the visit has the crossing of the first visit under its own
key, and the crossings on the legs of the visited corners that are no roots take the inverse passage, with their sides
exchanged. Let `s₂` be the record `R` with the crossings of these keys `S` read by the passage and the sides of their
items exchanged (`Record.unflipAll`). From the end of the row, the forms set to those of `R` (a record with the same
diagram), the transposition of `κQ` and the key of the first visit is a renaming of the keys (`Record.VisitKeySwap`) to
`s₂`, and the exchange of the sides of the keys `S` (`Record.FlipItems`) leads to `R`. So `R` keeps the runs of the
diagram and the cover of the faces (`visit_end`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem flipItem_twice (S : List ℕ) (it : RItem) : flipItem S (flipItem S it) = it := by
  obtain ⟨κ, sd, p⟩ := it
  unfold flipItem
  by_cases h : κ ∈ S
  · simp only [if_pos h]; cases sd <;> simp
  · simp only [if_neg h]

/-- The crossings of the keys `S` read by the passage on the node `Q`, the trees only. -/
def Record.unflipTrees (R : Record) (S : List ℕ) (Q : ℕ) : Record := S.foldl (fun t κ => t.renameKey κ Q) R

/-- **The record `R` with the crossings of the keys `S` read by the passage and the sides of their items
exchanged.** -/
def Record.unflipAll (R : Record) (S : List ℕ) (Q : ℕ) : Record :=
  { R.unflipTrees S Q with faces := R.faces.map fun f => (f.1, f.2.1.map (List.map (flipItem S)), f.2.2) }

/-- A crossing renamed for the keys `S`. -/
def flipKNs (S : List ℕ) (Q : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := if x.1 ∈ S then (x.1, Q) else x

/-- A passage made direct for the keys `S`. -/
def flipKIs (S : List ℕ) (x : ℕ × Bool) : ℕ × Bool := if x.1 ∈ S then (x.1, false) else x

theorem unflipTrees_facts (Q : ℕ) : ∀ (S : List ℕ) (R : Record),
    (R.unflipTrees S Q).program = R.program ∧ (R.unflipTrees S Q).exprs = R.exprs ∧
    (R.unflipTrees S Q).forms = R.forms ∧
    Record.crossingItems (R.unflipTrees S Q) = (Record.crossingItems R).map (flipKNs S Q) ∧
    Record.crossingInvs (R.unflipTrees S Q) = (Record.crossingInvs R).map (flipKIs S) ∧
    Record.readoutItems (R.unflipTrees S Q) = Record.readoutItems R
  | [], R => by
    refine ⟨rfl, rfl, rfl, ?_, ?_, rfl⟩
    · show Record.crossingItems R = _
      conv_lhs => rw [← List.map_id (Record.crossingItems R)]
      exact List.map_congr_left fun x _ => by simp [flipKNs]
    · show Record.crossingInvs R = _
      conv_lhs => rw [← List.map_id (Record.crossingInvs R)]
      exact List.map_congr_left fun x _ => by simp [flipKIs]
  | κ :: S, R => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := unflipTrees_facts Q S (R.renameKey κ Q)
    have e : R.unflipTrees (κ :: S) Q = (R.renameKey κ Q).unflipTrees S Q := rfl
    rw [e]
    refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
    · rw [h4, Record.crossingItems_renameKey, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp, flipKN, flipKNs, List.mem_cons]
      by_cases hx : x.1 = κ
      · simp [hx]
      · simp [hx]
    · rw [h5, Record.crossingInvs_renameKey, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp, flipKI, flipKIs, List.mem_cons]
      by_cases hx : x.1 = κ
      · simp [hx]
      · simp [hx]
    · rw [h6, Record.readoutItems_renameKey]

theorem lookup_map_flipKIs (S : List ℕ) (κ : ℕ) : ∀ l : List (ℕ × Bool),
    (l.map (flipKIs S)).lookup κ = if κ ∈ S then (l.lookup κ).map fun _ => false else l.lookup κ
  | [] => by simp [List.lookup]
  | (a, b) :: l => by
    have ih := lookup_map_flipKIs S κ l
    by_cases hk : κ = a
    · subst hk
      by_cases hS : κ ∈ S <;> simp [List.lookup, flipKIs, hS]
    · have h1 : (κ == a) = false := by simpa using hk
      have hfa : (flipKIs S (a, b)).1 = a := by unfold flipKIs; split_ifs <;> rfl
      simp only [List.map_cons, List.lookup]
      rw [show (κ == (flipKIs S (a, b)).1) = false by rw [hfa]; exact h1]
      simp only [h1, ih]

section End

variable {R s : Record} {S : List ℕ} {Q : ℕ} {π : ℕ → ℕ}

/-- **The exchange of the sides from the unflipped record to `R`.** -/
theorem unflipAll_flip (hnode : ∀ κ p, (κ, p) ∈ Record.crossingItems R → κ ∈ S → p = Q)
    (hinv : ∀ κ ∈ S, (Record.crossingInvs R).lookup κ = some true) :
    Record.FlipItems S (R.unflipAll S Q) R := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := unflipTrees_facts Q S R
  refine ⟨h1.symm, h2.symm, h3.symm, ?_, fun x => ?_, fun x => ?_, fun κ => ?_⟩
  · show R.faces = (R.faces.map _).map _
    rw [List.map_map]
    conv_lhs => rw [← List.map_id R.faces]
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp, List.map_map, id]
    have : (List.map (flipItem S) ∘ List.map (flipItem S)) = id := by
      funext l
      simp only [Function.comp, List.map_map, id]
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun it _ => flipItem_twice S it
    rw [this, List.map_id]
  · show x ∈ Record.crossingItems R ↔ x ∈ Record.crossingItems (R.unflipTrees S Q)
    rw [h4]
    constructor
    · intro hx
      refine List.mem_map.mpr ⟨x, hx, ?_⟩
      unfold flipKNs; split_ifs with h
      · rw [← hnode x.1 x.2 hx h]
      · rfl
    · intro hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      unfold flipKNs; split_ifs with h
      · rw [← hnode y.1 y.2 hy h]; exact hy
      · exact hy
  · show x ∈ Record.readoutItems R ↔ x ∈ Record.readoutItems (R.unflipTrees S Q)
    rw [h6]
  · show (Record.crossingInvs R).lookup κ =
      ((Record.crossingInvs (R.unflipTrees S Q)).lookup κ).map fun inv => if κ ∈ S then !inv else inv
    rw [h5, lookup_map_flipKIs]
    by_cases hκ : κ ∈ S
    · rw [if_pos hκ, hinv κ hκ]; simp [hκ]
    · rw [if_neg hκ]; cases (Record.crossingInvs R).lookup κ <;> simp [hκ]

theorem unflipAll_faceReading (f : ℕ) :
    Record.faceReading ((R.unflipAll S Q).faces.getD f ([], [], 0)) =
      (Record.faceReading (R.faces.getD f ([], [], 0))).map (flipItem S) := by
  show Record.faceReading ((R.faces.map _).getD f ([], [], 0)) = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases R.faces[f]? with
  | none => rfl
  | some g => simp [Record.faceReading, List.map_flatten, List.map_reverse]

/-- **The end of the visit** (see the head of the file): from a record with the program, expressions and contents of
`R`, whose readings read those of `R` up to the transposition `π` of keys and the exchange of the sides of `S`, with
the crossings, passages and readout leaves of `R` so renamed, the runs of the diagram and the cover of the faces pass
to `R`. -/
theorem visit_end (hπ : ∀ κ, π (π κ) = κ) (hr : PlusRunInvW Cat K s) (hc : FaceCover Cat K s)
    (hp : s.program = R.program) (he : s.exprs = R.exprs) (hlen : s.faces.length = R.faces.length)
    (hct : ∀ f, Record.faceContent s f = Record.faceContent R f)
    (hslots : ∀ f, Record.readingSlots Cat (R.unflipAll S Q) f =
      (Record.readingSlots Cat s f).map fun x => (π x.1, x.2.1, x.2.2))
    (hcross : ∀ κ p, (π κ, p) ∈ Record.crossingItems R ↔ (κ, p) ∈ Record.crossingItems s)
    (hread : ∀ κ p d, (π κ, p, d) ∈ Record.readoutItems R ↔ (κ, p, d) ∈ Record.readoutItems s)
    (hlook : ∀ κ, (if π κ ∈ S then ((Record.crossingInvs R).lookup (π κ)).map (fun _ => false)
      else (Record.crossingInvs R).lookup (π κ)) = (Record.crossingInvs s).lookup κ)
    (hnodes : ∀ q, q ∈ Record.itemNodes R ↔ q ∈ Record.itemNodes s)
    (hnode : ∀ κ p, (κ, p) ∈ Record.crossingItems R → κ ∈ S → p = Q)
    (hinv : ∀ κ ∈ S, (Record.crossingInvs R).lookup κ = some true) :
    PlusRunInvW Cat K R ∧ FaceCover Cat K R := by
  set s₁ : Record := { s with forms := R.forms } with hs₁
  have hSD : Record.SameDiagram Cat K s s₁ :=
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl, fun _ h => h⟩
  have hr₁ := (Record.RunLink.same hSD).plusRunInvW hr
  have hc₁ : FaceCover Cat K s₁ := hSD.face_cover (fun _ => rfl) hc
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := unflipTrees_facts Q S R
  set s₂ := R.unflipAll S Q with hs₂
  have hp₂ : s₂.program = R.program := u1
  have he₂ : s₂.exprs = R.exprs := u2
  have hcr₂ : Record.crossingItems s₂ = (Record.crossingItems R).map (flipKNs S Q) := u4
  have hinv₂ : Record.crossingInvs s₂ = (Record.crossingInvs R).map (flipKIs S) := u5
  have hrd₂ : Record.readoutItems s₂ = Record.readoutItems R := u6
  have hmem₂ : ∀ x, x ∈ Record.crossingItems s₂ ↔ x ∈ Record.crossingItems R :=
    fun x => ((unflipAll_flip hnode hinv).crossings x).symm
  have hKS : Record.VisitKeySwap Cat K π s₁ s₂ := by
    refine ⟨hπ, ⟨hp₂.trans hp.symm, he₂.trans he.symm, ?_, fun f => ?_, u3⟩, hslots, fun κ p => ?_,
      fun κ p d => ?_, fun κ c => ?_, fun q => ?_⟩
    · show (R.faces.map _).length = s.faces.length; rw [List.length_map, hlen]
    · show ((R.faces.map _).getD f ([], [], 0)).2.2 = Record.faceContent s f
      rw [hct f, List.getD_eq_getElem?_getD, List.getElem?_map]
      unfold Record.faceContent; rw [List.getD_eq_getElem?_getD]
      cases R.faces[f]? <;> rfl
    · rw [hmem₂]; exact hcross κ p
    · rw [hrd₂]; exact hread κ p d
    · unfold Record.sideDual
      rw [hinv₂, lookup_map_flipKIs, show Record.crossingInvs s₁ = Record.crossingInvs s from rfl, ← hlook κ]
    · refine sharedLeaf_congr (hp₂.trans hp.symm) (he₂.trans he.symm) (fun q' => ?_) q
      have hall : s₂.allItems.map RItem.node = R.allItems.map RItem.node := by
        unfold Record.allItems
        show ((R.faces.map _).flatMap _).map _ = _
        simp only [List.flatMap_map, List.map_flatMap, List.map_flatten, List.map_map]
        congr 1; funext F; congr 1
        apply List.map_congr_left; intro its _
        rw [Function.comp_apply, List.map_map]
        apply List.map_congr_left; intro it _
        simp only [Function.comp, flipItem_node]
      have hR : q' ∈ Record.itemNodes s₂ ↔ q' ∈ Record.itemNodes R := by
        rw [mem_itemNodes, mem_itemNodes, hall, hrd₂]
        refine or_congr Iff.rfl (or_congr ?_ Iff.rfl)
        exact ⟨fun ⟨κ, hκ⟩ => ⟨κ, (hmem₂ _).mp hκ⟩, fun ⟨κ, hκ⟩ => ⟨κ, (hmem₂ _).mpr hκ⟩⟩
      rw [hR, hnodes]
  have hr₂ := hKS.runLink.plusRunInvW hr₁
  have hc₂ := hKS.face_cover hc₁
  have hFI := unflipAll_flip (Q := Q) hnode hinv
  refine ⟨(Record.FlipItems.runLink (Cat := Cat) (K := K) hFI).plusRunInvW hr₂, ?_⟩
  refine faceCover_of_same hFI.same (fun x => (x.1, flipSideCode S x.1 x.2.1, x.2.2)) ?_
    (fun f => hFI.readingSlots (Cat := Cat) f) hc₂
  intro q _ _ κ c sd hso
  exact ⟨κ, flipSideCode S κ c, sd,
    (hFI.side_block (Cat := Cat) (K := K) (q := q) (κ := κ) (c := c) (off := sd.1) (rev := sd.2)).mpr hso,
    fun _ _ => rfl⟩

end End

end SymPlGH.Paper.Section14Record
