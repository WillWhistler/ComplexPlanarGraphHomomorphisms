module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsFlipFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseDiagram

/-!
# The runs of the shaded doubled leaf in the final digon: the flip before the last retirement (Lemma 14.9(b), proof
of Lemma 14.23)

Before the last retirement of the final digon, the face `W` reads the near sides of the crossings `ps` of the contour
of the closed tree of the hub and the box of that tree their far sides backwards, the passages of the crossings
direct. Exchanging the sides of the crossings `ps` and inverting their passages (`Record.FlipItems`) keeps the runs of
the diagram and gives the record of the last retirement (`Record.slFinal_lastMerge`): so the record after the move
keeps the runs of the diagram (`Record.slFinal_flipMerge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem lookup_isSome_of_mem_sl {l : List (ℕ × Bool)} {κ : ℕ} {v : Bool} (h : (κ, v) ∈ l) :
    (l.lookup κ).isSome := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨k, w⟩ := a
    simp only [List.lookup_cons]
    by_cases hk : κ = k
    · subst hk; simp
    · rw [show (κ == k) = false from by simpa using hk]
      rcases List.mem_cons.mp h with h | h
      · simp only [Prod.mk.injEq] at h; exact absurd h.1 hk
      · exact ih h

theorem mem_of_lookup_isSome_sl {l : List (ℕ × Bool)} {κ : ℕ} (h : (l.lookup κ).isSome) :
    ∃ v, (κ, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨k, w⟩ := a
    simp only [List.lookup_cons] at h
    by_cases hk : κ = k
    · subst hk; exact ⟨w, List.mem_cons_self⟩
    · rw [show (κ == k) = false from by simpa using hk] at h
      obtain ⟨v, hv⟩ := ih h
      exact ⟨v, List.mem_cons_of_mem _ hv⟩

theorem flipItem_near_sl (ps : List (ℕ × ℕ)) :
    (slNearIts ps).map (flipItem (ps.map Prod.fst)) = slFarIts ps := by
  unfold slNearIts slFarIts
  rw [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have : x.1 ∈ ps.map Prod.fst := List.mem_map_of_mem hx
  simp [flipItem, this]

theorem flipItem_far_sl (ps : List (ℕ × ℕ)) :
    (slFarIts ps).map (flipItem (ps.map Prod.fst)) = slNearIts ps := by
  unfold slNearIts slFarIts
  rw [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have : x.1 ∈ ps.map Prod.fst := List.mem_map_of_mem hx
  simp [flipItem, this]

theorem vacPair_flip_nodup (S : List ℕ) {l : List RItem} (h : (l.map RItem.vacPair).Nodup) :
    ((l.map (flipItem S)).map RItem.vacPair).Nodup := by
  set φ : ℕ × Option Bool → ℕ × Option Bool := fun x => (x.1, if x.1 ∈ S then x.2.map (!·) else x.2) with hφ
  have hφφ : ∀ x, φ (φ x) = x := by
    intro x; obtain ⟨k, o⟩ := x
    by_cases hk : k ∈ S <;> simp [hφ, hk, Option.map_map, Function.comp_def]
  have e : (l.map (flipItem S)).map RItem.vacPair = (l.map RItem.vacPair).map φ := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun it _ => ?_
    by_cases hk : it.key ∈ S <;> simp [flipItem, hk, RItem.vacPair, hφ]
  rw [e]
  exact h.map (Function.LeftInverse.injective hφφ)

set_option hygiene false in
local notation "BOX" => slRetBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
  (r.slTh₀ d).contour none (r.slRf₃ ops scale d N)
set_option hygiene false in
local notation "NV" => slRetNV ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
  (r.slTh₀ d).contour none (r.slRf₃ ops scale d N)

set_option maxHeartbeats 1000000 in
/-- **The flip and the last retirement of the final digon keep the runs of the diagram** (see the head of the
file). -/
theorem Record.slFinal_flipMerge (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) {r r' : Record} {d N N' : ℕ} (hop : shadedLeafOpAt ops test scale r d = some r')
    (hf : r.graph.slFinal d = true) (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    {s₀ s : Record} {ps : List (ℕ × ℕ)} (hFl : Record.FlipItems (ps.map Prod.fst) s₀ s)
    (htr : Cat.TransColour) (hp : s₀.program = r'.program) (he : s₀.exprs = r'.exprs)
    (hflen : s₀.faces.length = 2) (F : Record.WrapFacts Cat K s₀)
    (hWL : Cat.WordsListed s₀.program) (hOW : Cat.OldWords s₀.program) (hF : Cat.FlatCat)
    (hcB : Record.faceContent s₀ 0 = (r.slRf₃ ops scale d N).2.node) (hcD : Record.faceContent s₀ 1 = (BOX).2.node)
    (hn₂ : (r.slRf₃ ops scale d N).2.node < (r.slRf₃ ops scale d N).1.exprs.length)
    (hnD : (BOX).2.node < (BOX).1.exprs.length)
    (hps : ps.map Prod.snd = (NV).1)
    (hnVp : ∀ x ∈ ps, x.2 < (NV).2.length) (hcr : ∀ x ∈ ps, (x.1, x.2) ∈ Record.crossingItems s₀)
    {tB tD : List Item} (htB : Record.FaceTrack K s₀ 0 (slNearIts ps) tB)
    (htD : Record.FaceTrack K s₀ 1 (slFarIts ps).reverse tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems s₀ → (κ, p') ∈ Record.crossingItems s₀ → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems s₀ → ∃ v, (Record.crossingInvs s₀).lookup κ = some v)
    (hkeys : (ps.map Prod.fst).Nodup)
    (hinvF : ∀ x ∈ ps, (Record.crossingInvs s₀).lookup x.1 = some false)
    (hnd : ((slNearIts ps ++ (slFarIts ps).reverse).map RItem.vacPair).Nodup)
    (keyed : ∀ fx, (fx = 0 ∨ fx = 1) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat s₀ fx)[j]? = some (κ, c, k) → j = b + k)
    (tgtCov : ∀ fx, (fx = 0 ∨ fx = 1) → ∀ q < s₀.program.length,
      TgtCover Cat s₀.program (Record.nodeTagged Cat K s₀ (Record.faceContent s₀ fx))
        (if fx = 0 then Cat.ports s₀.program tB else Cat.ports s₀.program tD) (Cat.flatAddr s₀.program q))
    (hcrK : ∀ κ p, (κ, p) ∈ Record.crossingItems s₀ → κ ∈ ps.map Prod.fst)
    (hinvK : ∀ κ v, (κ, v) ∈ Record.crossingInvs s₀ → κ ∈ ps.map Prod.fst)
    (hrd : Record.readoutItems s₀ = [])
    (hcodes : ∀ fx fx', (fx = 0 ∨ fx = 1) → (fx' = 0 ∨ fx' = 1) →
      ∀ e ∈ markers (Record.nodeTagged Cat K s₀ (Record.faceContent s₀ fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K s₀ (Record.faceContent s₀ fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e')
    (hroots : ∀ p ∈ Record.itemNodes s₀, ∃ p₀ ∈ s₀.exprs.flatMap ENode.portRoots, ProgReach s₀.program p₀ p)
    (hr : PlusRunInvW Cat K s₀) : PlusRunInvW Cat K r' := by
  set S := ps.map Prod.fst with hS
  have hpp := hFl.program
  have hee := hFl.exprs
  have hlen : s.faces.length = s₀.faces.length := by rw [hFl.faces, List.length_map]
  have hcon : ∀ f, Record.faceContent s f = Record.faceContent s₀ f := hFl.same.content
  have hread : ∀ f, Record.faceReading (s.faces.getD f ([], [], 0)) =
      (Record.faceReading (s₀.faces.getD f ([], [], 0))).map (flipItem S) := by
    intro f; rw [hFl.face_getD, faceReading_mapItems]
  have hnt : Record.nodeTagged Cat K s = Record.nodeTagged Cat K s₀ := nodeTagged_congr hpp hee
  have hall : s.allItems = s₀.allItems.map (flipItem S) := by
    unfold Record.allItems
    rw [hFl.faces, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun f _ => ?_
    simp [List.map_flatten]
  have hS' : ∀ it ∈ s₀.allItems, it.key ∈ S → it.side.isSome →
      ((Record.crossingInvs s₀).lookup it.key).isSome := by
    intro it _ hk _
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp hk
    rw [← ex, hinvF x hx]; rfl
  have F' := hFl.wrapFacts F hS'
  have hiw : ∀ it, it.key ∈ S → s.itemWord (flipItem S it) = s₀.itemWord it := fun it hk =>
    hFl.itemWord it (fun _ _ => by
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp hk
      rw [← ex, hinvF x hx]; rfl)
  have hlk : ∀ κ, ((Record.crossingInvs s).lookup κ).isSome ↔ ((Record.crossingInvs s₀).lookup κ).isSome := by
    intro κ; rw [hFl.invs κ]; cases (Record.crossingInvs s₀).lookup κ <;> simp
  have track : ∀ (f : ℕ) (A : List RItem) (t : List Item), (∀ it ∈ A, it.key ∈ S) →
      Record.FaceTrack K s₀ f A t → Record.FaceTrack K s f (A.map (flipItem S)) t := by
    intro f A t hA ht
    refine ⟨by rw [hlen]; exact ht.fi_lt, by rw [hread, ht.reading], ?_, ?_, vacPair_flip_nodup S ht.keyed⟩
    · rw [hcon, exprLegs_congr hpp hee]; exact ht.legs
    · rw [hpp, ht.words, List.flatMap_map]
      exact List.flatMap_congr fun it hit => (hiw it (hA it hit)).symm
  have hAn : ∀ it ∈ slNearIts ps, it.key ∈ S := by
    intro it hit; unfold slNearIts at hit; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit; exact List.mem_map_of_mem hx
  have hAf : ∀ it ∈ (slFarIts ps).reverse, it.key ∈ S := by
    intro it hit; unfold slFarIts at hit; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hit)
    exact List.mem_map_of_mem hx
  have htB' := track 0 _ tB hAn htB
  rw [flipItem_near_sl] at htB'
  have htD' := track 1 _ tD hAf htD
  rw [List.map_reverse, flipItem_far_sl] at htD'
  have hnd' : ((slFarIts ps ++ (slNearIts ps).reverse).map RItem.vacPair).Nodup := by
    have := vacPair_flip_nodup S hnd
    rwa [List.map_append, flipItem_near_sl, List.map_reverse, flipItem_far_sl] at this
  have hrd' : Record.readoutItems s = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
      have := (hFl.readouts x).mp hx; rw [hrd] at this; simp at this
  refine Record.slFinal_lastMerge ops test scale hop hf hN hN' (s := s) htr (by rw [hpp, hp]) (by rw [hee, he])
    (by rw [hlen, hflen]) (by rw [hpp]; exact hWL) (by rw [hpp]; exact hOW) F'.typed F'.covered hF F'.backward
    (by rw [hcon]; exact hcB) (by rw [hcon]; exact hcD) hn₂ hnD hps hnVp
    (fun x hx => (hFl.crossings _).mpr (hcr x hx)) htB' htD'
    (fun κ p p' h₁ h₂ => hcu κ p p' ((hFl.crossings _).mp h₁) ((hFl.crossings _).mp h₂))
    (fun κ p h₁ => Option.isSome_iff_exists.mp ((hlk κ).mpr (Option.isSome_iff_exists.mpr
      (hinv κ p ((hFl.crossings _).mp h₁)))))
    (fun κ p h₁ => by rw [hpp]; exact F.crossLt κ p ((hFl.crossings _).mp h₁)) hkeys
    (fun x hx => by rw [hFl.invs, hinvF x hx]; simp [List.mem_map_of_mem (f := Prod.fst) hx, hS]) hnd' F'.cover
    ?keyed ?tgt (fun κ p h₁ => hcrK κ p ((hFl.crossings _).mp h₁))
    (fun κ v h₁ => by
      obtain ⟨v', hv'⟩ := mem_of_lookup_isSome_sl ((hlk κ).mp (lookup_isSome_of_mem_sl h₁))
      exact hinvK κ v' hv')
    hrd' ?codes ?roots ((hFl.runLink (Cat := Cat) (K := K)).plusRunInvW hr)
  case keyed =>
    intro fx hfx κ c
    obtain ⟨b, hb⟩ := keyed fx hfx κ (flipSideCode S κ c)
    refine ⟨b, fun j k hj => hb j k ?_⟩
    rw [hFl.readingSlots (Cat := Cat) fx, List.getElem?_map] at hj
    cases hx : (Record.readingSlots Cat s₀ fx)[j]? with
    | none => rw [hx] at hj; cases hj
    | some x =>
      rw [hx] at hj
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨h1, h2, h3⟩ := hj
      obtain ⟨x1, x2, x3⟩ := x
      simp only at h1 h2 h3
      subst h1 h3
      rw [← h2, flipCode_flipCode]
  case tgt =>
    intro fx hfx q hq
    rw [hpp, hnt, hcon]
    exact tgtCov fx hfx q (by rw [← hpp]; exact hq)
  case codes =>
    intro fx fx' h1 h2 e he' e' he'' hee'
    rw [hnt, hcon] at he' he''
    exact hcodes fx fx' h1 h2 e he' e' he'' hee'
  case roots =>
    intro p hp'
    rw [hee, hpp]
    refine hroots p ?_
    rcases mem_itemNodes.mp hp' with h₁ | ⟨κ, h₁⟩ | ⟨κ, d', h₁⟩
    · rw [hall, List.map_map] at h₁
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h₁
      exact mem_itemNodes.mpr (.inl (List.mem_map.mpr ⟨it, hit, by simp⟩))
    · exact mem_itemNodes.mpr (.inr (.inl ⟨κ, (hFl.crossings _).mp h₁⟩))
    · exact mem_itemNodes.mpr (.inr (.inr ⟨κ, d', (hFl.readouts _).mp h₁⟩))

end SymPlGH.Paper.Section14Record
