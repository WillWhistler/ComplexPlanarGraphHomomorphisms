module

public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverNormStub

/-!
# The cover of the faces from the faces of another record (proof of Lemma 14.23)

The cover of the faces is a property of each face: at a face whose content has an expansion, an occurrence in a port
of the target stands at a side of its reading or at the target of its own content. So a record whose faces are faces
of another record, with the same readings and the same expansions of their contents, and whose sides read by the
readings carry the occurrences of the other record, keeps the cover of the faces (`faceCover_ofFaces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **The cover of one face**: the clause of `FaceCover` at the face `f`. -/
def FaceCoverAt (r : Record) (f : ℕ) : Prop :=
  ∀ t : List Item, r.exprLegs K (Record.faceContent r f) = some ([], t) →
    Record.SlotOcc Cat K r (Cat.ports r.program t) (Record.readingSlots Cat r f)
      ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map (WPos.content f))

theorem faceCover_iff_at (r : Record) : FaceCover Cat K r ↔ ∀ f < r.faces.length, FaceCoverAt (Cat := Cat) (K := K) r f :=
  Iff.rfl

/-- **A face of a record that is a face of another record is covered**: the face `f` is the face `ι` of `r`, with the
same reading and the same expansion of its content, and the sides read by its reading carry the occurrences of
`r`. -/
theorem faceCoverAt_ofFace {r r' : Record} (hp : r'.program = r.program) {f ι : ℕ} (hf : f < r'.faces.length)
    (hlt : ι < r.faces.length)
    (hread : (r'.faces.getD f ([], [], 0)).2.1 = (r.faces.getD ι ([], [], 0)).2.1)
    (htag : Record.nodeTagged Cat K r' (Record.faceContent r' f) = Record.nodeTagged Cat K r (Record.faceContent r ι))
    (hlegs : r'.exprLegs K (Record.faceContent r' f) = r.exprLegs K (Record.faceContent r ι))
    (hside : ∀ q κ c sd, Record.SideOcc Cat r q κ c sd →
      (∃ its ∈ (r'.faces.getD f ([], [], 0)).2.1, ∃ it ∈ its, it.key = κ) → Record.SideOcc Cat r' q κ c sd)
    (h : FaceCover Cat K r) : FaceCoverAt (Cat := Cat) (K := K) r' f := by
  have eI : Record.itemLen Cat r' = Record.itemLen Cat r := by funext q; unfold Record.itemLen; rw [hp]
  intro t ht
  have hS : Record.readingSlots Cat r' f = Record.readingSlots Cat r ι := by
    unfold Record.readingSlots Record.faceReading; rw [hread, eI]
  rw [hlegs] at ht
  obtain ⟨h1, h2, h3⟩ := h ι hlt t ht
  rw [hS, htag, hp]
  refine ⟨by rw [hp]; exact h1, by rw [List.length_map]; rw [List.length_map] at h2; exact h2,
    fun q hq hpos L w R hW kd hkd => ?_⟩
  simp only [hp] at hq hkd ⊢
  rw [eI] at hpos ⊢
  rcases h3 q hq hpos L w R hW kd hkd with ⟨κ, c, sd, hs, hS'⟩ | ⟨g, X, hX, hT⟩
  · refine .inl ⟨κ, c, sd, hside q κ c sd hs ?_, hS'⟩
    have hm := List.mem_of_getElem? (hS ▸ hS' 0 hpos)
    unfold Record.readingSlots at hm
    obtain ⟨it, hit, hs₁⟩ := List.mem_flatMap.mp hm
    obtain ⟨k, -, e⟩ := List.mem_map.mp hs₁
    simp only [Record.faceReading, List.mem_flatten, List.mem_reverse] at hit
    obtain ⟨its, hits, hin⟩ := hit
    exact ⟨its, hits, it, hin, congrArg Prod.fst e⟩
  · have h0 := hT 0 hpos
    rw [List.getElem?_map] at h0
    obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.mp h0
    simp only [Record.wLetter, WPos.content.injEq] at hy'
    obtain ⟨rfl, -⟩ := hy'
    refine .inr ⟨f, X, ⟨hf, ?_⟩, fun p hp' => ?_⟩
    · rw [htag, hp]; exact hX.2
    · have hp1 := hT p hp'
      rw [List.getElem?_map] at hp1 ⊢
      obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.mp hp1
      simp only [Record.wLetter, WPos.content.injEq] at hy'
      rw [hy, Option.map_some]
      simp only [Record.wLetter, hp, hy'.2]

/-- **A record whose faces are faces of another record keeps the cover of the faces**: the face `f` is the face
`ι f` of `r`, with the same reading and the same expansion of its content, and the sides read by the readings carry
the occurrences of `r`. -/
theorem faceCover_ofFaces {r r' : Record} (hp : r'.program = r.program) (ι : ℕ → ℕ)
    (hlt : ∀ f < r'.faces.length, ι f < r.faces.length)
    (hread : ∀ f < r'.faces.length, (r'.faces.getD f ([], [], 0)).2.1 = (r.faces.getD (ι f) ([], [], 0)).2.1)
    (htag : ∀ f < r'.faces.length, Record.nodeTagged Cat K r' (Record.faceContent r' f) =
      Record.nodeTagged Cat K r (Record.faceContent r (ι f)))
    (hlegs : ∀ f < r'.faces.length, r'.exprLegs K (Record.faceContent r' f) = r.exprLegs K (Record.faceContent r (ι f)))
    (hside : ∀ q κ c sd, Record.SideOcc Cat r q κ c sd →
      (∃ g ∈ r'.faces, ∃ its ∈ g.2.1, ∃ it ∈ its, it.key = κ) → Record.SideOcc Cat r' q κ c sd)
    (h : FaceCover Cat K r) : FaceCover Cat K r' := by
  have eI : Record.itemLen Cat r' = Record.itemLen Cat r := by funext q; unfold Record.itemLen; rw [hp]
  intro f hf t ht
  have hS : Record.readingSlots Cat r' f = Record.readingSlots Cat r (ι f) := by
    unfold Record.readingSlots Record.faceReading; rw [hread f hf, eI]
  rw [hlegs f hf] at ht
  obtain ⟨h1, h2, h3⟩ := h (ι f) (hlt f hf) t ht
  rw [hS, htag f hf, hp]
  refine ⟨by rw [hp]; exact h1, by rw [List.length_map]; rw [List.length_map] at h2; exact h2,
    fun q hq hpos L w R hW kd hkd => ?_⟩
  simp only [hp] at hq hkd ⊢
  rw [eI] at hpos ⊢
  rcases h3 q hq hpos L w R hW kd hkd with ⟨κ, c, sd, hs, hS'⟩ | ⟨g, X, hX, hT⟩
  · refine .inl ⟨κ, c, sd, hside q κ c sd hs ?_, hS'⟩
    obtain ⟨g, hg, its, hits, it, hit, e⟩ := Record.readingSlots_key (hS ▸ hS' 0 hpos)
    exact ⟨g, hg, its, hits, it, hit, e⟩
  · have h0 := hT 0 hpos
    rw [List.getElem?_map] at h0
    obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.mp h0
    simp only [Record.wLetter, WPos.content.injEq] at hy'
    obtain ⟨rfl, -⟩ := hy'
    refine .inr ⟨f, X, ⟨hf, ?_⟩, fun p hp' => ?_⟩
    · rw [htag f hf, hp]; exact hX.2
    · have hp1 := hT p hp'
      rw [List.getElem?_map] at hp1 ⊢
      obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.mp hp1
      simp only [Record.wLetter, WPos.content.injEq] at hy'
      rw [hy, Option.map_some]
      simp only [Record.wLetter, hp, hy'.2]

/-- **A face of a record that is a face of another record with its reading renamed is covered**: the face `f` is the
face `ι` of `r`, its reading renamed by `τ`, with the same expansion of its content; every occurrence at a side read
by the face `ι` is an occurrence at the renamed side. -/
theorem faceCoverAt_ofFaceMap {r r' : Record} (hp : r'.program = r.program) (τ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) {f ι : ℕ}
    (hf : f < r'.faces.length) (hlt : ι < r.faces.length)
    (hread : Record.readingSlots Cat r' f = (Record.readingSlots Cat r ι).map τ)
    (htag : Record.nodeTagged Cat K r' (Record.faceContent r' f) = Record.nodeTagged Cat K r (Record.faceContent r ι))
    (hlegs : r'.exprLegs K (Record.faceContent r' f) = r.exprLegs K (Record.faceContent r ι))
    (hside : ∀ q κ c sd, Record.SideOcc Cat r q κ c sd →
      (∃ its ∈ (r.faces.getD ι ([], [], 0)).2.1, ∃ it ∈ its, it.key = κ) → ∃ κ' c' sd',
        Record.SideOcc Cat r' q κ' c' sd' ∧ ∀ p < Record.itemLen Cat r q,
          τ (κ, c, occPos (Record.itemLen Cat r q) sd p) = (κ', c', occPos (Record.itemLen Cat r q) sd' p))
    (h : FaceCover Cat K r) : FaceCoverAt (Cat := Cat) (K := K) r' f := by
  have eI : Record.itemLen Cat r' = Record.itemLen Cat r := by funext q; unfold Record.itemLen; rw [hp]
  intro t ht
  rw [hlegs] at ht
  obtain ⟨h1, h2, h3⟩ := h ι hlt t ht
  rw [hread, htag, hp]
  refine ⟨by rw [List.length_map, hp]; exact h1,
    by rw [List.length_map, List.length_map]; rw [List.length_map] at h2; exact h2,
    fun q hq hpos L w R hW kd hkd => ?_⟩
  simp only [hp] at hq hkd ⊢
  rw [eI] at hpos ⊢
  rcases h3 q hq hpos L w R hW kd hkd with ⟨κ, c, sd, hs, hS'⟩ | ⟨g, X, hX, hT⟩
  · have hread' : ∃ its ∈ (r.faces.getD ι ([], [], 0)).2.1, ∃ it ∈ its, it.key = κ := by
      have hm := List.mem_of_getElem? (hS' 0 hpos)
      unfold Record.readingSlots at hm
      obtain ⟨it, hit, hs₁⟩ := List.mem_flatMap.mp hm
      obtain ⟨k, -, e⟩ := List.mem_map.mp hs₁
      simp only [Record.faceReading, List.mem_flatten, List.mem_reverse] at hit
      obtain ⟨its, hits, hin⟩ := hit
      exact ⟨its, hits, it, hin, congrArg Prod.fst e⟩
    obtain ⟨κ', c', sd', hs', hτ⟩ := hside q κ c sd hs hread'
    refine .inl ⟨κ', c', sd', hs', fun p hp' => ?_⟩
    rw [List.getElem?_map, hS' p hp', Option.map_some, hτ p hp']
  · have h0 := hT 0 hpos
    rw [List.getElem?_map] at h0
    obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.mp h0
    simp only [Record.wLetter, WPos.content.injEq] at hy'
    obtain ⟨rfl, -⟩ := hy'
    refine .inr ⟨f, X, ⟨hf, ?_⟩, fun p hp' => ?_⟩
    · rw [htag, hp]; exact hX.2
    · have hp1 := hT p hp'
      rw [List.getElem?_map] at hp1 ⊢
      obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.mp hp1
      simp only [Record.wLetter, WPos.content.injEq] at hy'
      rw [hy, Option.map_some]
      simp only [Record.wLetter, hp, hy'.2]

end SymPlGH.Paper.Section14Record
