module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesOne
public import SymPlGH.Paper.Section14RecordMoveWBTermVacCanonReads

/-!
# The unshaded bigon on records: a face the vacuum step does not touch (Theorem 14.10, `The content`)

A face of the record that holds neither the dart of `φ i` whose entry ends with the near side of the crossing above
the leaf of `Q`, nor `kb`, keeps its items (`vacFaceOf_untouched`) and the legs of its reading
(`vac_readingLegs_untouched`); the face of the state keeps its reading, and its map read by names is the old map,
which is the old content (`vac_faceMatch_untouched`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The items of a face that the step does not touch are kept.** -/
theorem vacFaceOf_untouched {r : Record} {i : ℕ} {f : List ℕ × List (List RItem) × ℕ}
    (hC : ∀ κ p inv, r.vacCross i = some (κ, p, inv) → ∀ it ∈ f.2.1.flatten, it.key ≠ κ)
    (hN : r.vacCross i = none → r.graph.vacPhi i ∉ f.1 ∧ r.graph.vacBeyond i ∉ f.1) :
    (r.vacFaceOf i f).2.1 = f.2.1 := by
  rcases hcx : r.vacCross i with _ | ⟨κ, p, inv⟩
  · rw [vacFaceOf_none hcx]
    obtain ⟨h₁, h₂⟩ := hN hcx
    simp [vacInsert, h₁, h₂]
  · rw [vacFaceOf_some hcx]
    simp only
    conv_rhs => rw [← List.map_id f.2.1]
    refine List.map_congr_left fun E hE => ?_
    conv_rhs => rw [← List.map_id E]
    refine List.map_congr_left fun it hit => ?_
    simp [RItem.vacRename, hC κ p inv hcx it (List.mem_flatten.mpr ⟨E, hE, hit⟩)]

/-- **The legs of the reading of an untouched face are kept**, in any record whose program agrees with that after
`Record.vacTrees`. -/
theorem vac_readingLegs_untouched {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}
    {f : List ℕ × List (List RItem) × ℕ} (hold : ∀ it ∈ f.2.1.flatten, VacOld r it)
    {r' : Record} (hr' : ∀ q < (r.vacTrees i M).program.length, r'.program.word q = (r.vacTrees i M).program.word q)
    (c' : ℕ) :
    readingLegs r'.program (vacNm r nm i a₁ a₂) (Record.faceReading (f.1, f.2.1, c')) =
      readingLegs r.program nm (Record.faceReading f) := by
  have hmem : ∀ it ∈ Record.faceReading (f.1, f.2.1, c'), VacOld r it := fun it hit => by
    unfold Record.faceReading at hit
    rw [List.mem_flatten] at hit
    obtain ⟨E, hE, hit⟩ := hit
    exact hold it (List.mem_flatten.mpr ⟨E, List.mem_reverse.mp hE, hit⟩)
  rw [readingLegs_congr_prog _ fun it hit => hr' _ (by
      rw [vacTrees_program, List.length_append]; have := (hmem it hit).2; omega),
    vac_readingLegs_old hmem]
  rfl

/-- The items of the entries of a face are the entries of its darts. -/
theorem vac_mem_entries {r : Record} {Dt : Type} {e : Dt ≃ Fin r.graph.count} (hnd : (r.faces.flatMap Prod.fst).Nodup)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hlt : ∀ j ∈ f.1, j < r.graph.count)
    (hlen : f.2.1.length = f.1.length) {E : List RItem} (hE : E ∈ f.2.1) :
    ∃ w ∈ dartsOf e f.1, E = r.vacEntryOf (e w).val := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hE
  have hL := vac_dartsOf_length e f.1 hlt
  have hk₁ : k < (dartsOf e f.1).length := by omega
  refine ⟨_, List.getElem_mem hk₁, ?_⟩
  rw [vac_dartsOf_getElem e f.1 hlt k hk₁, vacEntryOf_eq hnd hf (List.getElem_mem (by omega)),
    ((List.nodup_flatMap.mp hnd).1 f hf).idxOf_getElem k (by omega), List.getD_eq_getElem _ _ hk]

section Untouched

variable {K : RecordKit} {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}
  {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {pre post : List (VRec Dt)} {v₀ : Dt} {ds₀ : List Dt}
  {T₀ : CTree} {kb : Dt} {Φ : List ℕ → ℕ → ℂ} {vac : Letter → ℕ → ℂ}

/-- **A face the vacuum step does not touch**: matched after the step, with its map read by names. -/
theorem vac_faceMatch_untouched (hbc : st.S.left kb ≠ st.S.left⁻¹ kb) (hWk : st.S.left (st.S.left kb) ≠ kb)
    {e : Dt ≃ Fin r.graph.count} (hnd : (r.faces.flatMap Prod.fst).Nodup)
    (hlen : ∀ f ∈ r.faces, f.2.1.length = f.1.length) (hlt : ∀ f ∈ r.faces, ∀ j ∈ f.1, j < r.graph.count)
    (hold : ∀ f ∈ r.faces, ∀ it ∈ f.2.1.flatten, VacOld r it)
    (hcr : ∀ x ∈ r.vacCross i, x.2.1 < r.program.length)
    (hlocC : ∀ κ p inv, r.vacCross i = some (κ, p, inv) → ∀ w : Dt, (∃ f ∈ r.faces, (e w).val ∈ f.1) →
      VacLocC r nm κ p (st.S.left (st.S.left kb)) kb (st.deco.fringeLegs (st.S.right kb)) w (r.vacEntryOf (e w).val))
    (hlocN : r.vacCross i = none → ∀ w : Dt, (∃ f ∈ r.faces, (e w).val ∈ f.1) →
      VacLocN r nm (r.stretchItems (r.graph.R (e kb).val)).length kb (st.deco.fringeLegs (st.S.right kb)) w
        (r.vacEntryOf (e w).val))
    (hφ : (e (st.S.left (st.S.left kb))).val = r.graph.vacPhi i)
    (hkbF : ∀ f ∈ r.faces, r.graph.vacBeyond i ∈ f.1 → (e kb).val ∈ f.1 ∧ nextIn f.1 (r.graph.vacBeyond i) = (e kb).val)
    (hkbF' : ∀ f ∈ r.faces, (e kb).val ∈ f.1 → r.graph.vacBeyond i ∈ f.1)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    {ds : List Dt} {R : List ℕ → ℂ} {s : ℕ}
    (hm : FaceMatch K r nm e st.deco.entry st.ltr f ds R ((st.deco.reading ds).rotate s))
    (hcyc : IsCycleList (facePerm st.S) (dartsOf e f.1)) (hcycd : IsCycleList (facePerm st.S) ds)
    (hdsf : ∀ w, w ∈ ds ↔ w ∈ dartsOf e f.1)
    (hWds : st.S.left (st.S.left kb) ∉ ds) (hKds : kb ∉ ds)
    (h₁ : a₁ ∉ itemLegs (st.deco.reading ds)) (h₂ : a₂ ∉ itemLegs (st.deco.reading ds))
    (hndr : (itemLegs (st.deco.reading ds)).Nodup)
    {r' : Record} (hr' : ∀ q < (r.vacTrees i M).program.length, r'.program.word q = (r.vacTrees i M).program.word q)
    (hval : ∀ l, contentMap K r' f.2.2 l = contentMap K r f.2.2 l) :
    FaceMatch K r' (vacNm r nm i a₁ a₂) e (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.entry st.ltr
      (f.1, (r.vacFaceOf i f).2.1, f.2.2) ds
      (vacMapN M a₁ a₂ Φ vac (itemLegs ((st.deco.reading ds).rotate s))
        (itemLegs (((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s)) R)
      (((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s) := by
  have hread : (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds = st.deco.reading ds :=
    (readChangeT st pre post v₀ ds₀ T₀ kb M a₁ a₂ hcycd (fun h => absurd h hWds) hbc).1 hWds hKds
  have hWf : st.S.left (st.S.left kb) ∉ dartsOf e f.1 := fun h => hWds ((hdsf _).mpr h)
  have hKf : kb ∉ dartsOf e f.1 := fun h => hKds ((hdsf _).mpr h)
  have hitems : (r.vacFaceOf i f).2.1 = f.2.1 := by
    refine vacFaceOf_untouched (fun κ p inv hc it hit => ?_) (fun hc => ⟨?_, ?_⟩)
    · obtain ⟨E, hE, hitE⟩ := List.mem_flatten.mp hit
      obtain ⟨w, hw, hEw⟩ := vac_mem_entries (e := e) hnd hf (hlt f hf) (hlen f hf) hE
      rw [hEw] at hitE
      exact (hlocC κ p inv hc w ⟨f, hf, (vac_mem_dartsOf e).mp hw⟩).2.2.2 (fun h => hWf (h ▸ hw))
        (fun h => hKf (h ▸ hw)) it hitE
    · rw [← hφ]; exact fun h => hWf ((vac_mem_dartsOf e).mpr h)
    · exact fun h => hKf ((vac_mem_dartsOf e).mpr (hkbF f hf h).1)
  have hN := vac_readingLegs_untouched (a₁ := a₁) (a₂ := a₂) (nm := nm) (hold f hf) hr' f.2.2
  have hrd' : ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s =
      (st.deco.reading ds).rotate s := by rw [hread]
  refine vac_faceMatch_one (pre := pre) (post := post) (v₀ := v₀) (ds₀ := ds₀) (T₀ := T₀) (M := M) hbc hWk hnd hlen
    hlt (fun f hf it hit => (hold f hf it hit).2) hcr hlocC hlocN hφ hkbF hkbF' hf hm hcyc hr' f.2.2 rfl
    (by rw [hrd']; exact ((List.rotate_perm _ s).filterMap _).nodup_iff.mpr hndr) ?_
  intro ℓ hv
  rw [hitems] at hv ⊢
  obtain ⟨-, j, t, -, hrdN, hC⟩ := hm
  have hO : itemLegs ((st.deco.reading ds).rotate s) = (readingLegs r.program nm (Record.faceReading f)).rotate t := by
    rw [hrdN, ← List.map_rotate, itemLegs_map_inl]
  have hsub : ∀ n ∈ itemLegs ((st.deco.reading ds).rotate s),
      n ∈ itemLegs (((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s) := by
    intro n hn; rwa [hrd']
  have hrot : ∀ x, x ∈ itemLegs ((st.deco.reading ds).rotate s) ↔ x ∈ itemLegs (st.deco.reading ds) := fun x => by
    unfold itemLegs; simp only [List.mem_filterMap, List.mem_rotate]
  refine vac_hC_same (fun h => h₁ ((hrot _).mp (by rwa [hrd'] at h)))
    (fun h => h₂ ((hrot _).mp (by rwa [hrd'] at h))) hsub hO hC hN (fun l => hval l) ℓ hv

end Untouched

end SymPlGH.Paper.Section14Record
