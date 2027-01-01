module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesLocs
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesNames

/-!
# The unshaded bigon on records: a face matched after the vacuum step (Theorem 14.10, `The content`)

A face of the record matched by a face of the state before the vacuum step is matched after it: the darts and the
listing are kept, the entries change as the record and the state do (`vac_face_entries_cross`), and the content is
read by names (`faceMatch_of_entries`). With a crossing above the leaf: `vac_faceMatch_cross`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem readingLegs_congr_prog {ws ws' : WordProgram} (nm : Naming) {E : List RItem}
    (h : ∀ it ∈ E, ws'.word it.node = ws.word it.node) : readingLegs ws' nm E = readingLegs ws nm E := by
  unfold readingLegs RItem.legs
  exact List.flatMap_congr fun it hit => by rw [h it hit]

section Cross

variable {K : RecordKit} {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}
  {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {pre post : List (VRec Dt)} {v₀ : Dt} {ds₀ : List Dt}
  {T₀ : CTree} {kb : Dt}

/-- **A face matched after the vacuum step, with a crossing above the leaf.** -/
theorem vac_faceMatch_cross {κ p : ℕ} {inv : Bool} (hc : r.vacCross i = some (κ, p, inv))
    (hp : p < r.program.length) (hbc : st.S.left kb ≠ st.S.left⁻¹ kb) (hWk : st.S.left (st.S.left kb) ≠ kb)
    {e : Dt ≃ Fin r.graph.count} (hnd : (r.faces.flatMap Prod.fst).Nodup)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hlt : ∀ j ∈ f.1, j < r.graph.count)
    {ds : List Dt} {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item}
    (hold : FaceMatch K r nm e st.deco.entry st.ltr f ds R rd)
    (hcyc : IsCycleList (facePerm st.S) (dartsOf e f.1))
    (hloc : ∀ w ∈ dartsOf e f.1,
      VacLocC r nm κ p (st.S.left (st.S.left kb)) kb (st.deco.fringeLegs (st.S.right kb)) w (r.vacEntryOf (e w).val))
    {r' : Record} (hr' : ∀ q < (r.vacTrees i M).program.length, r'.program.word q = (r.vacTrees i M).program.word q)
    (hnodes : ∀ it ∈ f.2.1.flatten, it.node < r.program.length)
    (c' : ℕ) {R' : List ℕ → ℂ} {rd' : List SymPlGH.Decision.Even.Open.Item} {s : ℕ}
    (hrd : rd' = ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s)
    (hnd' : (itemLegs rd').Nodup)
    (hC : ∀ ℓ : ℕ → ℕ, Valid K.A.dim ((readingLegs r'.program (vacNm r nm i a₁ a₂) (Record.faceReading
        (f.1, f.2.1.map (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))), c'))).map
        st.ltr) ((readingLegs r'.program (vacNm r nm i a₁ a₂) (Record.faceReading
        (f.1, f.2.1.map (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))), c'))).map ℓ) →
      R' ((itemLegs rd').map ℓ) = contentMap K r' c' ((readingLegs r'.program (vacNm r nm i a₁ a₂) (Record.faceReading
        (f.1, f.2.1.map (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))), c'))).map ℓ)) :
    FaceMatch K r' (vacNm r nm i a₁ a₂) e (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.entry st.ltr
      (f.1, f.2.1.map (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))), c')
      ds R' rd' := by
  obtain ⟨hE, j, t, hds, -, -⟩ := hold
  have hE' := forall₂_entries_with hnd hf hlt hE hloc
  have hnew := vac_face_entries_cross (pre := pre) (post := post) (v₀ := v₀) (ds := ds₀) (T₀ := T₀) (M := M)
    (a₁ := a₁) (a₂ := a₂) (nm := nm) hc hp hbc hWk hcyc hE'
  have hpQ : vacNode r.program.length (r.vacCross i) < (r.vacTrees i M).program.length := by
    rw [vacTrees_program, hc]; rcases inv <;> simp [vacNode, vacNodes]
  have hmid : List.Forall₂ (fun (ww : Dt × Dt) (E : List RItem) =>
      (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.entry ww.1 ww.2 =
        (readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂) E).map Sum.inl ∧
        ∀ it ∈ E, it.node < (r.vacTrees i M).program.length)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1)))
      (f.2.1.map (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i))))) := by
    refine forall₂_imp_mem_both hnew fun ww _ E hE h => ⟨h, fun it hit => ?_⟩
    obtain ⟨E₀, hE₀, hit₀⟩ := List.mem_map.mp hE
    subst hit₀
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
    have hxn : x.node < r.program.length := hnodes x (List.mem_flatten.mpr ⟨E₀, hE₀, hx⟩)
    unfold RItem.vacRename
    split
    · exact hpQ
    · rw [vacTrees_program, List.length_append]; omega
  refine faceMatch_of_entries (r := r') _ st.ltr _ ds R' rd' (hmid.imp fun _ _ h => ?_) hds hrd hnd' hC
  rw [h.1, readingLegs_congr_prog _ fun it hit => hr' _ (h.2 it hit)]

end Cross

section None

variable {K : RecordKit} {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}
  {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {pre post : List (VRec Dt)} {v₀ : Dt} {ds₀ : List Dt}
  {T₀ : CTree} {kb : Dt}

/-- **A face matched after the vacuum step, without a crossing above the leaf.** -/
theorem vac_faceMatch_none (hc : r.vacCross i = none) (hbc : st.S.left kb ≠ st.S.left⁻¹ kb)
    (hWk : st.S.left (st.S.left kb) ≠ kb) {e : Dt ≃ Fin r.graph.count} (hnd : (r.faces.flatMap Prod.fst).Nodup)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hlt : ∀ j ∈ f.1, j < r.graph.count)
    (hlen : f.2.1.length = f.1.length)
    (hφ : (e (st.S.left (st.S.left kb))).val = r.graph.vacPhi i)
    (hkb : r.graph.vacBeyond i ∈ f.1 → (e kb).val ∈ f.1 ∧ nextIn f.1 (r.graph.vacBeyond i) = (e kb).val)
    (hkb' : (e kb).val ∈ f.1 → r.graph.vacBeyond i ∈ f.1)
    {ds : List Dt} {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item}
    (hold : FaceMatch K r nm e st.deco.entry st.ltr f ds R rd)
    (hcyc : IsCycleList (facePerm st.S) (dartsOf e f.1))
    (hloc : ∀ w ∈ dartsOf e f.1, VacLocN r nm (r.stretchItems (r.graph.R (e kb).val)).length kb
      (st.deco.fringeLegs (st.S.right kb)) w (r.vacEntryOf (e w).val))
    {r' : Record} (hr' : ∀ q < (r.vacTrees i M).program.length, r'.program.word q = (r.vacTrees i M).program.word q)
    (c' : ℕ) {R' : List ℕ → ℂ} {rd' : List SymPlGH.Decision.Even.Open.Item} {s : ℕ}
    (hrd : rd' = ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s)
    (hnd' : (itemLegs rd').Nodup)
    (hC : ∀ ℓ : ℕ → ℕ, Valid K.A.dim ((readingLegs r'.program (vacNm r nm i a₁ a₂) (Record.faceReading
        (f.1, (vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i)) f).2.1, c'))).map st.ltr)
        ((readingLegs r'.program (vacNm r nm i a₁ a₂) (Record.faceReading
        (f.1, (vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i)) f).2.1, c'))).map ℓ) →
      R' ((itemLegs rd').map ℓ) = contentMap K r' c' ((readingLegs r'.program (vacNm r nm i a₁ a₂) (Record.faceReading
        (f.1, (vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i)) f).2.1, c'))).map ℓ)) :
    FaceMatch K r' (vacNm r nm i a₁ a₂) e (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.entry st.ltr
      (f.1, (vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i)) f).2.1, c') ds R' rd' := by
  obtain ⟨hE, j, t, hds, -, -⟩ := hold
  have hE' := forall₂_entries_with hnd hf hlt hE hloc
  have hnew := vac_face_entries_none (pre := pre) (post := post) (v₀ := v₀) (ds := ds₀) (T₀ := T₀) (M := M)
    (a₁ := a₁) (a₂ := a₂) (nm := nm) hc hbc hWk hcyc hE'
  have hins := vacInsert_entries (r := r) (i := i) f ((List.nodup_flatMap.mp hnd).1 f hf) hlt hlen hφ hkb hkb' hWk
  rw [← hins] at hnew
  have hpQ : vacNode r.program.length (r.vacCross i) < (r.vacTrees i M).program.length := by
    rw [vacTrees_program, hc]; simp [vacNode, vacNodes]
  have hold' : ∀ it ∈ f.2.1.flatten, it.node < r.program.length := by
    intro it hit
    obtain ⟨E₀, hE₀, hx⟩ := List.mem_flatten.mp hit
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hE₀
    have hkL : k < (dartsOf e f.1).length := by rw [vac_dartsOf_length e f.1 hlt]; omega
    have := (hloc _ (List.getElem_mem hkL)).1 it
    rw [vac_dartsOf_getElem e f.1 hlt k hkL, vacEntryOf_eq hnd hf (List.getElem_mem (by omega)),
      ((List.nodup_flatMap.mp hnd).1 f hf).idxOf_getElem k (by omega), List.getD_eq_getElem _ _ hk] at this
    exact (this hx).2
  have hmid : List.Forall₂ (fun (ww : Dt × Dt) (E : List RItem) =>
      (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.entry ww.1 ww.2 =
        (readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂) E).map Sum.inl ∧
        ∀ it ∈ E, it.node < (r.vacTrees i M).program.length)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1)))
      (vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i)) f).2.1 := by
    refine forall₂_imp_mem_both hnew fun ww _ E hE h => ⟨h, fun it hit => ?_⟩
    rw [hins] at hE
    simp only [vacNoneEntries] at hE
    obtain ⟨k, hk, hEk⟩ := List.getElem_of_mem hE
    rw [List.getElem_zipWith] at hEk
    subst hEk
    have hk₂ : k < f.2.1.length := by simp at hk; omega
    have hlt' : ∀ x ∈ f.2.1[k], x.node < (r.vacTrees i M).program.length := fun x hx => by
      have := hold' x (List.mem_flatten.mpr ⟨_, List.getElem_mem hk₂, hx⟩)
      rw [vacTrees_program, List.length_append]; omega
    split_ifs at hit with h₁ h₂
    · rcases List.mem_append.mp hit with h | h
      · exact hlt' it h
      · rw [List.mem_singleton] at h; subst h; exact hpQ
    · rcases List.mem_append.mp hit with h | h
      · exact hlt' it (List.mem_of_mem_take h)
      · rcases List.mem_cons.mp h with h | h
        · subst h; exact hpQ
        · exact hlt' it (List.mem_of_mem_drop h)
    · exact hlt' it hit
  refine faceMatch_of_entries (r := r') _ st.ltr _ ds R' rd' (hmid.imp fun _ _ h => ?_) hds hrd hnd' hC
  rw [h.1, readingLegs_congr_prog _ fun it hit => hr' _ (h.2 it hit)]

end None

end SymPlGH.Paper.Section14Record
