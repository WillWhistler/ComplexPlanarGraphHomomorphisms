module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesGlobal

/-!
# The unshaded bigon on records: one face matched after the vacuum step, in both cases (Theorem 14.10)

The face of the record after `Record.vacTrees` (`Record.vacFaceOf`): the items of the old crossing above the leaf
renamed to the joined crossing, or the two items of the new crossing inserted. A face matched by a face of the state
before the step is matched after it, with any content read by names (`vac_faceMatch_one`), from the places of the
items of the crossing (`VacLocC` or `VacLocN`) at every dart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **A face of the record after the vacuum strip joined the crossing on the stem.** -/
def Record.vacFaceOf (r : Record) (i : ℕ) (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  match r.vacCross i with
  | some (κ, _, _) =>
    (f.1, f.2.1.map (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))), f.2.2)
  | none => vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i)) f

theorem vacTrees_faces_eq (r : Record) (i : ℕ) (M : Letter) : (r.vacTrees i M).faces = r.faces.map (r.vacFaceOf i) := by
  unfold Record.vacTrees Record.vacFaceOf
  rcases r.vacCross i with _ | ⟨κ, p, inv⟩ <;> rfl

theorem vacFaceOf_fst (r : Record) (i : ℕ) (f : List ℕ × List (List RItem) × ℕ) : (r.vacFaceOf i f).1 = f.1 := by
  unfold Record.vacFaceOf vacInsert
  rcases r.vacCross i with _ | ⟨κ, p, inv⟩ <;> simp only <;> split_ifs <;> rfl

theorem vacFaceOf_snd_snd (r : Record) (i : ℕ) (f : List ℕ × List (List RItem) × ℕ) :
    (r.vacFaceOf i f).2.2 = f.2.2 := by
  unfold Record.vacFaceOf vacInsert
  rcases r.vacCross i with _ | ⟨κ, p, inv⟩ <;> simp only <;> split_ifs <;> rfl

theorem vacFaceOf_none {r : Record} {i : ℕ} (h : r.vacCross i = none) (f : List ℕ × List (List RItem) × ℕ) :
    r.vacFaceOf i f = vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i)) f := by
  simp only [Record.vacFaceOf, h]

theorem vacFaceOf_some {r : Record} {i κ p : ℕ} {inv : Bool} (h : r.vacCross i = some (κ, p, inv))
    (f : List ℕ × List (List RItem) × ℕ) : r.vacFaceOf i f =
      (f.1, f.2.1.map (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))), f.2.2) := by
  simp only [Record.vacFaceOf, h]

section One

variable {K : RecordKit} {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}
  {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {pre post : List (VRec Dt)} {v₀ : Dt} {ds₀ : List Dt}
  {T₀ : CTree} {kb : Dt}

/-- **One face matched after the vacuum step**, with or without a crossing above the leaf. -/
theorem vac_faceMatch_one (hbc : st.S.left kb ≠ st.S.left⁻¹ kb) (hWk : st.S.left (st.S.left kb) ≠ kb)
    {e : Dt ≃ Fin r.graph.count} (hnd : (r.faces.flatMap Prod.fst).Nodup)
    (hlen : ∀ f ∈ r.faces, f.2.1.length = f.1.length) (hlt : ∀ f ∈ r.faces, ∀ j ∈ f.1, j < r.graph.count)
    (hnodes : ∀ f ∈ r.faces, ∀ it ∈ f.2.1.flatten, it.node < r.program.length)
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
    {ds : List Dt} {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item}
    (hold : FaceMatch K r nm e st.deco.entry st.ltr f ds R rd)
    (hcyc : IsCycleList (facePerm st.S) (dartsOf e f.1))
    {r' : Record} (hr' : ∀ q < (r.vacTrees i M).program.length, r'.program.word q = (r.vacTrees i M).program.word q)
    (c' : ℕ) {R' : List ℕ → ℂ} {rd' : List SymPlGH.Decision.Even.Open.Item} {s : ℕ}
    (hrd : rd' = ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s)
    (hnd' : (itemLegs rd').Nodup)
    (hC : ∀ ℓ : ℕ → ℕ, Valid K.A.dim ((readingLegs r'.program (vacNm r nm i a₁ a₂) (Record.faceReading
        (f.1, (r.vacFaceOf i f).2.1, c'))).map st.ltr)
        ((readingLegs r'.program (vacNm r nm i a₁ a₂) (Record.faceReading (f.1, (r.vacFaceOf i f).2.1, c'))).map ℓ) →
      R' ((itemLegs rd').map ℓ) =
        contentMap K r' c' ((readingLegs r'.program (vacNm r nm i a₁ a₂) (Record.faceReading
          (f.1, (r.vacFaceOf i f).2.1, c'))).map ℓ)) :
    FaceMatch K r' (vacNm r nm i a₁ a₂) e (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.entry st.ltr
      (f.1, (r.vacFaceOf i f).2.1, c') ds R' rd' := by
  rcases hcx : r.vacCross i with _ | ⟨κ, p, inv⟩
  · rw [vacFaceOf_none hcx] at hC ⊢
    exact vac_faceMatch_none (pre := pre) (post := post) (v₀ := v₀) (ds₀ := ds₀) (T₀ := T₀) (M := M) hcx hbc hWk
      hnd hf (hlt f hf) (hlen f hf) hφ (hkbF f hf) (hkbF' f hf) hold hcyc
      (fun w hw => hlocN hcx w ⟨f, hf, (vac_mem_dartsOf e).mp hw⟩) hr' c' hrd hnd' hC
  · rw [vacFaceOf_some hcx] at hC ⊢
    have hp : p < r.program.length := hcr _ (by rw [hcx]; rfl)
    exact vac_faceMatch_cross (pre := pre) (post := post) (v₀ := v₀) (ds₀ := ds₀) (T₀ := T₀) (M := M) hcx hp hbc hWk
      hnd hf (hlt f hf) hold hcyc (fun w hw => hlocC κ p inv hcx w ⟨f, hf, (vac_mem_dartsOf e).mp hw⟩) hr'
      (hnodes f hf) c' hrd hnd' hC

end One

end SymPlGH.Paper.Section14Record
