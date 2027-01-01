module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesUntouched
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesContent

/-!
# The unshaded bigon on records: the disk after the vacuum step (Theorem 14.10, `The content`)

The disk reads, after the step, the leg `a₁` inserted into its old reading; read by names its map is `Φ` on the old
legs and `a₁`, which is the emitted vector on the old legs and the new leg (`vac_hC_disk_valid`, with the bound on the
index of `a₁` that the validity of the assignment gives). So the disk is matched after the step
(`vac_faceMatch_disk`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- The last index of a valid assignment of a word ending with a letter lies below the dimension of that letter. -/
theorem vac_valid_last {dim : ℕ → ℕ} {A : Word} {x : Letter} {l : List ℕ} (o : List ℕ) (y : ℕ)
    (hl : l = o ++ [y]) (ho : o.length = A.length) (hv : Valid dim (A ++ [x]) l) : y < dim x.1 := by
  have h₂ := hv.drop_append
  rw [hl, List.drop_append_of_le_length (by omega), ← ho, List.drop_length] at h₂
  simp only [List.nil_append] at h₂
  obtain ⟨a, l', e, ha, -⟩ := valid_cons_split h₂
  simp only [List.cons.injEq] at e
  rw [e.1]; exact ha

/-- **The disk, read by names**, against a vector given on valid indices of the new leg. -/
theorem vac_hC_disk_valid {dim : ℕ → ℕ} {ltr : ℕ → Letter} {M : Letter} {a₁ a₂ : ℕ} {Φ : List ℕ → ℕ → ℂ}
    {vac : Letter → ℕ → ℂ} {R : List ℕ → ℂ} {O O' N N' : List ℕ}
    (h₁ : a₁ ∈ O') (hsub : ∀ n ∈ O, n ∈ O') (hON : O = N) (hN : N' = N ++ [a₁])
    {C' : List ℕ → ℂ} {V : List ℕ → ℕ → ℂ}
    (hΦ : ∀ L a, L.length = N.length → a < dim (ltr a₁).1 → Φ L a = V L a)
    (hC : ∀ o x, o.length = N.length → x < dim (ltr a₁).1 → C' (o ++ [x]) = V o x) :
    ∀ ℓ : ℕ → ℕ, Valid dim (N'.map ltr) (N'.map ℓ) → vacMapN M a₁ a₂ Φ vac O O' R (O'.map ℓ) = C' (N'.map ℓ) := by
  intro ℓ hv
  subst hN
  have hx : ℓ a₁ < dim (ltr a₁).1 := by
    rw [List.map_append, List.map_singleton] at hv
    exact vac_valid_last (N.map ℓ) (ℓ a₁) (by simp) (by simp) hv
  rw [vacMapN_disk h₁ hsub, List.map_append, List.map_singleton, hC _ _ (by simp) hx, hON, hΦ _ _ (by simp) hx]

section Disk

variable {K : RecordKit} {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}
  {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {pre post : List (VRec Dt)} {v₀ : Dt} {ds₀ : List Dt}
  {T₀ : CTree} {kb : Dt} {Φ : List ℕ → ℕ → ℂ} {vac : Letter → ℕ → ℂ}

/-- **The disk matched after the vacuum step**, its content a vector `C'` on the old legs and `a₁` that agrees with
`Φ` on valid indices. -/
theorem vac_faceMatch_disk (hbc : st.S.left kb ≠ st.S.left⁻¹ kb) (hWk : st.S.left (st.S.left kb) ≠ kb)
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
    {ds : List Dt} {R : List ℕ → ℂ}
    (hm : FaceMatch K r nm e st.deco.entry st.ltr f ds R (st.deco.reading ds))
    (hcyc : IsCycleList (facePerm st.S) (dartsOf e f.1)) (hcycd : IsCycleList (facePerm st.S) ds)
    (hWds : st.S.left (st.S.left kb) ∈ ds) (hsep : st.S.left (st.S.left kb) ∈ ds → kb ∉ ds)
    (hON : itemLegs (st.deco.reading ds) = readingLegs r.program nm (Record.faceReading f))
    (hnd' : (itemLegs ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds)).Nodup)
    {r' : Record} (hr' : ∀ q < (r.vacTrees i M).program.length, r'.program.word q = (r.vacTrees i M).program.word q)
    (c' : ℕ)
    (hN' : readingLegs r'.program (vacNm r nm i a₁ a₂) (Record.faceReading (f.1, (r.vacFaceOf i f).2.1, c')) =
      readingLegs r.program nm (Record.faceReading f) ++ [a₁])
    {V : List ℕ → ℕ → ℂ}
    (hΦ : ∀ L a, L.length = (readingLegs r.program nm (Record.faceReading f)).length →
      a < K.A.dim (st.ltr a₁).1 → Φ L a = V L a)
    (hC : ∀ o x, o.length = (readingLegs r.program nm (Record.faceReading f)).length →
      x < K.A.dim (st.ltr a₁).1 → contentMap K r' c' (o ++ [x]) = V o x) :
    FaceMatch K r' (vacNm r nm i a₁ a₂) e (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.entry st.ltr
      (f.1, (r.vacFaceOf i f).2.1, c') ds
      (vacMapN M a₁ a₂ Φ vac (itemLegs (st.deco.reading ds))
        (itemLegs ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds)) R)
      ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds) := by
  obtain ⟨A, B, hold, hnew⟩ := (readChangeT st pre post v₀ ds₀ T₀ kb M a₁ a₂ hcycd hsep hbc).2.1 hWds
  have h₁ : a₁ ∈ itemLegs ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds) := by
    rw [hnew]; simp [itemLegs_append, itemLegs]
  have hsub : ∀ n ∈ itemLegs (st.deco.reading ds),
      n ∈ itemLegs ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds) := by
    intro n hn
    rw [hold, itemLegs_append] at hn
    rw [hnew, itemLegs_append, itemLegs_append]
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  refine vac_faceMatch_one (pre := pre) (post := post) (v₀ := v₀) (ds₀ := ds₀) (T₀ := T₀) (M := M) (s := 0) hbc hWk
    hnd hlen hlt hnodes hcr hlocC hlocN hφ hkbF hkbF' hf hm hcyc hr' c' (by rw [List.rotate_zero]) hnd' ?_
  exact vac_hC_disk_valid h₁ hsub hON hN' hΦ hC

/-- **The face beyond the stem matched after the vacuum step**: the leg `a₂` inserted into its reading, its content
the old content with `β` at `a₂`. -/
theorem vac_faceMatch_beyond (hbc : st.S.left kb ≠ st.S.left⁻¹ kb) (hWk : st.S.left (st.S.left kb) ≠ kb)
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
    {ds : List Dt} {R : List ℕ → ℂ} {s s' : ℕ}
    (hm : FaceMatch K r nm e st.deco.entry st.ltr f ds R ((st.deco.reading ds).rotate s))
    (hcyc : IsCycleList (facePerm st.S) (dartsOf e f.1)) (hcycd : IsCycleList (facePerm st.S) ds)
    (hKds : kb ∈ ds) (hsep : st.S.left (st.S.left kb) ∈ ds → kb ∉ ds)
    (h₁ : a₁ ∉ itemLegs (st.deco.reading ds)) (hne : a₁ ≠ a₂)
    (hnd' : (itemLegs (((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s')).Nodup)
    {r' : Record} (hr' : ∀ q < (r.vacTrees i M).program.length, r'.program.word q = (r.vacTrees i M).program.word q)
    (c' : ℕ) {N₁ N₂ : List ℕ}
    (hN : readingLegs r.program nm (Record.faceReading f) = N₁ ++ N₂)
    (hN' : readingLegs r'.program (vacNm r nm i a₁ a₂) (Record.faceReading (f.1, (r.vacFaceOf i f).2.1, c')) =
      N₁ ++ a₂ :: N₂)
    {β : ℕ → ℂ}
    (hC : ∀ L₁ L₂ x, L₁.length = N₁.length → L₂.length = N₂.length →
      contentMap K r' c' (L₁ ++ x :: L₂) = contentMap K r f.2.2 (L₁ ++ L₂) * β x)
    (hβ : ∀ x, x < K.A.dim (st.ltr a₂).1 → β x = vac M x) :
    FaceMatch K r' (vacNm r nm i a₁ a₂) e (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.entry st.ltr
      (f.1, (r.vacFaceOf i f).2.1, c') ds
      (vacMapN M a₁ a₂ Φ vac (itemLegs ((st.deco.reading ds).rotate s))
        (itemLegs (((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s')) R)
      (((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s') := by
  obtain ⟨A, B, hold, hnew⟩ := (readChangeT st pre post v₀ ds₀ T₀ kb M a₁ a₂ hcycd hsep hbc).2.2 hKds
  have hrot : ∀ (l : List SymPlGH.Decision.Even.Open.Item) (k x : ℕ), x ∈ itemLegs (l.rotate k) ↔ x ∈ itemLegs l :=
    fun l k x => by unfold itemLegs; simp only [List.mem_filterMap, List.mem_rotate]
  have h₂ : a₂ ∈ itemLegs (((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s') := by
    rw [hrot, hnew]; simp [itemLegs_append, itemLegs]
  have h₁' : a₁ ∉ itemLegs (((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s') := by
    rw [hrot, hnew, itemLegs_append, itemLegs_append]
    rw [hold, itemLegs_append] at h₁
    simp only [itemLegs, List.filterMap_cons, Sum.getLeft?_inl, List.filterMap_nil, List.mem_append,
      List.mem_singleton] at h₁ ⊢
    tauto
  have hsub : ∀ n ∈ itemLegs ((st.deco.reading ds).rotate s),
      n ∈ itemLegs (((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s') := by
    intro n hn
    rw [hrot, hold, itemLegs_append] at hn
    rw [hrot, hnew, itemLegs_append, itemLegs_append]
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  refine vac_faceMatch_one (pre := pre) (post := post) (v₀ := v₀) (ds₀ := ds₀) (T₀ := T₀) (M := M) hbc hWk
    hnd hlen hlt hnodes hcr hlocC hlocN hφ hkbF hkbF' hf hm hcyc hr' c' rfl hnd' ?_
  obtain ⟨-, j, t, -, hrdN, hCo⟩ := hm
  have hO : itemLegs ((st.deco.reading ds).rotate s) = (readingLegs r.program nm (Record.faceReading f)).rotate t := by
    rw [hrdN, ← List.map_rotate, itemLegs_map_inl]
  exact vac_hC_beyond h₁' h₂ hsub hO hN hN' hCo hC hβ

end Disk

end SymPlGH.Paper.Section14Record
