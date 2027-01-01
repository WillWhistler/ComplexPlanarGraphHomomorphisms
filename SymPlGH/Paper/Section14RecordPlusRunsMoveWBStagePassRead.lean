module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassSame
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivSides

/-!
# The readings of the faces after a pass by a new crossing (Theorem 14.10, `Clearing`)

The face `fa` of `k` reads, before the pass, the items `Pre` (the darts after `k` and the items of the stretch of
`R k`) and then `Rest`; after the pass it reads `Pre`, the moved items, the far side of the new crossing and `Rest`. The
face `fW` of `a` and `b` reads `Pw` (the darts after `b` and the items of `b`), the moved items and `Qw` before the pass,
and `Pw`, the near side of the new crossing and `Qw` after it. The other faces keep their readings, the face of `k`
holds the top of the chain of cups on its content, and the cups are placed at the letters of `Pre`
(`passReadings_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- The reading of a face, dart by dart. -/
theorem faceReading_darts {f : List ℕ × List (List RItem) × ℕ} (hl : f.2.1.length = f.1.length) (hn : f.1.Nodup) :
    Record.faceReading f = f.1.reverse.flatMap (faceItems f) := by
  unfold Record.faceReading
  rw [← map_faceItems hl hn, ← List.map_reverse, List.flatMap_def]

theorem faceReading_entries (f : List ℕ × List (List RItem) × ℕ) (E : ℕ → List RItem) (c : ℕ) :
    Record.faceReading (f.1, f.1.map E, c) = f.1.reverse.flatMap E := by
  unfold Record.faceReading
  rw [← List.map_reverse, List.flatMap_def]

theorem key_lt_keyBound_of_allItems {it : RItem} (h : it ∈ r.allItems) : it.key < r.keyBound :=
  lt_keyBound_of_mem r (by
    simp only [Record.usedKeys, List.mem_append, List.mem_map]
    exact Or.inr ⟨it, h, rfl⟩)

section Read

variable (hS : StageInv K letters r) (hs : PassSpot r k) (hf : r.passFresh k = true)
include hS hs hf

theorem passKey_fresh_eq : r.passKey k = r.keyBound := by
  obtain ⟨-, -, -, -, -, -, -, hfr, -, hk'⟩ := passWs_facts hS hs
  rw [hfr] at hf
  exact hk' (Option.isNone_iff_eq_none.mp hf)

theorem passO_eq_fresh {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) :
    r.passO k f i = faceItems f i := by
  unfold Record.passO
  exact map_passRel_of_kfree (passO_fresh hS hs hf hff hi)

theorem allItems_key_ne {it : RItem} (h : it ∈ r.allItems) : it.key ≠ r.passKey k := by
  rw [passKey_fresh_eq hS hs hf]; exact Nat.ne_of_lt (key_lt_keyBound_of_allItems h)

theorem faceItems_mem_allItems {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1)
    {it : RItem} (hit : it ∈ faceItems f i) : it ∈ r.allItems := by
  rw [allItems_eq_faceDarts hS]
  exact List.mem_flatMap.mpr ⟨(f, i), mem_faceDarts hff hi, hit⟩

/-- **The readings of the faces after a pass by a new crossing.** -/
theorem passReadings_of (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1) :
    ∃ fa fW : ℕ, ∃ Pre Rest Pw Qw : List RItem, ∃ hfa : fa < r.faces.length, ∃ hfW : fW < r.faces.length,
      k ∈ (r.faces[fa]).1 ∧ r.passA k ∈ (r.faces[fW]).1 ∧
      Record.faceReading (r.faces.getD fa ([], [], 0)) = Pre ++ Rest ∧
      Record.faceReading (r.faces.getD fW ([], [], 0)) = Pw ++ r.passMoved k ++ Qw ∧
      r.passPos k = itemLetters (r.passWs k) Pre ∧
      r.PassReadings k fa fW (Pre ++ r.passMoved k ++ [⟨r.passKey k, some false, r.passNode k⟩] ++ Rest)
        (Pw ++ [⟨r.passKey k, some true, r.passNode k⟩] ++ Qw)
        (cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length) := by
  have hfz := hs.fz_ne
  obtain ⟨g, hg, hkg⟩ := hs.face_k
  obtain ⟨gW, hgW, pre, post, hea⟩ := hs.face_a
  obtain ⟨fa, hfa, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨fW, hfW, rfl⟩ := List.getElem_of_mem hgW
  have haW : r.passA k ∈ (r.faces[fW]).1 := by rw [hea]; simp
  have hbW : r.passB k ∈ (r.faces[fW]).1 := by rw [hea]; simp
  have hkW' := hkW _ hgW haW
  have hne : fa ≠ fW := by
    rintro rfl; exact hkW' hkg
  have hak : r.passA k ≠ k := hs.a_ne
  have hbk : r.passB k ≠ k := fun e => hkW' (e ▸ hbW)
  have hab := passA_ne_b hS hs
  set K₀ := r.passKey k with hK₀
  set Y := r.passNode k with hY
  set g := r.faces[fa] with hgdef
  set gW := r.faces[fW] with hgWdef
  have hnd := face_nodup hS hg
  have hndW := face_nodup hS hgW
  have hlen := hS.facesNodup.2.2 g hg
  have hlenW := hS.facesNodup.2.2 gW hgW
  -- the faces after the pass
  have hPget : ∀ (j : ℕ) (hj : j < r.faces.length), (r.passRec k).faces.getD j ([], [], 0) =
      ((r.faces[j]).1, (r.faces[j]).1.map (r.passE k (r.faces[j])),
        if k ∈ (r.faces[j]).1 then cupChainTop (r.passPn k) (r.faces[j]).2.2 r.exprs.length else (r.faces[j]).2.2) := by
    intro j hj
    rw [passRec_faces hfz, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  -- the face of `k`
  obtain ⟨D₁, D₂, hD⟩ := List.append_of_mem hkg
  have hnd' := hnd
  rw [hD, List.nodup_append, List.nodup_cons] at hnd'
  have hkD₁ : k ∉ D₁ := fun h => hnd'.2.2 k h k List.mem_cons_self rfl
  have hkD₂ : k ∉ D₂ := hnd'.2.1.1
  have hoth : ∀ i ∈ D₁ ++ D₂, r.passE k g i = faceItems g i := by
    intro i hi
    have hig : i ∈ g.1 := by rw [hD]; simp only [List.mem_append, List.mem_cons] at hi ⊢; tauto
    have hik : i ≠ k := by rintro rfl; simp only [List.mem_append] at hi; tauto
    have hia : i ≠ r.passA k := by rintro rfl; exact hkW' (by rw [← face_unique hS hg hgW hig haW]; exact hkg)
    have hib : i ≠ r.passB k := by rintro rfl; exact hkW' (by rw [← face_unique hS hg hgW hig hbW]; exact hkg)
    rw [passE_other g hik hia hib, passO_eq_fresh hS hs hf hg hig]
  have hEk : r.passE k g k = (faceItems g k).take (r.passNR k) ++ r.passMoved k ++ [r.passFar k] ++
      (faceItems g k).drop (r.passNR k) := by
    rw [passE_k g (Ne.symm hak), passO_eq_fresh hS hs hf hg hkg, if_pos hf, if_neg (fun h => hbk h.2.symm)]
    simp
  set Pre := D₂.reverse.flatMap (faceItems g) ++ (faceItems g k).take (r.passNR k) with hPre
  set Rest := (faceItems g k).drop (r.passNR k) ++ D₁.reverse.flatMap (faceItems g) with hRest
  have hrA : Record.faceReading (r.faces.getD fa ([], [], 0)) = Pre ++ Rest := by
    rw [List.getD_eq_getElem _ _ hfa, faceReading_darts hlen hnd, hD]
    simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hPre, hRest, List.append_assoc]
    rw [← List.append_assoc ((faceItems g k).take _), List.take_append_drop]
  have hpA : Record.faceReading ((r.passRec k).faces.getD fa ([], [], 0)) =
      Pre ++ r.passMoved k ++ [r.passFar k] ++ Rest := by
    rw [hPget fa hfa, faceReading_entries, hD]
    simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [List.flatMap_congr (fun i hi => hoth i (List.mem_append_right _ (List.mem_reverse.mp hi))),
      List.flatMap_congr (fun i hi => hoth i (List.mem_append_left _ (List.mem_reverse.mp hi))), hEk]
    simp [hPre, hRest, List.append_assoc]
  -- the face of `a` and `b`
  have hndW' := hndW
  rw [hea, List.nodup_append] at hndW'
  have hothW : ∀ i ∈ pre ++ post, r.passE k gW i = faceItems gW i := by
    intro i hi
    have hiW : i ∈ gW.1 := by rw [hea]; simp only [List.mem_append, List.mem_cons] at hi ⊢; tauto
    have hik : i ≠ k := by rintro rfl; exact hkW' hiW
    have hia : i ≠ r.passA k := by
      rintro rfl
      have := hndW'
      simp only [List.nodup_cons, List.mem_cons, not_or] at this
      simp only [List.mem_append] at hi
      rcases hi with hi | hi
      · exact this.2.2 _ hi _ (.inl rfl) rfl
      · exact this.2.1.1.2 hi
    have hib : i ≠ r.passB k := by
      rintro rfl
      have := hndW'
      simp only [List.nodup_cons, List.mem_cons, not_or] at this
      simp only [List.mem_append] at hi
      rcases hi with hi | hi
      · exact this.2.2 _ hi _ (.inr (.inl rfl)) rfl
      · exact this.2.1.2.1 hi
    rw [passE_other gW hik hia hib, passO_eq_fresh hS hs hf hgW hiW]
  have hEa : r.passE k gW (r.passA k) = (faceItems gW (r.passA k)).drop (r.passMoved k).length := by
    rw [passE_a gW hak hab, passO_eq_fresh hS hs hf hgW haW]
  have hEb : r.passE k gW (r.passB k) = faceItems gW (r.passB k) ++ [r.passNear k] := by
    rw [passE_b gW hbk (Ne.symm hab), passO_eq_fresh hS hs hf hgW hbW, if_pos hf]
  have hOa := passO_a hS hs hgW haW
  rw [passO_eq_fresh hS hs hf hgW haW] at hOa
  set Pw := post.reverse.flatMap (faceItems gW) ++ faceItems gW (r.passB k) with hPw
  set Qw := (faceItems gW (r.passA k)).drop (r.passMoved k).length ++ pre.reverse.flatMap (faceItems gW) with hQw
  have hrW : Record.faceReading (r.faces.getD fW ([], [], 0)) = Pw ++ r.passMoved k ++ Qw := by
    rw [List.getD_eq_getElem _ _ hfW, faceReading_darts hlenW hndW, hea]
    simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hPw, hQw, List.append_assoc]
    conv_lhs => rw [hOa]
    simp [List.append_assoc]
  have hpW : Record.faceReading ((r.passRec k).faces.getD fW ([], [], 0)) = Pw ++ [r.passNear k] ++ Qw := by
    rw [hPget fW hfW, faceReading_entries, hea]
    simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [List.flatMap_congr (fun i hi => hothW i (List.mem_append_right _ (List.mem_reverse.mp hi))),
      List.flatMap_congr (fun i hi => hothW i (List.mem_append_left _ (List.mem_reverse.mp hi))), hEa, hEb]
    simp [hPw, hQw, List.append_assoc]
  -- the items
  have hmovR : ∀ it ∈ r.passMoved k, it ∈ r.allItems := fun it hit =>
    faceItems_mem_allItems hS hs hf hgW haW (by rw [hOa]; exact List.mem_append_left _ hit)
  have hgI : ∀ i ∈ g.1, ∀ it ∈ faceItems g i, it ∈ r.allItems := fun i hi it hit =>
    faceItems_mem_allItems hS hs hf hg hi hit
  have hgWI : ∀ i ∈ gW.1, ∀ it ∈ faceItems gW i, it ∈ r.allItems := fun i hi it hit =>
    faceItems_mem_allItems hS hs hf hgW hi hit
  have hPreR : ∀ it ∈ Pre ++ Rest, it ∈ r.allItems := by
    intro it hit
    have : it ∈ Record.faceReading (r.faces.getD fa ([], [], 0)) := by rw [hrA]; exact hit
    exact faceReading_mem_allItems this
  have hPwR : ∀ it ∈ Pw ++ Qw, it ∈ r.allItems := by
    intro it hit
    have : it ∈ Record.faceReading (r.faces.getD fW ([], [], 0)) := by
      rw [hrW]; simp only [List.mem_append] at hit ⊢; tauto
    exact faceReading_mem_allItems this
  have hflipL : ∀ l : List RItem, (∀ it ∈ l, it ∈ r.allItems) → l.map (flipItem [K₀]) = l := by
    intro l hl
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun it hit => flipItem_of_key_ne (allItems_key_ne hS hs hf (hl it hit))
  have hfl : ∀ b : Bool, flipItem [K₀] ⟨K₀, some b, Y⟩ = ⟨K₀, some (!b), Y⟩ := by
    intro b; simp [flipItem]
  refine ⟨fa, fW, Pre, Rest, Pw, Qw, hfa, hfW, hkg, haW, hrA, hrW, ?_, ?_⟩
  · -- the place of the cups
    unfold Record.passPos
    have hcf : r.passCupFace k = g := by
      unfold Record.passCupFace
      have hfind : r.faces.find? (fun f => decide (k ∈ f.1)) = some g := by
        obtain ⟨g', hg'⟩ : ∃ g', r.faces.find? (fun f => decide (k ∈ f.1)) = some g' := by
          rw [← Option.isSome_iff_exists, List.find?_isSome]; exact ⟨g, hg, by simpa using hkg⟩
        rw [hg', face_unique hS (List.mem_of_find?_eq_some hg') hg (by simpa using List.find?_some hg') hkg]
      rw [hfind]; rfl
    rw [hcf, hD]
    have hidx : (D₁ ++ k :: D₂).idxOf k = D₁.length := by
      rw [List.idxOf_append]; simp [hkD₁]
    rw [hidx, show D₁.length + 1 = (D₁ ++ [k]).length by simp,
      show D₁ ++ k :: D₂ = (D₁ ++ [k]) ++ D₂ by simp, List.drop_left]
    rw [List.flatMap_congr (fun i hi => hoth i (List.mem_append_right _ (List.mem_reverse.mp hi)))]
    simp only [hPre, itemLetters_append]
  · refine
      { hfa := hfa, hfW := hfW, hne := hne
        readA := ?_, readW := ?_, readO := ?_, contA := ?_, contO := ?_
        itemsR := fun it hit => allItems_key_ne hS hs hf hit
        itemsRW := ?_ }
    · rw [hpA]
      simp only [List.map_append, List.map_cons, List.map_nil, hfl, Bool.not_false]
      rw [hflipL Pre (fun it hit => hPreR it (List.mem_append_left _ hit)), hflipL _ hmovR,
        hflipL Rest (fun it hit => hPreR it (List.mem_append_right _ hit))]
      simp [flipItem, Record.passFar, hK₀, hY]
    · rw [hpW]
      simp only [List.map_append, List.map_cons, List.map_nil, hfl, Bool.not_true]
      rw [hflipL Pw (fun it hit => hPwR it (List.mem_append_left _ hit)),
        hflipL Qw (fun it hit => hPwR it (List.mem_append_right _ hit))]
      simp [flipItem, Record.passNear, hK₀, hY]
    · intro f h1 h2
      by_cases hf' : f < r.faces.length
      · rw [hPget f hf', faceReading_entries, List.getD_eq_getElem _ _ hf',
          faceReading_darts (hS.facesNodup.2.2 _ (List.getElem_mem hf')) (face_nodup hS (List.getElem_mem hf'))]
        refine List.flatMap_congr fun i hi => ?_
        have hi' := List.mem_reverse.mp hi
        have hfm := List.getElem_mem hf'
        have hik : i ≠ k := by
          rintro rfl; exact h1 (face_idx_unique hS.facesNodup.1 hf' hfa hi' hkg)
        have hia : i ≠ r.passA k := by
          rintro rfl; exact h2 (face_idx_unique hS.facesNodup.1 hf' hfW hi' haW)
        have hib : i ≠ r.passB k := by
          rintro rfl; exact h2 (face_idx_unique hS.facesNodup.1 hf' hfW hi' hbW)
        rw [passE_other _ hik hia hib, passO_eq_fresh hS hs hf hfm hi']
      · rw [List.getD_eq_default _ _ (by rw [passRec_faces hfz, List.length_map]; omega),
          List.getD_eq_default _ _ (by omega)]
    · unfold Record.faceContent
      rw [hPget fa hfa, if_pos hkg]
    · intro f h1
      unfold Record.faceContent
      by_cases hf' : f < r.faces.length
      · rw [hPget f hf', List.getD_eq_getElem _ _ hf', if_neg]
        intro hk'
        exact h1 (face_idx_unique hS.facesNodup.1 hf' hfa hk' hkg)
      · rw [List.getD_eq_default _ _ (by rw [passRec_faces hfz, List.length_map]; omega),
          List.getD_eq_default _ _ (by omega)]
    · intro it hit
      simp only [List.mem_append, List.mem_singleton] at hit
      rcases hit with (((h | h) | h) | h) | (h | h) | h
      · exact .inl (hPreR it (List.mem_append_left _ h))
      · exact .inl (hmovR it h)
      · subst h; exact .inr ⟨rfl, rfl⟩
      · exact .inl (hPreR it (List.mem_append_right _ h))
      · exact .inl (hPwR it (List.mem_append_left _ h))
      · subst h; exact .inr ⟨rfl, rfl⟩
      · exact .inl (hPwR it (List.mem_append_right _ h))

end Read

end SymPlGH.Paper.Section14Record
