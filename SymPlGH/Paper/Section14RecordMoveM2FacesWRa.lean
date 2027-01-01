module

public import SymPlGH.Paper.Section14RecordMoveM2FacesRaPrefix

/-!
# The white face of the contracted vertex through the dart `ra` (Lemma 14.8)

The surviving darts of the white face `W` around `z` are `A ++ L b :: B`, and its reading, cut at `R (L z)` when its
content is rotated, reads the darts `A ++ R (L z) :: z :: L b :: B` (`M2Run.W_normal`). So when `ra` lies on `W` the
reading after the contraction is the old one with `yf` and `ys` reversed inserted at the letter position of the cups
(`M2Run.whole_W_ra`, `M2Run.whole_W_raLb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section Lists

variable {α : Type} {L L' : ℕ → List α} {rc z Lb ra : ℕ}

theorem idxOf_mid {A B : List ℕ} {a : ℕ} (hnd : (A ++ a :: B).Nodup) : (A ++ a :: B).idxOf a = A.length := by
  have ha : a ∉ A := fun h => (List.nodup_append.mp hnd).2.2 a h a List.mem_cons_self rfl
  rw [List.idxOf_append, if_neg ha, List.idxOf_cons_self]; simp

theorem drop_after_mid {A B : List ℕ} {a : ℕ} (hnd : (A ++ a :: B).Nodup) :
    (A ++ a :: B).drop ((A ++ a :: B).idxOf a + 1) = B := by
  rw [idxOf_mid hnd, List.drop_append]; simp

/-- **The insertion at `ra` in the white face, `ra` other than `L b`.** -/
theorem wra_list {A B : List ℕ} {T Y D : List α} (hnd : (A ++ rc :: z :: Lb :: B).Nodup) (hraAB : ra ∈ A ++ B)
    (hother : ∀ i ∈ A ++ B, i ≠ ra → L' i = L i) (hLb' : L' Lb = L Lb ++ (L z ++ L rc))
    (hra' : L' ra = T ++ Y ++ D) (hsplit : L ra = T ++ D) :
    ∃ P S, (A ++ rc :: z :: Lb :: B).reverse.flatMap L = P ++ S ∧ (A ++ Lb :: B).reverse.flatMap L' = P ++ Y ++ S ∧
      P.length = (((A ++ Lb :: B).drop ((A ++ Lb :: B).idxOf ra + 1)).reverse.flatMap L').length + T.length := by
  have hndQ : (A ++ Lb :: B).Nodup := by
    have h := List.nodup_append.mp hnd
    refine List.nodup_append.mpr ⟨h.1, ?_, fun a ha b hb => h.2.2 a ha b (by simp at hb ⊢; tauto)⟩
    exact ((List.nodup_cons.mp h.2.1).2 |> List.nodup_cons.mp).2
  rcases List.mem_append.mp hraAB with hA | hB
  · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hA
    have hQ : A₁ ++ ra :: A₂ ++ Lb :: B = A₁ ++ ra :: (A₂ ++ Lb :: B) := by simp
    have hndQ' := hndQ
    rw [hQ] at hndQ'
    have hcongr : ∀ l : List ℕ, (∀ i ∈ l, i ∈ A₁ ++ A₂ ++ B) → (∀ i ∈ l, i ≠ ra) →
        l.reverse.flatMap L' = l.reverse.flatMap L := by
      intro l hl hl'
      refine List.flatMap_congr fun i hi => ?_
      have hi' := List.mem_reverse.mp hi
      exact hother i (by have := hl i hi'; simp at this ⊢; tauto) (hl' i hi')
    have hndA := hnd
    simp only [List.append_assoc, List.cons_append] at hndA
    have hraA₁ : ∀ i ∈ A₁, i ≠ ra := fun i hi e =>
      (List.nodup_append.mp hndA).2.2 i hi ra List.mem_cons_self e
    have hraA₂ : ∀ i ∈ A₂, i ≠ ra := fun i hi e =>
      (List.nodup_cons.mp (List.nodup_append.mp hndA).2.1).1 (e ▸ List.mem_append_left _ hi)
    have hraB : ∀ i ∈ B, i ≠ ra := fun i hi e =>
      (List.nodup_cons.mp (List.nodup_append.mp hndA).2.1).1 (e ▸ by simp [hi])
    refine ⟨B.reverse.flatMap L ++ (L Lb ++ (L z ++ L rc)) ++ A₂.reverse.flatMap L ++ T,
      D ++ A₁.reverse.flatMap L, ?_, ?_, ?_⟩
    · simp [List.flatMap_append, hsplit]
    · simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      rw [hcongr B (fun i hi => by simp [hi]) hraB, hcongr A₂ (fun i hi => by simp [hi]) hraA₂,
        hcongr A₁ (fun i hi => by simp [hi]) hraA₁, hLb', hra']
      simp only [List.append_assoc]
    · rw [hQ, drop_after_mid hndQ']
      simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append]
      rw [hcongr B (fun i hi => by simp [hi]) hraB, hcongr A₂ (fun i hi => by simp [hi]) hraA₂, hLb']
      simp only [List.length_append]
  · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hB
    have hQ : A ++ Lb :: (B₁ ++ ra :: B₂) = (A ++ Lb :: B₁) ++ ra :: B₂ := by simp
    have hndQ' := hndQ
    rw [hQ] at hndQ'
    have hcongr : ∀ l : List ℕ, (∀ i ∈ l, i ∈ A ++ (B₁ ++ ra :: B₂)) → (∀ i ∈ l, i ≠ ra) →
        l.reverse.flatMap L' = l.reverse.flatMap L := by
      intro l hl hl'
      refine List.flatMap_congr fun i hi => ?_
      have hi' := List.mem_reverse.mp hi
      exact hother i (hl i hi') (hl' i hi')
    have hndB : (A ++ Lb :: B₁ ++ ra :: B₂).Nodup := hndQ'
    have hraA : ∀ i ∈ A, i ≠ ra := fun i hi e =>
      (List.nodup_append.mp hndB).2.2 i (by simp [hi]) ra List.mem_cons_self e
    have hraB₁ : ∀ i ∈ B₁, i ≠ ra := fun i hi e =>
      (List.nodup_append.mp hndB).2.2 i (by simp [hi]) ra List.mem_cons_self e
    have hraB₂ : ∀ i ∈ B₂, i ≠ ra := fun i hi e =>
      (List.nodup_cons.mp (List.nodup_append.mp hndB).2.1).1 (e ▸ hi)
    refine ⟨B₂.reverse.flatMap L ++ T,
      D ++ B₁.reverse.flatMap L ++ (L Lb ++ (L z ++ L rc)) ++ A.reverse.flatMap L, ?_, ?_, ?_⟩
    · simp [List.flatMap_append, hsplit]
    · simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      rw [hcongr B₂ (fun i hi => by simp [hi]) hraB₂, hcongr B₁ (fun i hi => by simp [hi]) hraB₁,
        hcongr A (fun i hi => by simp [hi]) hraA, hLb', hra']
      simp only [List.append_assoc]
    · rw [hQ, drop_after_mid hndQ', hcongr B₂ (fun i hi => by simp [hi]) hraB₂, List.length_append]

/-- **The insertion at `ra = L b` in the white face.** -/
theorem wraLb_list {A B : List ℕ} {T Y D : List α} (hnd : (A ++ rc :: z :: Lb :: B).Nodup)
    (hother : ∀ i ∈ A ++ B, L' i = L i) (hLb' : L' Lb = T ++ Y ++ (D ++ (L z ++ L rc)))
    (hsplit : L Lb = T ++ D) :
    ∃ P S, (A ++ rc :: z :: Lb :: B).reverse.flatMap L = P ++ S ∧ (A ++ Lb :: B).reverse.flatMap L' = P ++ Y ++ S ∧
      P.length = (((A ++ Lb :: B).drop ((A ++ Lb :: B).idxOf Lb + 1)).reverse.flatMap L').length + T.length := by
  have hndQ : (A ++ Lb :: B).Nodup := by
    have h := List.nodup_append.mp hnd
    refine List.nodup_append.mpr ⟨h.1, ?_, fun a ha b hb => h.2.2 a ha b (by simp at hb ⊢; tauto)⟩
    exact ((List.nodup_cons.mp h.2.1).2 |> List.nodup_cons.mp).2
  have hcongr : ∀ l : List ℕ, (∀ i ∈ l, i ∈ A ++ B) → l.reverse.flatMap L' = l.reverse.flatMap L := by
    intro l hl
    exact List.flatMap_congr fun i hi => hother i (hl i (List.mem_reverse.mp hi))
  refine ⟨B.reverse.flatMap L ++ T, D ++ (L z ++ L rc) ++ A.reverse.flatMap L, ?_, ?_, ?_⟩
  · simp [List.flatMap_append, hsplit]
  · simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
    rw [hcongr B (fun i hi => by simp [hi]), hcongr A (fun i hi => by simp [hi]), hLb']
    simp only [List.append_assoc]
  · rw [drop_after_mid hndQ, hcongr B (fun i hi => by simp [hi]), List.length_append]

end Lists

section Lists2

variable {α : Type} {L L' : ℕ → List α} {rc z Lb ra : ℕ}

theorem len_flatMap_congr {l : List ℕ} (h : ∀ i ∈ l, (L' i).length = (L i).length) :
    (l.reverse.flatMap L').length = (l.reverse.flatMap L).length := by
  simp only [List.length_flatMap]
  congr 1
  exact List.map_congr_left fun i hi => h i (List.mem_reverse.mp hi)

/-- **The legs after `ra` in the white face have as many letters before and after the contraction.** -/
theorem after_len {A B : List ℕ} (hnd : (A ++ rc :: z :: Lb :: B).Nodup) (hraV : ra ∈ A ++ Lb :: B)
    (hother : ∀ i ∈ A ++ B, i ≠ ra → L' i = L i)
    (hLb : ra ≠ Lb → (L' Lb).length = (L Lb).length + ((L z).length + (L rc).length)) :
    (((A ++ Lb :: B).drop ((A ++ Lb :: B).idxOf ra + 1)).reverse.flatMap L').length =
      (((A ++ rc :: z :: Lb :: B).drop ((A ++ rc :: z :: Lb :: B).idxOf ra + 1)).reverse.flatMap L).length := by
  have h := List.nodup_append.mp hnd
  have h2 := List.nodup_cons.mp h.2.1
  have h3 := List.nodup_cons.mp h2.2
  have h4 := List.nodup_cons.mp h3.2
  have hndQ : (A ++ Lb :: B).Nodup :=
    List.nodup_append.mpr ⟨h.1, h3.2, fun a ha b hb => h.2.2 a ha b (by simp at hb ⊢; tauto)⟩
  rcases List.mem_append.mp hraV with hA | hLbB
  · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hA
    have e1 : A₁ ++ ra :: A₂ ++ Lb :: B = A₁ ++ ra :: (A₂ ++ Lb :: B) := by simp
    have e2 : A₁ ++ ra :: A₂ ++ rc :: z :: Lb :: B = A₁ ++ ra :: (A₂ ++ rc :: z :: Lb :: B) := by simp
    have hndQ' := hndQ
    rw [e1] at hndQ'
    have hnd' := hnd
    rw [e2] at hnd'
    have hraLb : ra ≠ Lb := fun e => by
      subst e
      exact h.2.2 ra (by simp) ra (by simp) rfl
    rw [e1, e2, drop_after_mid hndQ', drop_after_mid hnd']
    have hA₂ : ∀ i ∈ A₂, i ≠ ra := fun i hi e =>
      (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1 (e ▸ List.mem_append_left _ hi)
    have hB : ∀ i ∈ B, i ≠ ra := fun i hi e =>
      (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1 (e ▸ by simp [hi])
    simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.append_assoc]
    rw [len_flatMap_congr (L := L) (L' := L') fun i hi => by rw [hother i (by simp [hi]) (hB i hi)],
      len_flatMap_congr (L := L) (L' := L') fun i hi => by rw [hother i (by simp [hi]) (hA₂ i hi)], hLb hraLb]
    omega
  · rcases List.mem_cons.mp hLbB with e | hB
    · subst e
      have e2 : A ++ rc :: z :: ra :: B = (A ++ [rc, z]) ++ ra :: B := by simp
      have hnd' := hnd
      rw [e2] at hnd'
      rw [drop_after_mid hndQ, e2, drop_after_mid hnd']
      exact len_flatMap_congr fun i hi => by
        rw [hother i (by simp [hi]) (fun e => h4.1 (e ▸ hi))]
    · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hB
      have e1 : A ++ Lb :: (B₁ ++ ra :: B₂) = (A ++ Lb :: B₁) ++ ra :: B₂ := by simp
      have e2 : A ++ rc :: z :: Lb :: (B₁ ++ ra :: B₂) = (A ++ rc :: z :: Lb :: B₁) ++ ra :: B₂ := by simp
      have hndQ' := hndQ
      rw [e1] at hndQ'
      have hnd' := hnd
      rw [e2] at hnd'
      rw [e1, e2, drop_after_mid hndQ', drop_after_mid hnd']
      exact len_flatMap_congr fun i hi => by
        rw [hother i (by simp [hi]) (fun e => (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1 (e ▸ hi))]

end Lists2

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

open Classical in
/-- **The white face around `z` in normal form**: its surviving darts are `A ++ L b :: B`, and its reading, cut at
`R (L z)` when the content is rotated, reads the darts `A ++ R (L z) :: z :: L b :: B`, the last first. -/
theorem M2Run.W_normal (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) {W : List ℕ × List (List RItem) × ℕ} (hW : W ∈ r.faces)
    (hzW : r.m2z d ∈ W.1) :
    ∃ A B, W.1.filter (r.graph.m2Keep (r.m2z d)) = A ++ r.graph.L (r.graph.R (r.m2z d)) :: B ∧
      (A ++ r.graph.R (r.graph.L (r.m2z d)) :: r.m2z d :: r.graph.L (r.graph.R (r.m2z d)) :: B).Nodup ∧
      (∀ i, i ∈ A ++ r.graph.R (r.graph.L (r.m2z d)) :: r.m2z d :: r.graph.L (r.graph.R (r.m2z d)) :: B ↔ i ∈ W.1) ∧
      (if r.m2Wrap d = true then
        (W.2.1.take (W.1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).reverse.flatten ++
          (W.2.1.drop (W.1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).reverse.flatten
        else Record.faceReading W) =
        (A ++ r.graph.R (r.graph.L (r.m2z d)) :: r.m2z d :: r.graph.L (r.graph.R (r.m2z d)) :: B).reverse.flatMap
          (faceItems W) := by
  obtain ⟨W₀, hW₀, hzW₀, hrcW₀, hLbW₀, hcases⟩ := R.W_cases hu hI
  have e₀ := face_of_dart hI hW₀ hW hzW₀ hzW
  subst e₀
  set z := r.m2z d with hz
  set rc := r.graph.R (r.graph.L z) with hrc
  set Lb := r.graph.L (r.graph.R z) with hLb
  set keep := r.graph.m2Keep z with hkeep
  set E := faceItems W₀ with hE
  set L : ℕ → List ℕ := fun i => readingLegs r.program nm (E i) with hL
  have hnd : W₀.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 W₀ hW₀
  have hlen := hI.facesNodup.2.2 W₀ hW₀
  have hent : W₀.2.1 = W₀.1.map E := face_entries_eq W₀ hnd hlen
  have hWh : r.m2White d = W₀ := m2White_eq hI hW₀ hzW₀
  have hNd : ∀ l : List ℕ, readingLegs r.program nm (l.map E).reverse.flatten = l.reverse.flatMap L :=
    fun l => readingLegs_darts _ _ E l
  have hold : Record.faceReading W₀ = W₀.1.reverse.flatMap E := by
    rw [faceReading_eq_darts W₀ hnd hlen, ← List.map_reverse, List.flatMap_def]
  have hkeepi : ∀ i ∈ W₀.1, i ≠ rc → i ≠ z → keep i = true := by
    intro i hi h1 h2
    rcases R.face_dart_cases hu hI hW₀ hi with h | h | h
    · exact h
    · exact absurd h h2
    · exact absurd h h1
  have hkrc : keep rc = false := by simp [hkeep, DartCode.m2Keep, hrc]
  have hkz : keep z = false := by simp [hkeep, DartCode.m2Keep]
  have hkLb : keep Lb = true := R.Lb_keep
  have hcut : ∀ k, (W₀.2.1.take k).reverse.flatten ++ (W₀.2.1.drop k).reverse.flatten =
      (W₀.1.take k).reverse.flatMap E ++ (W₀.1.drop k).reverse.flatMap E := by
    intro k
    rw [hent, ← List.map_take, ← List.map_drop, ← List.map_reverse, ← List.map_reverse, List.flatMap_def,
      List.flatMap_def]
  have hRot : r.m2RotItems d = [] ↔ (W₀.2.1.drop (W₀.1.idxOf rc)).reverse.flatten = [] := by
    unfold Record.m2RotItems
    rw [hWh]
    exact List.map_eq_nil_iff
  have hWrap : r.m2Wrap d = true ↔
      W₀.1.idxOf Lb < W₀.1.idxOf rc ∧ (W₀.2.1.drop (W₀.1.idxOf rc)).reverse.flatten ≠ [] := by
    unfold Record.m2Wrap
    rw [hWh]
    simp only [ne_eq, hRot, decide_eq_true_eq]
    exact ⟨fun h => h.2.2, fun h => ⟨hLbW₀, hrcW₀, h⟩⟩
  rcases hcases with ⟨A, B, hW1⟩ | ⟨B, hW1⟩ | ⟨B, hW1⟩
  · have hnd1 := hnd
    rw [hW1] at hnd1
    obtain ⟨i1, i2⟩ := idx_together hnd1
    have hwrap : r.m2Wrap d = false := by
      by_contra hw
      have := (hWrap.mp (by simpa using hw)).1
      rw [hW1, i1, i2] at this
      omega
    refine ⟨A, B, ?_, hnd1, fun i => by rw [hW1], ?_⟩
    · have hA : ∀ i ∈ A, keep i = true := fun i hi => hkeepi i (by rw [hW1]; simp [hi])
          (fun e => (List.nodup_append.mp hnd1).2.2 i hi rc (by simp) e)
          (fun e => (List.nodup_append.mp hnd1).2.2 i hi z (by simp) e)
      have h2 := List.nodup_cons.mp (List.nodup_append.mp hnd1).2.1
      have h3 := List.nodup_cons.mp h2.2
      have h4 := List.nodup_cons.mp h3.2
      have hB : ∀ i ∈ B, keep i = true := fun i hi => hkeepi i (by rw [hW1]; simp [hi])
          (fun e => h2.1 (by simp [← e, hi])) (fun e => h3.1 (by simp [← e, hi]))
      rw [hW1, List.filter_append, List.filter_eq_self.mpr hA, List.filter_cons_of_neg (by simp [hkrc]),
        List.filter_cons_of_neg (by simp [hkz]), List.filter_cons_of_pos hkLb, List.filter_eq_self.mpr hB]
    · rw [hwrap]
      simp only [Bool.false_eq_true, ite_false]
      rw [hold, hW1]
  · have hnd1 := hnd
    rw [hW1] at hnd1
    obtain ⟨i1, i2⟩ := idx_at_z hnd1
    have h1 := List.nodup_cons.mp hnd1
    have h1' := List.nodup_cons.mp h1.2
    have h2 := List.nodup_append.mp h1'.2
    have hB : ∀ i ∈ B, keep i = true := fun i hi => hkeepi i (by rw [hW1]; simp [hi])
      (fun e => h2.2.2 i hi rc (by simp) e) (fun e => h1.1 (by simp [← e, hi]))
    have hp : W₀.1.Perm ([] ++ rc :: z :: Lb :: B) := by
      rw [hW1]
      have := List.perm_append_singleton rc (z :: Lb :: B)
      simpa using this
    have hndN : ([] ++ rc :: z :: Lb :: B).Nodup := hp.nodup_iff.mp hnd
    have htk : W₀.1.take (W₀.1.idxOf rc) = z :: Lb :: B := by
      rw [hW1, i1]; simp [List.take_append_of_le_length]
    have hdr : W₀.1.drop (W₀.1.idxOf rc) = [rc] := by
      rw [hW1, i1]; simp [List.drop_append_of_le_length]
    refine ⟨[], B, ?_, hndN, fun i => ?_, ?_⟩
    · rw [hW1, List.filter_cons_of_neg (by simp [hkz]), List.filter_cons_of_pos hkLb, List.filter_append,
        List.filter_eq_self.mpr hB]
      simp [List.filter_cons, hkrc]
    · exact hp.mem_iff.symm
    · split_ifs with hw
      · rw [hcut, htk, hdr]
        simp [List.append_assoc]
      · have hnil : E rc = [] := by
          by_contra hne
          apply hw
          refine hWrap.mpr ⟨by rw [hW1, i1, i2]; omega, fun h => hne ?_⟩
          rw [hent, ← List.map_drop, hdr] at h
          simpa using h
        rw [hold, hW1]
        simp [List.append_assoc, hnil]
  · have hnd1 := hnd
    rw [hW1] at hnd1
    obtain ⟨i1, i2⟩ := idx_at_Lb hnd1
    have h1 := List.nodup_cons.mp hnd1
    have h2 := List.nodup_append.mp h1.2
    have hB : ∀ i ∈ B, keep i = true := fun i hi => hkeepi i (by rw [hW1]; simp [hi])
      (fun e => h2.2.2 i hi rc (by simp) e) (fun e => h2.2.2 i hi z (by simp) e)
    have hp : W₀.1.Perm ([] ++ rc :: z :: Lb :: B) := by
      rw [hW1]
      have := List.perm_append_comm (l₁ := Lb :: B) (l₂ := [rc, z])
      simpa using this
    have hndN : ([] ++ rc :: z :: Lb :: B).Nodup := hp.nodup_iff.mp hnd
    have htk : W₀.1.take (W₀.1.idxOf rc) = Lb :: B := by
      rw [hW1, i1]; simp [List.take_append_of_le_length]
    have hdr : W₀.1.drop (W₀.1.idxOf rc) = [rc, z] := by
      rw [hW1, i1]; simp [List.drop_append_of_le_length]
    refine ⟨[], B, ?_, hndN, fun i => ?_, ?_⟩
    · rw [hW1, List.filter_cons_of_pos hkLb, List.filter_append, List.filter_eq_self.mpr hB]
      simp [List.filter_cons, hkrc, hkz]
    · exact hp.mem_iff.symm
    · split_ifs with hw
      · rw [hcut, htk, hdr]
        simp [List.append_assoc]
      · have hnil : E z = [] ∧ E rc = [] := by
          by_contra hne
          apply hw
          refine hWrap.mpr ⟨by rw [hW1, i1, i2]; omega, fun h => hne ?_⟩
          rw [hent, ← List.map_drop, hdr] at h
          simpa using h
        rw [hold, hW1]
        simp [List.append_assoc, hnil.1, hnil.2]

open Classical in
/-- **The reading of the white face around `z` after the contraction when `ra` is on it**: the old legs, cut at
`R (L z)` when the content is rotated, with `yf` and `ys` reversed inserted at the letter position of the cups. -/
theorem M2Run.whole_W_ra (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) (hlive : r.m2Tx d ≠ .equality .nil)
    (hYs : intervalPieces (r.m2Fz d) ≠ [] → ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = ys.length)
    (hYo : intervalPieces (r.m2Fz d) ≠ [] →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length)
    (hmov : readingLegs (r.m2Nf d).2.1.1 (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys)
      (intervalItems (r.m2Fz d)) = yf)
    (hps0 : intervalPieces (r.m2Fz d) = [] → ys = [] ∧ r.m2OldLegs nm d = [])
    {W : List ℕ × List (List RItem) × ℕ} (hW : W ∈ r.faces) (hzW : r.m2z d ∈ W.1) (hra : r.m2Ra d ∈ W.1) :
    ∃ P S, readingLegs r.program nm (if r.m2Wrap d = true then
        (W.2.1.take (W.1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).reverse.flatten ++
          (W.2.1.drop (W.1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).reverse.flatten
        else Record.faceReading W) = P ++ S ∧
      readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (Record.faceReading (r.m2Face d W)) =
        P ++ (yf ++ ys.reverse) ++ S ∧ P.length = r.m2Pos d := by
  obtain ⟨A, B, hfilt, hndV, hmemV, hview⟩ := R.W_normal hu hI hW hzW
  set z := r.m2z d with hz
  set rc := r.graph.R (r.graph.L z) with hrc
  set Lb := r.graph.L (r.graph.R z) with hLb
  set keep := r.graph.m2Keep z with hkeep
  set L : ℕ → List ℕ := fun i => readingLegs r.program nm (faceItems W i) with hL
  set L' : ℕ → List ℕ := fun i => readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d W i) with hL'
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  have hkLb : keep Lb = true := R.Lb_keep
  have hLbW : Lb ∈ W.1 := (hmemV Lb).mp (by simp)
  have hrcW : rc ∈ W.1 := (hmemV rc).mp (by simp)
  have hmemQ : ∀ i ∈ A ++ B, i ∈ W.1.filter keep := fun i hi => by
    rw [hfilt]; rcases List.mem_append.mp hi with h | h <;> simp [h]
  have hneLb : ∀ i ∈ A ++ B, i ≠ Lb := by
    intro i hi e
    subst e
    have h := List.nodup_append.mp hndV
    rcases List.mem_append.mp hi with h' | h'
    · exact h.2.2 _ h' _ (by simp) rfl
    · have h2 := List.nodup_cons.mp h.2.1
      have h3 := List.nodup_cons.mp h2.2
      exact (List.nodup_cons.mp h3.2).1 h'
  have hif2 : (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else r.m2OldLegs nm d) =
      r.m2OldLegs nm d := by
    split_ifs with hs
    · exact ((hps0 ((R.stub_iff hu hI hlive).mp hs)).2).symm
    · rfl
  have hif1 : (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else ys.reverse) = ys.reverse := by
    split_ifs with hs
    · rw [(hps0 ((R.stub_iff hu hI hlive).mp hs)).1]; rfl
    · rfl
  have hOL := R.oldLegs_W hu hI hW hzW
  have hsplit : L (r.m2Ra d) = readingLegs r.program nm ((faceItems W (r.m2Ra d)).take na) ++
      readingLegs r.program nm ((faceItems W (r.m2Ra d)).drop na) := by
    simp only [hL]; rw [← readingLegs_app_fuse, List.take_append_drop]
  have hN' : readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (Record.faceReading (r.m2Face d W)) =
      (A ++ Lb :: B).reverse.flatMap L' := by rw [readingLegs_m2Face, hfilt]
  have hpos := R.m2Pos_gen hu hI hD (r.m2Naming nm d yf ys) hW hra
  rw [hfilt] at hpos
  rw [hview, readingLegs_flatMap_darts, hN']
  by_cases heq : r.m2Ra d = Lb
  · have hLb' : L' Lb = readingLegs r.program nm ((faceItems W (r.m2Ra d)).take na) ++ (yf ++ ys.reverse) ++
        (readingLegs r.program nm ((faceItems W (r.m2Ra d)).drop na) ++ (L z ++ L rc)) := by
      have h := R.dart_raLb hu hI hD yf ys hW hra heq
        (fun hn => hYs (fun hp => hn ((R.stub_iff hu hI hlive).mpr hp)))
        (fun hn => hYo (fun hp => hn ((R.stub_iff hu hI hlive).mpr hp)))
      rw [hif1, hif2, hmov] at h
      show readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d W Lb) = _
      rw [← heq, h]
      simp only [List.append_assoc, hna]
      rw [hOL]
    have hsplit' : L Lb = readingLegs r.program nm ((faceItems W (r.m2Ra d)).take na) ++
        readingLegs r.program nm ((faceItems W (r.m2Ra d)).drop na) := by rw [← heq]; exact hsplit
    obtain ⟨P, S, h1, h2, h3⟩ := wraLb_list hndV
      (fun i hi => R.dart_other hu hI hD yf ys hW (List.mem_of_mem_filter (hmemQ i hi))
        (List.mem_filter.mp (hmemQ i hi)).2 (fun e => hneLb i hi (e.trans heq)) (hneLb i hi)) hLb' hsplit'
    refine ⟨P, S, h1, h2, ?_⟩
    rw [h3, hpos, hna, heq]
  · have hLbne : Lb ≠ r.m2Ra d := Ne.symm heq
    have hLb' : L' Lb = L Lb ++ (L z ++ L rc) := by
      have h1 := R.dart_Lb hu hI hD yf ys hW hLbW hLbne
        (fun hn => hYo (fun hp => hn ((R.stub_iff hu hI hlive).mpr hp)))
      rw [hif2] at h1
      show readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d W Lb) = _
      rw [h1, List.append_assoc, hOL]
    have hra' : L' (r.m2Ra d) = readingLegs r.program nm ((faceItems W (r.m2Ra d)).take na) ++ (yf ++ ys.reverse) ++
        readingLegs r.program nm ((faceItems W (r.m2Ra d)).drop na) := by
      have h := R.dart_ra hu hI hD yf ys hW hra heq
        (fun hn => hYs (fun hp => hn ((R.stub_iff hu hI hlive).mpr hp)))
      rw [hif1, hmov] at h
      show readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d W (r.m2Ra d)) = _
      rw [h]; simp only [List.append_assoc, hna]
    have hraAB : r.m2Ra d ∈ A ++ B := by
      have h := (hmemV (r.m2Ra d)).mpr hra
      have hrc' := (R.rc_ne hu).1
      have hz' : r.m2Ra d ≠ z := fun e => by
        have := R.ra_keep hu; rw [e] at this; simp [DartCode.m2Keep] at this; exact this.1.1.1 rfl
      simp only [List.mem_append, List.mem_cons] at h ⊢
      rcases h with h | h | h | h | h
      · exact Or.inl h
      · exact absurd h.symm hrc'
      · exact absurd h hz'
      · exact absurd h heq
      · exact Or.inr h
    obtain ⟨P, S, h1, h2, h3⟩ := wra_list hndV hraAB
      (fun i hi hne => R.dart_other hu hI hD yf ys hW (List.mem_of_mem_filter (hmemQ i hi))
        (List.mem_filter.mp (hmemQ i hi)).2 hne (hneLb i hi)) hLb' hra' hsplit
    refine ⟨P, S, h1, h2, ?_⟩
    rw [h3, hpos]

/-- A list of darts cut at one of its darts, read backwards through the items at its darts. -/
theorem flatMap_cut_at {l : List ℕ} (hnd : l.Nodup) {a : ℕ} (ha : a ∈ l) (E : ℕ → List RItem) (n : ℕ) :
    l.reverse.flatMap E = ((l.drop (l.idxOf a + 1)).reverse.flatMap E ++ (E a).take n) ++
      ((E a).drop n ++ (l.take (l.idxOf a)).reverse.flatMap E) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem ha
  rw [drop_after_mid hnd, idxOf_mid hnd, List.take_left]
  have h := List.take_append_drop n (E a)
  simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]
  rw [← List.append_assoc ((E a).take n) ((E a).drop n), h]

open Classical in
/-- **The cut of the reading of the face of `ra` at the letter position of the cups lies between two items**: the
reading, cut at `R (L z)` for the white face around `z` when its content is rotated, is `Pi ++ Si` with the letters of
`Pi` the position of the cups. -/
theorem M2Run.cut_items (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st)
    (hYo : intervalPieces (r.m2Fz d) ≠ [] →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length)
    (hps0 : intervalPieces (r.m2Fz d) = [] → r.m2OldLegs nm d = [])
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) :
    ∃ Pi Si : List RItem, (if r.m2Wrap d = true ∧ r.m2z d ∈ f.1 then
        (f.2.1.take (f.1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).reverse.flatten ++
          (f.2.1.drop (f.1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).reverse.flatten
        else Record.faceReading f) = Pi ++ Si ∧ itemLetters r.program Pi = r.m2Pos d := by
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  have hlen := hI.facesNodup.2.2 f hf
  have hL : ∀ l : List ℕ, readingLegs r.program nm (l.flatMap (faceItems f)) =
      l.flatMap fun i => readingLegs r.program nm (faceItems f i) := fun l => readingLegs_flatMap_darts _ _ l _
  by_cases hzf : r.m2z d ∈ f.1
  · obtain ⟨A, B, hfilt, hndV, hmemV, hview⟩ := R.W_normal hu hI hf hzf
    have hc : (r.m2Wrap d = true ∧ r.m2z d ∈ f.1) ↔ r.m2Wrap d = true := ⟨fun h => h.1, fun h => ⟨h, hzf⟩⟩
    simp only [hc]
    rw [hview]
    have hraV : r.m2Ra d ∈ A ++ r.graph.R (r.graph.L (r.m2z d)) :: r.m2z d :: r.graph.L (r.graph.R (r.m2z d)) :: B :=
      (hmemV _).mpr hra
    refine ⟨_, _, flatMap_cut_at hndV hraV (faceItems f) na, ?_⟩
    rw [← length_readingLegs r.program nm, readingLegs_app_fuse, List.length_append, hL,
      R.m2Pos_gen hu hI hD (r.m2Naming nm d [] []) hf hra, hfilt]
    congr 1
    have hraQ : r.m2Ra d ∈ A ++ r.graph.L (r.graph.R (r.m2z d)) :: B := by
      rw [← hfilt]; exact List.mem_filter.mpr ⟨hra, R.ra_keep hu⟩
    have hmemQ : ∀ i ∈ A ++ B, i ∈ f.1.filter (r.graph.m2Keep (r.m2z d)) := fun i hi => by
      rw [hfilt]; rcases List.mem_append.mp hi with h | h <;> simp [h]
    have hneLb : ∀ i ∈ A ++ B, i ≠ r.graph.L (r.graph.R (r.m2z d)) := by
      intro i hi e
      subst e
      have h := List.nodup_append.mp hndV
      rcases List.mem_append.mp hi with h' | h'
      · exact h.2.2 _ h' _ (by simp) rfl
      · have h2 := List.nodup_cons.mp h.2.1
        have h3 := List.nodup_cons.mp h2.2
        exact (List.nodup_cons.mp h3.2).1 h'
    refine (after_len hndV hraQ (fun i hi hne => R.dart_other hu hI hD [] [] hf
      (List.mem_of_mem_filter (hmemQ i hi)) (List.mem_filter.mp (hmemQ i hi)).2 hne (hneLb i hi))
      (fun hne => ?_)).symm
    -- `ra` is not `L b`: the first neighbour is no leg that ends nowhere
    have hlive : r.m2Tx d ≠ .equality .nil := by
      intro htx
      exact hne (R.x_deg2 hu (by rw [htx]; rfl)).2
    have hLbW : r.graph.L (r.graph.R (r.m2z d)) ∈ f.1 := (hmemV _).mp (by simp)
    have hif2 : (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else r.m2OldLegs nm d) =
        r.m2OldLegs nm d := by
      split_ifs with hs
      · exact (hps0 ((R.stub_iff hu hI hlive).mp hs)).symm
      · rfl
    have h1 := R.dart_Lb hu hI hD [] [] hf hLbW (Ne.symm hne)
      (fun hn => hYo (fun hp => hn ((R.stub_iff hu hI hlive).mpr hp)))
    rw [hif2] at h1
    rw [h1, List.append_assoc, R.oldLegs_W hu hI hf hzf]
    simp only [List.length_append]
  · have hc : ¬ (r.m2Wrap d = true ∧ r.m2z d ∈ f.1) := fun h => hzf h.2
    rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
    have hLb : r.graph.L (r.graph.R (r.m2z d)) ∉ f.1 := by
      intro h
      obtain ⟨W, hW, hzW, -, hLbW⟩ := R.W_face hu hI
      exact hzf (face_of_dart hI hW hf hLbW h ▸ hzW)
    rw [faceReading_eq_darts f hnd hlen, ← List.map_reverse, ← List.flatMap_def]
    refine ⟨_, _, flatMap_cut_at hnd hra (faceItems f) na, ?_⟩
    rw [← length_readingLegs r.program nm, readingLegs_app_fuse, List.length_append, hL,
      R.m2Pos_eq hu hI hD hf hra hLb]

/-- **With a leg that ends nowhere at the first neighbour**, the entry of `ra` has no item after the stretch of
`a`. -/
theorem M2Run.dead_drop (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (htx : r.m2Tx d = .equality .nil)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) :
    (faceItems f (r.m2Ra d)).drop (r.stretchItems (r.graph.R (r.m2Ra d))).length = [] := by
  obtain ⟨v, hv, rest, pre, hM, hmem, hitems, hnext, hpre, -, hhv, -, hhw, -⟩ := R.x_contour hu
  obtain ⟨hTnd, hTL, hTw, hmap, hlegs⟩ := R.tx_facts hu hI hD
  have htrr : (r.treeAt (r.m2Ra d)).2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hmem)
  have he := R.ra_enum
  obtain ⟨-, hsD⟩ := R.entry_at_corner hu hI hD hf (w := st.S.left⁻¹ (st.S.right R.x₀)) (by rw [he]; exact hra) hv
    (by rw [right_inv_facePerm]; exact hhv) (by rw [right_inv_facePerm]; exact hhw) hM.1 htrr
  rw [he] at hsD
  rw [List.eq_nil_iff_forall_not_mem]
  intro it hit
  have := hmap it (hsD it hit)
  rw [htx] at this
  exact List.not_mem_nil this

end SymPlGH.Paper.Section14Record
