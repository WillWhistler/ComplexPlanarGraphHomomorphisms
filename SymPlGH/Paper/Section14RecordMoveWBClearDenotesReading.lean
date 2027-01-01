module

public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesContents
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvContents

/-!
# The readings of the faces after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`)

The reading of a face of the record runs through the entries of its darts against the listing (`entLegs`). After the
pass at `k` the old legs of the moved stretch leave the start of the entry of `a` and end the entry of `b`, which
comes just after `a` in its face, so the reading of that face does not change (`entLegs_shift`); the reading of the
face of `k` gains the renamed legs and the strip legs at the letter `passPos` (`PassAt.next_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- The legs of the entries of a list of darts, read against the listing. -/
def entLegs (E : ℕ → List ℕ) (L : List ℕ) : List ℕ := (L.map E).reverse.flatten

theorem entLegs_append (E : ℕ → List ℕ) (A B : List ℕ) : entLegs E (A ++ B) = entLegs E B ++ entLegs E A := by
  simp [entLegs]

theorem entLegs_cons (E : ℕ → List ℕ) (x : ℕ) (L : List ℕ) : entLegs E (x :: L) = entLegs E L ++ E x := by
  simp [entLegs]

theorem entLegs_congr {E E' : ℕ → List ℕ} {L : List ℕ} (h : ∀ x ∈ L, E' x = E x) : entLegs E' L = entLegs E L := by
  unfold entLegs
  rw [List.map_congr_left h]

/-- **Legs moved from the start of the entry of `a` to the end of the entry of `b` after it keep the reading.** -/
theorem entLegs_shift {E E' : ℕ → List ℕ} {a b n : ℕ} {L₁ L₂ : List ℕ} (ha : E' a = (E a).drop n)
    (hb : E' b = E b ++ (E a).take n) (h : ∀ x ∈ L₁ ++ L₂, E' x = E x) :
    entLegs E' (L₁ ++ a :: b :: L₂) = entLegs E (L₁ ++ a :: b :: L₂) := by
  simp only [entLegs_append, entLegs_cons, ha, hb]
  rw [entLegs_congr (fun x hx => h x (List.mem_append_left _ hx)),
    entLegs_congr (fun x hx => h x (List.mem_append_right _ hx))]
  simp [List.append_assoc]

/-- The place of an element in a list without repetition is unique. -/
theorem split_unique_nodup {α : Type} [DecidableEq α] {x : α} : ∀ {A B A' B' : List α}, (A ++ x :: B).Nodup →
    A ++ x :: B = A' ++ x :: B' → A = A' ∧ B = B'
  | [], B, [], B', _, h => ⟨rfl, by simpa using h⟩
  | [], B, y :: A', B', hnd, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd (List.mem_append_right _ List.mem_cons_self) (List.nodup_cons.mp hnd).1
  | y :: A, B, [], B', hnd, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd (List.mem_append_right _ List.mem_cons_self) (List.nodup_cons.mp hnd).1
  | y :: A, B, z :: A', B', hnd, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h'⟩ := h
      obtain ⟨e₁, e₂⟩ := split_unique_nodup (List.nodup_cons.mp hnd).2 h'
      exact ⟨by rw [e₁], e₂⟩

/-- **Two consecutive members lie on one side of a third.** -/
theorem pair_side {α : Type} [DecidableEq α] {a b k : α} {pre post A B : List α}
    (hnd : (A ++ k :: B).Nodup) (h : pre ++ a :: b :: post = A ++ k :: B) (ha : k ≠ a) (hb : k ≠ b) :
    (∃ A₁ A₂, A = A₁ ++ a :: b :: A₂) ∨ ∃ B₁ B₂, B = B₁ ++ a :: b :: B₂ := by
  have hk : k ∈ pre ++ a :: b :: post := by rw [h]; simp
  simp only [List.mem_append, List.mem_cons] at hk
  rcases hk with hk | hk | hk | hk
  · obtain ⟨M, B', rfl⟩ := List.append_of_mem hk
    have e : M ++ k :: B' ++ a :: b :: post = M ++ k :: (B' ++ a :: b :: post) := by simp
    rw [e] at h
    obtain ⟨-, rfl⟩ := split_unique_nodup (h ▸ hnd) h
    exact Or.inr ⟨B', post, rfl⟩
  · exact absurd hk ha
  · exact absurd hk hb
  · obtain ⟨M, B', rfl⟩ := List.append_of_mem hk
    have e : pre ++ a :: b :: (M ++ k :: B') = (pre ++ a :: b :: M) ++ k :: B' := by simp
    rw [e] at h
    obtain ⟨rfl, -⟩ := split_unique_nodup (h ▸ hnd) h
    exact Or.inl ⟨pre, M, rfl⟩

theorem idxOf_append_self {α : Type} [DecidableEq α] {x : α} : ∀ {A : List α} (B : List α), x ∉ A →
    (A ++ x :: B).idxOf x = A.length
  | [], B, _ => by simp
  | y :: A, B, h => by
      have hy : y ≠ x := fun e => h (e ▸ List.mem_cons_self)
      rw [List.cons_append, List.idxOf_cons_ne _ hy, idxOf_append_self B (fun h' => h (List.mem_cons_of_mem _ h'))]
      rfl

/-- The letters of a list of items are the number of their legs. -/
theorem itemLetters_eq_length (ws : WordProgram) (nm : Naming) (l : List RItem) :
    itemLetters ws l = (readingLegs ws nm l).length := by
  unfold itemLetters readingLegs
  rw [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun it _ => ?_
  simp [RItem.legs, length_names]

/-- The legs of the items of the darts of a list, read against the listing. -/
theorem readingLegs_reverse_flatMap (ws : WordProgram) (nm : Naming) (g : ℕ → List RItem) (L : List ℕ) :
    readingLegs ws nm (L.reverse.flatMap g) = entLegs (fun j => readingLegs ws nm (g j)) L := by
  unfold entLegs
  rw [List.flatMap_def, readingLegs_flatten, List.map_map, List.map_reverse]
  rfl

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

namespace PassAt

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}
  (P : PassAt Kt K letters decs PM r nm e st r₀ ds T k yf ys)
include P

/-- The reading of a face of the record, on legs. -/
theorem faceReading_legs {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) :
    readingLegs r.program nm (Record.faceReading f) =
      entLegs (fun j => readingLegs r.program nm (faceItems f j)) f.1 := by
  have hl := P.stage.facesNodup.2.2 f hff
  have hn := face_nodup P.stage hff
  unfold Record.faceReading
  rw [← map_faceItems hl hn, ← List.map_reverse, ← List.flatMap_def, readingLegs_reverse_flatMap]

/-- The entry of `a` starts with the old legs of the moved stretch. -/
theorem entry_a_take {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) (ha : r.passA (e k).val ∈ f.1) :
    (readingLegs r.program nm (faceItems f (r.passA (e k).val))).take
      (intervalLegs (st.fringes (st.S.left k))).length = intervalLegs (st.fringes (st.S.left k)) := by
  have hS := P.stage
  have hs := P.spot
  have hkf := P.kfree_entry hff ha (passA_ne_b hS hs) hs.a_ne
  have hO := passO_a hS hs hff ha
  unfold Record.passO at hO
  rw [map_passRel_of_kfree hkf] at hO
  have hOL : readingLegs r.program nm (r.passMoved (e k).val) = intervalLegs (st.fringes (st.S.left k)) :=
    P.legs_eq.symm
  rw [hO, readingLegs_cat, hOL]
  exact List.take_left

/-- **The readings of the faces after the pass**, on legs (`b ≠ k`): a face without `k` reads as before; the face
of `k` reads the renamed legs and the strip legs at the letter `passPos`. -/
theorem next_reading (hbk : r.passB (e k).val ≠ (e k).val) {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) :
    ((e k).val ∉ f.1 → entLegs (fun j => readingLegs (r.passWs (e k).val) P.nm' (r.passE (e k).val f j)) f.1 =
        entLegs (fun j => readingLegs r.program nm (faceItems f j)) f.1) ∧
      ((e k).val ∈ f.1 → ∃ Pr Sf : List ℕ, entLegs (fun j => readingLegs r.program nm (faceItems f j)) f.1 = Pr ++ Sf ∧
        entLegs (fun j => readingLegs (r.passWs (e k).val) P.nm' (r.passE (e k).val f j)) f.1 =
          Pr ++ (yf ++ ys.reverse) ++ Sf ∧ Pr.length = r.passPos (e k).val) := by
  have hS := P.stage
  have hs := P.spot
  have hab := passA_ne_b hS hs
  have hak := hs.a_ne
  have hnd := face_nodup hS hff
  set E := fun j => readingLegs r.program nm (faceItems f j) with hE
  set E' := fun j => readingLegs (r.passWs (e k).val) P.nm' (r.passE (e k).val f j) with hE'
  have hEq := fun j (hj : j ∈ f.1) => P.entry_legs hbk hff hj
  have hother : ∀ x ∈ f.1, x ≠ r.passA (e k).val → x ≠ r.passB (e k).val → x ≠ (e k).val → E' x = E x := by
    intro x hx h₁ h₂ h₃
    simp only [hE, hE', hEq x hx, if_neg h₁, if_neg h₂, if_neg h₃]
  -- the face of `a` holds `b` just after `a`
  obtain ⟨fa, hfa, pre, post, hfe⟩ := hs.face_a
  have hfa_a : r.passA (e k).val ∈ fa.1 := by rw [hfe]; simp
  have hfa_b : r.passB (e k).val ∈ fa.1 := by rw [hfe]; simp
  have hshift : r.passA (e k).val ∈ f.1 → f = fa := fun ha => face_unique hS hff hfa ha hfa_a
  have hb_a : r.passB (e k).val ∈ f.1 → f = fa := fun hb => face_unique hS hff hfa hb hfa_b
  have hA : r.passA (e k).val ∈ f.1 → E' (r.passA (e k).val) =
      (E (r.passA (e k).val)).drop (intervalLegs (st.fringes (st.S.left k))).length := by
    intro ha; simp [hE, hE', hEq _ ha]
  have hB : r.passA (e k).val ∈ f.1 → E' (r.passB (e k).val) =
      E (r.passB (e k).val) ++ (E (r.passA (e k).val)).take (intervalLegs (st.fringes (st.S.left k))).length := by
    intro ha
    have hb : r.passB (e k).val ∈ f.1 := by rw [hshift ha]; exact hfa_b
    simp only [hE, hE', hEq _ hb, Ne.symm hab, if_false, if_true]
    rw [P.entry_a_take hff ha]
  -- a part of the face without `k`, holding both `a` and `b` consecutively or neither, reads as before
  have part : ∀ L : List ℕ, (∀ x ∈ L, x ∈ f.1) → (e k).val ∉ L → L.Nodup →
      ((∃ L₁ L₂, L = L₁ ++ r.passA (e k).val :: r.passB (e k).val :: L₂) ∨
        (r.passA (e k).val ∉ L ∧ r.passB (e k).val ∉ L)) → entLegs E' L = entLegs E L := by
    intro L hL hkL hLnd hcase
    rcases hcase with ⟨L₁, L₂, rfl⟩ | ⟨hna, hnb⟩
    · have ha : r.passA (e k).val ∈ f.1 := hL _ (by simp)
      refine entLegs_shift (hA ha) (hB ha) fun x hx => ?_
      have hx' : x ∈ L₁ ++ r.passA (e k).val :: r.passB (e k).val :: L₂ := by
        rcases List.mem_append.mp hx with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      have hdis := (List.nodup_append.mp hLnd)
      have hxab : x ≠ r.passA (e k).val ∧ x ≠ r.passB (e k).val := by
        rcases List.mem_append.mp hx with h | h
        · exact ⟨hdis.2.2 x h _ (by simp), hdis.2.2 x h _ (by simp)⟩
        · have h2 := hdis.2.1
          rw [List.nodup_cons, List.nodup_cons] at h2
          exact ⟨fun e => h2.1 (e ▸ List.mem_cons_of_mem _ h), fun e => h2.2.1 (e ▸ h)⟩
      have hxa := hxab.1
      have hxb := hxab.2
      exact hother x (hL x hx') hxa hxb (fun h => hkL (h ▸ hx'))
    · exact entLegs_congr fun x hx => hother x (hL x hx) (fun h => hna (h ▸ hx)) (fun h => hnb (h ▸ hx))
        (fun h => hkL (h ▸ hx))
  constructor
  · intro hk
    by_cases ha : r.passA (e k).val ∈ f.1
    · have hf := hshift ha
      refine part f.1 (fun _ h => h) hk hnd (Or.inl ⟨pre, post, by rw [hf, hfe]⟩)
    · have hb : r.passB (e k).val ∉ f.1 := fun hb => ha (by rw [hb_a hb]; exact hfa_a)
      exact part f.1 (fun _ h => h) hk hnd (Or.inr ⟨ha, hb⟩)
  · intro hk
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hk
    have hnd' : (A ++ (e k).val :: B).Nodup := hAB ▸ hnd
    have hkA : (e k).val ∉ A := fun h => (List.nodup_middle.mp hnd' |> List.nodup_cons.mp).1 (List.mem_append_left _ h)
    have hkB : (e k).val ∉ B := fun h => (List.nodup_middle.mp hnd' |> List.nodup_cons.mp).1 (List.mem_append_right _ h)
    have hAnd : A.Nodup := (List.nodup_append.mp hnd').1
    have hBnd : B.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).2
    have hAf : ∀ x ∈ A, x ∈ f.1 := fun x hx => by rw [hAB]; exact List.mem_append_left _ hx
    have hBf : ∀ x ∈ B, x ∈ f.1 := fun x hx => by rw [hAB]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    have hsides : entLegs E' A = entLegs E A ∧ entLegs E' B = entLegs E B := by
      by_cases ha : r.passA (e k).val ∈ f.1
      · have hf := hshift ha
        have hL : pre ++ r.passA (e k).val :: r.passB (e k).val :: post = A ++ (e k).val :: B := by
          rw [← hfe, ← hf, hAB]
        rcases pair_side hnd' hL (Ne.symm hak) (fun h => hbk h.symm) with ⟨A₁, A₂, hA'⟩ | ⟨B₁, B₂, hB'⟩
        · have hdis := (List.nodup_append.mp hnd').2.2
          have hnB : r.passA (e k).val ∉ B ∧ r.passB (e k).val ∉ B :=
            ⟨fun h => hdis _ (by rw [hA']; simp) _ (List.mem_cons_of_mem _ h) rfl,
              fun h => hdis _ (by rw [hA']; simp) _ (List.mem_cons_of_mem _ h) rfl⟩
          exact ⟨part A hAf hkA hAnd (Or.inl ⟨A₁, A₂, hA'⟩), part B hBf hkB hBnd (Or.inr hnB)⟩
        · have hdis := (List.nodup_append.mp hnd').2.2
          have hnA : r.passA (e k).val ∉ A ∧ r.passB (e k).val ∉ A :=
            ⟨fun h => hdis _ h _ (List.mem_cons_of_mem _ (by rw [hB']; simp)) rfl,
              fun h => hdis _ h _ (List.mem_cons_of_mem _ (by rw [hB']; simp)) rfl⟩
          exact ⟨part A hAf hkA hAnd (Or.inr hnA), part B hBf hkB hBnd (Or.inl ⟨B₁, B₂, hB'⟩)⟩
      · have hb : r.passB (e k).val ∉ f.1 := fun hb => ha (by rw [hb_a hb]; exact hfa_a)
        exact ⟨part A hAf hkA hAnd (Or.inr ⟨fun h => ha (hAf _ h), fun h => hb (hAf _ h)⟩),
          part B hBf hkB hBnd (Or.inr ⟨fun h => ha (hBf _ h), fun h => hb (hBf _ h)⟩)⟩
    have hEk : E' (e k).val = readingLegs r.program nm ((faceItems f (e k).val).take (r.passNR (e k).val)) ++
        (yf ++ ys.reverse) ++ readingLegs r.program nm ((faceItems f (e k).val).drop (r.passNR (e k).val)) := by
      simp [hE', hEq _ hk, Ne.symm hak, Ne.symm hbk]
    have hEk₀ : E (e k).val = readingLegs r.program nm ((faceItems f (e k).val).take (r.passNR (e k).val)) ++
        readingLegs r.program nm ((faceItems f (e k).val).drop (r.passNR (e k).val)) := by
      simp only [hE]; rw [← readingLegs_cat, List.take_append_drop]
    refine ⟨entLegs E B ++ readingLegs r.program nm ((faceItems f (e k).val).take (r.passNR (e k).val)),
      readingLegs r.program nm ((faceItems f (e k).val).drop (r.passNR (e k).val)) ++ entLegs E A, ?_, ?_, ?_⟩
    · rw [hAB, entLegs_append, entLegs_cons, hEk₀]; simp [List.append_assoc]
    · rw [hAB, entLegs_append, entLegs_cons, hEk, hsides.1, hsides.2]; simp [List.append_assoc]
    · -- the letter of the cut
      have hcf : r.passCupFace (e k).val = f := passCupFace_eq hS hs hff hk
      have hdrop : f.1.drop (f.1.idxOf (e k).val + 1) = B := by
        rw [hAB, idxOf_append_self B hkA,
          show A.length + 1 = (A ++ [(e k).val]).length by simp,
          show A ++ (e k).val :: B = (A ++ [(e k).val]) ++ B by simp, List.drop_left]
      unfold Record.passPos
      rw [hcf, hdrop, itemLetters_eq_length _ P.nm', readingLegs_reverse_flatMap,
        itemLetters_eq_length _ nm]
      rw [← hsides.2]
      simp only [List.length_append, hE']
      congr 1
      -- the letters of the old items of the stretch
      obtain ⟨more, hmore⟩ := P.ws_ext
      unfold readingLegs
      rw [List.length_flatMap, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun it hit => ?_
      have hlt := node_lt_of_entry hS hff hk (List.mem_of_mem_take hit)
      simp [RItem.legs, length_names, hmore, WordProgram.word_append _ _ hlt]

end PassAt

end SymPlGH.Paper.Section14Record
