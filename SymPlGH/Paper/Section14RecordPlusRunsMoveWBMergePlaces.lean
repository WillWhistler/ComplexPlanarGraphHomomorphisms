module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePortPlaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFacePairs

/-!
# The place of a port of an old target in the target of the merged content (Theorem 14.10, `The diagram`)

`place6`: a port `w` of the target of the content of one of the two merged faces, one of whose letters is no letter
of a closed side, stands at a place of the ports of the merged content (`mgPorts`), and the pairs of the merged
content (`Record.mgPairs6`) at its letters are the pairs of the face at its letters: the closings close the letters of
the closed sides only (`itemSlots_mid_key`, `Record.MergeRegions`), so they do not close `w`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The letters between the letters of `X₁` and those of `X₁ a b` are letters of `a` or of `b`. -/
theorem itemSlots_mid_key {r : Record} {X₁ X₂ : List RItem} {a b : RItem} {j : ℕ}
    (h1 : (Record.itemSlots Cat r X₁).length ≤ j)
    (h2 : j < (Record.itemSlots Cat r X₁).length + (Record.itemSlots Cat r [a, b]).length) :
    ∃ s, (Record.itemSlots Cat r (X₁ ++ a :: b :: X₂))[j]? = some s ∧ (s.1 = a.key ∨ s.1 = b.key) := by
  have e : X₁ ++ a :: b :: X₂ = X₁ ++ ([a, b] ++ X₂) := by simp
  have hget : (Record.itemSlots Cat r (X₁ ++ a :: b :: X₂))[j]? =
      (Record.itemSlots Cat r [a, b])[j - (Record.itemSlots Cat r X₁).length]? := by
    rw [e, itemSlots_append, itemSlots_append, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega)]
  have hlt : j - (Record.itemSlots Cat r X₁).length < (Record.itemSlots Cat r [a, b]).length := by omega
  refine ⟨_, by rw [hget, List.getElem?_eq_getElem hlt], ?_⟩
  obtain ⟨it, hit, hk⟩ := key_of_mem_itemSlots (List.getElem_mem hlt)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact .inl hk
  · exact .inr hk

theorem length_closeOTgt_gen {α : Type} {ws : WordProgram} {o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))}
    {W : List (ℕ × Bool)} {T : List α} (hf : CloseFits (Cat := Cat) (ws := ws) o W) (hT : T.length = Cat.pLen ws W) :
    (closeOTgt Cat ws o T).length = Cat.pLen ws (closeOPorts o W) := by
  cases o with
  | none => exact hT
  | some t =>
    obtain ⟨M, hWM, hM⟩ := hf _ rfl
    simp only [closeOTgt, closeOPorts, List.length_append, List.length_take, List.length_drop]
    rw [hT, hWM, pLen_append, pLen_append, pLen_append]
    omega

section Place

variable {r : Record} {fB fD : ℕ} {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
  {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {kP kR : ℕ} {WB WD : List (ℕ × Bool)}

/-- **A port of an old target after the juxtaposition.** -/
theorem placeT (zB : (Record.facePairs Cat K r fB).length = Cat.pLen r.program WB)
    (zD : (Record.facePairs Cat K r fD).length = Cat.pLen r.program WD)
    (h₁ : RotFits o₁ WB) (h₂ : RotFits o₂ WD) {fx : ℕ} {L R : List (ℕ × Bool)} {w : ℕ × Bool}
    (hW : (fx = fB ∧ WB = L ++ w :: R) ∨ (fx = fD ∧ WD = L ++ w :: R)) :
    ∃ LT RT, rotOPorts o₁ WB ++ rotOPorts o₂ WD = LT ++ w :: RT ∧ ∀ i < Cat.plen r.program w,
      (Record.mgPairsT Cat K r fB fD o₁ o₂)[Cat.pLen r.program LT + i]? =
        (Record.facePairs Cat K r fx)[Cat.pLen r.program L + i]? := by
  set ws := r.program
  have lRB : ((Record.facePairs Cat K r fB).rotate (Cat.rotOLen ws o₁)).length = Cat.pLen ws (rotOPorts o₁ WB) := by
    rw [List.length_rotate, zB, pLen_rotOPorts h₁]
  rcases hW with ⟨rfl, hW⟩ | ⟨rfl, hW⟩
  · obtain ⟨L₁, R₁, hr, hi⟩ := rotO_place (Cat := Cat) (ws := ws) (T := Record.facePairs Cat K r fx) h₁ zB hW
    obtain ⟨ha, hai⟩ := append_place_left (Cat := Cat) (ws := ws)
      (T₂ := (Record.facePairs Cat K r fD).rotate (Cat.rotOLen ws o₂)) (W₂ := rotOPorts o₂ WD) lRB hr
    exact ⟨L₁, R₁ ++ rotOPorts o₂ WD, ha, fun i hi' => (hai i hi').trans (hi i hi')⟩
  · obtain ⟨L₁, R₁, hr, hi⟩ := rotO_place (Cat := Cat) (ws := ws) (T := Record.facePairs Cat K r fx) h₂ zD hW
    obtain ⟨ha, hai⟩ := append_place_right (Cat := Cat) (ws := ws)
      (T₁ := (Record.facePairs Cat K r fB).rotate (Cat.rotOLen ws o₁)) (W₁ := rotOPorts o₁ WB) lRB hr
    exact ⟨rotOPorts o₁ WB ++ L₁, R₁, ha, fun i hi' => (hai i hi').trans (hi i hi')⟩

/-- **A port of an old target after the first closing and the last rotation.** -/
theorem place5 (hM : Record.MergeRegions Cat r fB fD o₁ o₂ o₅ o₃ o₆ kP kR)
    (lB : (Record.readingSlots Cat r fB).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).length)
    (lD : (Record.readingSlots Cat r fD).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).length)
    (zB : (Record.facePairs Cat K r fB).length = Cat.pLen r.program WB)
    (zD : (Record.facePairs Cat K r fD).length = Cat.pLen r.program WD)
    (h₁ : RotFits o₁ WB) (h₂ : RotFits o₂ WD)
    (h₃ : CloseFits (Cat := Cat) (ws := r.program) o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))
    (h₅ : RotFits o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)))
    {fx : ℕ} {L R : List (ℕ × Bool)} {w : ℕ × Bool}
    (hW : (fx = fB ∧ WB = L ++ w :: R) ∨ (fx = fD ∧ WD = L ++ w :: R))
    {i₀ : ℕ} (hi₀ : i₀ < Cat.plen r.program w)
    (hkey : ∀ s, (Record.facePairs Cat K r fx)[Cat.pLen r.program L + i₀]? = some s →
      ((∃ t, o₃ = some t) → s.1.1 ≠ kP)) :
    ∃ L₅ R₅, rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)) = L₅ ++ w :: R₅ ∧
      ∀ i < Cat.plen r.program w, (Record.mgPairs5 Cat K r fB fD o₁ o₂ o₅ o₃)[Cat.pLen r.program L₅ + i]? =
        (Record.facePairs Cat K r fx)[Cat.pLen r.program L + i]? := by
  set ws := r.program
  have lRB : ((Record.facePairs Cat K r fB).rotate (Cat.rotOLen ws o₁)).length = Cat.pLen ws (rotOPorts o₁ WB) := by
    rw [List.length_rotate, zB, pLen_rotOPorts h₁]
  have lRD : ((Record.facePairs Cat K r fD).rotate (Cat.rotOLen ws o₂)).length = Cat.pLen ws (rotOPorts o₂ WD) := by
    rw [List.length_rotate, zD, pLen_rotOPorts h₂]
  have lT : (Record.mgPairsT Cat K r fB fD o₁ o₂).length = Cat.pLen ws (rotOPorts o₁ WB ++ rotOPorts o₂ WD) := by
    unfold Record.mgPairsT; rw [List.length_append, lRB, lRD, pLen_append]
  -- the juxtaposition
  obtain ⟨LT, RT, hWT, hT⟩ : ∃ LT RT, rotOPorts o₁ WB ++ rotOPorts o₂ WD = LT ++ w :: RT ∧ ∀ i < Cat.plen ws w,
      (Record.mgPairsT Cat K r fB fD o₁ o₂)[Cat.pLen ws LT + i]? =
        (Record.facePairs Cat K r fx)[Cat.pLen ws L + i]? := by
    rcases hW with ⟨rfl, hW⟩ | ⟨rfl, hW⟩
    · obtain ⟨L₁, R₁, hr, hi⟩ := rotO_place (Cat := Cat) (ws := ws) (T := Record.facePairs Cat K r fx) h₁ zB hW
      obtain ⟨ha, hai⟩ := append_place_left (Cat := Cat) (ws := ws)
        (T₂ := (Record.facePairs Cat K r fD).rotate (Cat.rotOLen ws o₂)) (W₂ := rotOPorts o₂ WD) lRB hr
      exact ⟨L₁, R₁ ++ rotOPorts o₂ WD, ha, fun i hi' => (hai i hi').trans (hi i hi')⟩
    · obtain ⟨L₁, R₁, hr, hi⟩ := rotO_place (Cat := Cat) (ws := ws) (T := Record.facePairs Cat K r fx) h₂ zD hW
      obtain ⟨ha, hai⟩ := append_place_right (Cat := Cat) (ws := ws)
        (T₁ := (Record.facePairs Cat K r fB).rotate (Cat.rotOLen ws o₁)) (W₁ := rotOPorts o₁ WB) lRB hr
      exact ⟨rotOPorts o₁ WB ++ L₁, R₁, ha, fun i hi' => (hai i hi').trans (hi i hi')⟩
  -- the letter of `w` that is not closed
  obtain ⟨s₀, hs₀⟩ : ∃ s, (Record.facePairs Cat K r fx)[Cat.pLen ws L + i₀]? = some s := by
    have h := hT i₀ hi₀
    cases e : (Record.mgPairsT Cat K r fB fD o₁ o₂)[Cat.pLen ws LT + i₀]? with
    | none =>
      exfalso
      rw [List.getElem?_eq_none_iff, lT, hWT, pLen_append, pLen_cons_place] at e; omega
    | some s => exact ⟨s, by rw [← h, e]⟩
  have k3 := hkey s₀ hs₀
  -- the first closing
  obtain ⟨L₃, R₃, hW₃, h3⟩ := closeO_place (Cat := Cat) (ws := ws) (T := Record.mgPairsT Cat K r fB fD o₁ o₂)
    h₃ lT hWT (fun t ht M hM' ⟨L', R', hL, hM''⟩ => by
      obtain ⟨p, X₁, X₂, -, hS, hA, hm⟩ := hM.first t ht
      obtain ⟨M₀, hWM, hM₀⟩ := h₃ t ht
      have hMM : M = M₀ := by
        have h' := hM'.symm.trans hWM
        simp only [List.append_assoc] at h'
        exact List.append_cancel_right (List.append_cancel_left h')
      subst hMM
      have hpM : Cat.pLen ws M = Cat.pLen ws L' + Cat.plen ws w + Cat.pLen ws R' := by
        rw [hM'', pLen_append, pLen_cons_place]; omega
      obtain ⟨s, hs, hks⟩ := itemSlots_mid_key (Cat := Cat) (r := r) (X₁ := X₁) (X₂ := X₂)
        (a := ⟨kP, some true, p⟩) (b := ⟨kP, some false, p⟩) (j := Cat.pLen ws LT + i₀)
        (by have e1 : Cat.pLen ws LT = Cat.pLen ws t.1 + Cat.pLen ws L' := by rw [hL, pLen_append]
            have hA' : Cat.pLen ws t.1 = (Record.itemSlots Cat r X₁).length := hA
            omega)
        (by have e1 : Cat.pLen ws LT = Cat.pLen ws t.1 + Cat.pLen ws L' := by rw [hL, pLen_append]
            have hA' : Cat.pLen ws t.1 = (Record.itemSlots Cat r X₁).length := hA
            have hm' : 2 * Cat.plen ws t.2.1 = _ := hm
            have hM₀' : Cat.pLen ws M = 2 * Cat.plen ws t.2.1 := hM₀
            omega)
      rw [← hS] at hs
      have hz := hT i₀ hi₀
      rw [hs₀, mgPairsT_eq lB lD, List.getElem?_zip_eq_some] at hz
      obtain ⟨hz1, -⟩ := hz
      rw [hs] at hz1
      cases hz1
      exact k3 ⟨t, ht⟩ (by rcases hks with h | h <;> exact h))
  have l3 : (closeOTgt Cat ws o₃ (Record.mgPairsT Cat K r fB fD o₁ o₂)).length =
      Cat.pLen ws (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)) := length_closeOTgt_gen h₃ lT
  -- the last rotation
  obtain ⟨L₅, R₅, hW₅, h5⟩ := rotO_place (Cat := Cat) (ws := ws) (T := closeOTgt Cat ws o₃ (Record.mgPairsT Cat K r fB fD o₁ o₂))
    h₅ l3 hW₃
  have l5 : (Record.mgPairs5 Cat K r fB fD o₁ o₂ o₅ o₃).length =
      Cat.pLen ws (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))) := by
    unfold Record.mgPairs5; rw [List.length_rotate, l3, pLen_rotOPorts h₅]
  have h5' : ∀ i < Cat.plen ws w, (Record.mgPairs5 Cat K r fB fD o₁ o₂ o₅ o₃)[Cat.pLen ws L₅ + i]? =
      (Record.facePairs Cat K r fx)[Cat.pLen ws L + i]? := fun i hi => (h5 i hi).trans ((h3 i hi).trans (hT i hi))
  exact ⟨L₅, R₅, hW₅, h5'⟩

/-- **A port of an old target in the target of the merged content** (see the head of the file). -/
theorem place6 (hM : Record.MergeRegions Cat r fB fD o₁ o₂ o₅ o₃ o₆ kP kR)
    (lB : (Record.readingSlots Cat r fB).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).length)
    (lD : (Record.readingSlots Cat r fD).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).length)
    (zB : (Record.facePairs Cat K r fB).length = Cat.pLen r.program WB)
    (zD : (Record.facePairs Cat K r fD).length = Cat.pLen r.program WD)
    (h₁ : RotFits o₁ WB) (h₂ : RotFits o₂ WD)
    (h₃ : CloseFits (Cat := Cat) (ws := r.program) o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))
    (h₅ : RotFits o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)))
    (h₆ : CloseFits (Cat := Cat) (ws := r.program) o₆ (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))))
    {fx : ℕ} {L R : List (ℕ × Bool)} {w : ℕ × Bool}
    (hW : (fx = fB ∧ WB = L ++ w :: R) ∨ (fx = fD ∧ WD = L ++ w :: R))
    {i₀ : ℕ} (hi₀ : i₀ < Cat.plen r.program w)
    (hkey : ∀ s, (Record.facePairs Cat K r fx)[Cat.pLen r.program L + i₀]? = some s →
      ((∃ t, o₃ = some t) → s.1.1 ≠ kP) ∧ ((∃ t, o₆ = some t) → s.1.1 ≠ kR)) :
    ∃ L₆ R₆, mgPorts o₁ o₂ o₅ o₃ o₆ WB WD = L₆ ++ w :: R₆ ∧ ∀ i < Cat.plen r.program w,
      (Record.mgPairs6 Cat K r fB fD o₁ o₂ o₅ o₃ o₆)[Cat.pLen r.program L₆ + i]? =
        (Record.facePairs Cat K r fx)[Cat.pLen r.program L + i]? := by
  set ws := r.program
  obtain ⟨L₅, R₅, hW₅, h5'⟩ := place5 hM lB lD zB zD h₁ h₂ h₃ h₅ hW hi₀ fun s hs => (hkey s hs).1
  obtain ⟨s₀, hs₀⟩ : ∃ s, (Record.facePairs Cat K r fx)[Cat.pLen ws L + i₀]? = some s := by
    have h := h5' i₀ hi₀
    cases e : (Record.facePairs Cat K r fx)[Cat.pLen ws L + i₀]? with
    | some s => exact ⟨s, rfl⟩
    | none =>
      exfalso
      rcases hW with ⟨rfl, hW⟩ | ⟨rfl, hW⟩
      · rw [List.getElem?_eq_none_iff, zB, hW, pLen_append, pLen_cons_place] at e; omega
      · rw [List.getElem?_eq_none_iff, zD, hW, pLen_append, pLen_cons_place] at e; omega
  have k6 := (hkey s₀ hs₀).2
  have l3 : (closeOTgt Cat ws o₃ (Record.mgPairsT Cat K r fB fD o₁ o₂)).length =
      Cat.pLen ws (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)) := by
    refine length_closeOTgt_gen h₃ ?_
    unfold Record.mgPairsT
    rw [List.length_append, List.length_rotate, List.length_rotate, zB, zD, pLen_append, pLen_rotOPorts h₁,
      pLen_rotOPorts h₂]
  have l5 : (Record.mgPairs5 Cat K r fB fD o₁ o₂ o₅ o₃).length =
      Cat.pLen ws (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))) := by
    unfold Record.mgPairs5; rw [List.length_rotate, l3, pLen_rotOPorts h₅]
  -- the second closing
  obtain ⟨L₆, R₆, hW₆, h6⟩ := closeO_place (Cat := Cat) (ws := ws) (T := Record.mgPairs5 Cat K r fB fD o₁ o₂ o₅ o₃)
    h₆ l5 hW₅ (fun t ht M hM' ⟨L', R', hL, hM''⟩ => by
      obtain ⟨p, X₁, X₂, -, hS, hA, hm⟩ := hM.second t ht
      obtain ⟨M₀, hWM, hM₀⟩ := h₆ t ht
      have hMM : M = M₀ := by
        have h' := hM'.symm.trans hWM
        simp only [List.append_assoc] at h'
        exact List.append_cancel_right (List.append_cancel_left h')
      subst hMM
      have hpM : Cat.pLen ws M = Cat.pLen ws L' + Cat.plen ws w + Cat.pLen ws R' := by
        rw [hM'', pLen_append, pLen_cons_place]; omega
      obtain ⟨s, hs, hks⟩ := itemSlots_mid_key (Cat := Cat) (r := r) (X₁ := X₁) (X₂ := X₂)
        (a := ⟨kR, some false, p⟩) (b := ⟨kR, some true, p⟩) (j := Cat.pLen ws L₅ + i₀)
        (by have e1 : Cat.pLen ws L₅ = Cat.pLen ws t.1 + Cat.pLen ws L' := by rw [hL, pLen_append]
            have hA' : Cat.pLen ws t.1 = (Record.itemSlots Cat r X₁).length := hA
            omega)
        (by have e1 : Cat.pLen ws L₅ = Cat.pLen ws t.1 + Cat.pLen ws L' := by rw [hL, pLen_append]
            have hA' : Cat.pLen ws t.1 = (Record.itemSlots Cat r X₁).length := hA
            have hm' : 2 * Cat.plen ws t.2.1 = _ := hm
            have hM₀' : Cat.pLen ws M = 2 * Cat.plen ws t.2.1 := hM₀
            omega)
      rw [← hS] at hs
      have hz := h5' i₀ hi₀
      rw [hs₀, mgPairs5_eq lB lD, List.getElem?_zip_eq_some] at hz
      obtain ⟨hz1, -⟩ := hz
      rw [hs] at hz1
      cases hz1
      exact k6 ⟨t, ht⟩ (by rcases hks with h | h <;> exact h))
  exact ⟨L₆, R₆, hW₆, fun i hi => (h6 i hi).trans (h5' i hi)⟩

end Place

end SymPlGH.Paper.Section14Record
