module

public import SymPlGH.Algorithm.Bands.Step

/-!
# A win of the last image band

See Lemma 14.34. When the last band `b` of the image line is longer than the last band `a` of the source
line, the final `|a|` coordinates are the source of `a` and a suffix of the image of `b`. They are deleted, `b` is
shortened by `|a|`, and `a` takes, as its source, the part of the source of `b` entering them, just after the shortened
`b` when `b` keeps the order and just before it when `b` reverses, with the product of the two signs and the composite
of the two functions (`System.image_spec`). A coordinate of the new source of `a` returns to the prefix after two steps,
through the deleted coordinates; every other coordinate after one.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- The offset through two bands of one length. -/
theorem offset_tie (ra rb : Bool) {l t : ℕ} (ht : t < l) :
    (if ra then l - 1 - (if rb then l - 1 - t else t) else (if rb then l - 1 - t else t)) =
      (if (ra ^^ rb) then l - 1 - t else t) := by
  have := offset_two ra rb ht (le_refl l)
  rw [Nat.sub_self, Nat.zero_add] at this
  rw [this]
  cases ra <;> simp

/-- The offset in a band shortened at the end of its image. -/
theorem offset_front (rb : Bool) (lb l t : ℕ) :
    (if rb then lb - 1 - ((if rb then l else 0) + t) else (if rb then l else 0) + t) =
      (if rb then lb - l - 1 - t else t) := by
  cases rb
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      Nat.zero_add]
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    omega

namespace System

variable {B : Type} {S : System ℕ} {fp : List (FnNode B)}

/-- **A win of the last image band.** -/
theorem image_spec (hS : S.WF) (hfn : FnOK S fp) {a b : ℕ} (ha : S.src.getLast? = some a)
    (hb : S.img.getLast? = some b) (hab : a ≠ b) (hlt : S.lenOf a < S.lenOf b) :
    StepSpec S ((((S.bands.set b (S.lenOf b - S.lenOf a, S.revOf b, S.fnAt b)).set a
          (S.lenOf a, S.revOf a ^^ S.revOf b, fp.length)),
          (if S.revOf b then insertBefore b a S.src.dropLast else insertAfter b a S.src.dropLast), S.img) : System ℕ)
      fp (fp ++ [.comp (S.fnAt a) (S.fnAt b)]) (S.lenOf a)
      (S.srcStart b + if S.revOf b then 0 else S.lenOf b - S.lenOf a) (S.revOf b) (S.fnAt b) := by
  set S' : System ℕ := (((S.bands.set b (S.lenOf b - S.lenOf a, S.revOf b, S.fnAt b)).set a
    (S.lenOf a, S.revOf a ^^ S.revOf b, fp.length)),
    (if S.revOf b then insertBefore b a S.src.dropLast else insertAfter b a S.src.dropLast), S.img) with hS'
  -- the bands
  have ha' : a ∈ S.src := mem_src_of_getLast? ha
  have hb' : b ∈ S.src := mem_src_of_img_getLast? hS hb
  have hlpos : 0 < S.lenOf a := hS.pos a ha'
  have haL : a < S.bands.length := lt_length_of_lenOf_pos S hlpos
  have hbL : b < S.bands.length := lt_length_of_lenOf_pos S (hS.pos b hb')
  have haL' : a < (S.bands.set b (S.lenOf b - S.lenOf a, S.revOf b, S.fnAt b)).length := by rwa [List.length_set]
  have hlen : ∀ i, S'.lenOf i =
      if i = a then S.lenOf a else if i = b then S.lenOf b - S.lenOf a else S.lenOf i := by
    intro i
    change lenOf (((S.bands.set b _).set a _, _, _) : System ℕ) i = _
    rw [lenOf_set _ _ _ _ _ haL', lenOf_set _ _ _ _ _ hbL]
    rfl
  have hrev : ∀ i, S'.revOf i = if i = a then (S.revOf a ^^ S.revOf b) else S.revOf i := by
    intro i
    change revOf (((S.bands.set b _).set a _, _, _) : System ℕ) i = _
    rw [revOf_set _ _ _ _ _ haL', revOf_set _ _ _ _ _ hbL]
    by_cases hia : i = a
    · rw [ite_eq_left hia, ite_eq_left hia]
    · rw [ite_eq_right hia, ite_eq_right hia]
      by_cases hib : i = b
      · rw [ite_eq_left hib, hib]
      · rw [ite_eq_right hib]
        rfl
  have hfnAt : ∀ i, S'.fnAt i = if i = a then fp.length else S.fnAt i := by
    intro i
    unfold fnAt
    change ((fnOf (((S.bands.set b _).set a _, _, _) : System ℕ) i).getD 0) = _
    rw [fnOf_set _ _ _ _ _ haL', fnOf_set _ _ _ _ _ hbL]
    by_cases hia : i = a
    · rw [ite_eq_left hia, ite_eq_left hia]
      rfl
    · rw [ite_eq_right hia, ite_eq_right hia]
      by_cases hib : i = b
      · rw [ite_eq_left hib, hib]
        rfl
      · rw [ite_eq_right hib]
        rfl
  have hlen_ne : ∀ i, i ≠ b → S'.lenOf i = S.lenOf i := by
    intro i hib
    rw [hlen]
    by_cases hia : i = a
    · rw [ite_eq_left hia, hia]
    · rw [ite_eq_right hia, ite_eq_right hib]
  have hlenB : S'.lenOf b = S.lenOf b - S.lenOf a := by
    rw [hlen, ite_eq_right (Ne.symm hab), ite_eq_left rfl]
  have hrev_ne : ∀ i, i ≠ a → S'.revOf i = S.revOf i := by
    intro i hia
    rw [hrev, ite_eq_right hia]
  -- the lines
  have es := eq_dropLast_append ha
  have ei := eq_dropLast_append hb
  have haP : a ∉ S.src.dropLast := by
    have := hS.nodup
    rw [es] at this
    exact fun hm => (List.nodup_append.mp this).2.2 a hm a (List.mem_singleton_self a) rfl
  have hbQ : b ∉ S.img.dropLast := by
    have := hS.img_nodup
    rw [ei] at this
    exact fun hm => (List.nodup_append.mp this).2.2 b hm b (List.mem_singleton_self b) rfl
  have hbP : b ∈ S.src.dropLast := by
    rw [es] at hb'
    rcases List.mem_append.mp hb' with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h) (Ne.symm hab)
  have hndP : S.src.dropLast.Nodup := hS.nodup.sublist (List.dropLast_sublist _)
  obtain ⟨P₁, P₂, hPe, hbP₁, hbP₂⟩ := exists_split_of_mem hndP hbP
  have haP₁ : a ∉ P₁ := fun h => haP (by rw [hPe]; exact List.mem_append_left _ h)
  have haP₂ : a ∉ P₂ := fun h => haP (by rw [hPe]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsrcEq : S.src = P₁ ++ b :: (P₂ ++ [a]) := by rw [es, hPe]; simp
  have hsrc' : S'.src = if S.revOf b then P₁ ++ a :: b :: P₂ else P₁ ++ b :: a :: P₂ := by
    change (if S.revOf b then insertBefore b a S.src.dropLast else insertAfter b a S.src.dropLast) = _
    rw [hPe, insertBefore_eq P₂ hbP₁, insertAfter_eq P₂ hbP₁]
  -- the starts and lengths
  have hsumP₁ : (P₁.map S'.lenOf).sum = (P₁.map S.lenOf).sum :=
    sum_map_congr _ fun j hj => hlen_ne j (fun e => hbP₁ (e ▸ hj))
  have hstP₁ : ∀ i, startOn S'.lenOf P₁ i = startOn S.lenOf P₁ i :=
    startOn_congr_all _ fun j hj => hlen_ne j (fun e => hbP₁ (e ▸ hj))
  have hsumP₂ : (P₂.map S'.lenOf).sum = (P₂.map S.lenOf).sum :=
    sum_map_congr _ fun j hj => hlen_ne j (fun e => hbP₂ (e ▸ hj))
  have hstP₂ : ∀ i, startOn S'.lenOf P₂ i = startOn S.lenOf P₂ i :=
    startOn_congr_all _ fun j hj => hlen_ne j (fun e => hbP₂ (e ▸ hj))
  have himgStart : ∀ i ∈ S.src, S'.imgStart i = S.imgStart i := by
    intro i hi
    have hiI := hS.mem_img.mpr hi
    change startOn S'.lenOf S.img i = startOn S.lenOf S.img i
    rw [ei] at hiI ⊢
    rcases List.mem_append.mp hiI with h1 | h1
    · rw [startOn_left _ _ h1, startOn_left _ _ h1]
      exact startOn_congr_all _ (fun j hj => hlen_ne j (fun e => hbQ (e ▸ hj))) i
    · rw [List.mem_singleton.mp h1, startOn_mid _ _ hbQ, startOn_mid _ _ hbQ]
      exact sum_map_congr _ fun j hj => hlen_ne j (fun e => hbQ (e ▸ hj))
  have hsA : S.srcStart a + S.lenOf a = S.size := srcStart_last hS ha
  have hiB : S.imgStart b + S.lenOf b = S.size := imgStart_last hS hb
  have hsB : S.srcStart b = (P₁.map S.lenOf).sum := by
    unfold srcStart
    rw [hsrcEq, startOn_mid _ _ hbP₁]
  have hsAP : S.srcStart a = (P₁.map S.lenOf).sum + S.lenOf b + (P₂.map S.lenOf).sum := by
    unfold srcStart
    rw [hsrcEq, startOn_right _ _ haP₁, startOn_cons_of_ne _ hab.symm, startOn_mid _ _ haP₂, Nat.add_assoc]
  have hlenA : S'.lenOf a = S.lenOf a := by rw [hlen, ite_eq_left rfl]
  have hsize : S'.size + S.lenOf a = S.size := by
    change (S'.src.map S'.lenOf).sum + S.lenOf a = S.size
    rw [hsrc']
    cases S.revOf b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hsumP₁, hsumP₂, hlenB,
        hlenA] <;> omega
  have hsrcStart : ∀ i ∈ S.src, i ≠ a → i ≠ b → S'.srcStart i = S.srcStart i := by
    intro i hi hia hib
    rw [hsrcEq] at hi
    unfold srcStart
    rw [hsrc', hsrcEq]
    rcases List.mem_append.mp hi with h1 | h2
    · cases S.revOf b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rw [startOn_left _ _ h1, startOn_left _ _ h1, hstP₁]
    · have hiP₁ : i ∉ P₁ := fun h => by
        have := hS.nodup
        rw [hsrcEq] at this
        exact (List.nodup_append.mp this).2.2 i h i h2 rfl
      have hi2 : i ∈ P₂ := by
        rcases List.mem_cons.mp h2 with h | h
        · exact absurd h hib
        · rcases List.mem_append.mp h with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h) hia
      have eR : startOn S.lenOf (P₁ ++ b :: (P₂ ++ [a])) i =
          (P₁.map S.lenOf).sum + (S.lenOf b + startOn S.lenOf P₂ i) := by
        rw [startOn_right _ _ hiP₁, startOn_cons_of_ne _ (Ne.symm hib), startOn_left _ _ hi2]
      rw [eR]
      cases S.revOf b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [startOn_right _ _ hiP₁, startOn_cons_of_ne _ (Ne.symm hib), startOn_cons_of_ne _ (Ne.symm hia),
          hsumP₁, hstP₂, hlenB, hlen a, ite_eq_left rfl]
        omega
      · rw [startOn_right _ _ hiP₁, startOn_cons_of_ne _ (Ne.symm hia), startOn_cons_of_ne _ (Ne.symm hib),
          hsumP₁, hstP₂, hlenB, hlen a, ite_eq_left rfl]
        omega
  have hsrcB : S'.srcStart b = S.srcStart b + if S.revOf b then S.lenOf a else 0 := by
    unfold srcStart
    rw [hsrc', ← srcStart, hsB]
    cases S.revOf b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [startOn_mid _ _ hbP₁, hsumP₁, Nat.add_zero]
    · rw [startOn_right _ _ hbP₁, startOn_cons_of_ne _ hab, startOn_cons_self, hsumP₁, hlen a, ite_eq_left rfl,
        Nat.add_zero]
  have hsrcA : S'.srcStart a = S.srcStart b + if S.revOf b then 0 else S.lenOf b - S.lenOf a := by
    unfold srcStart
    rw [hsrc', ← srcStart, hsB]
    cases S.revOf b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [startOn_right _ _ haP₁, startOn_cons_of_ne _ (Ne.symm hab), startOn_cons_self, hsumP₁, hlenB,
        Nat.add_zero]
    · rw [startOn_mid _ _ haP₁, hsumP₁, Nat.add_zero]
  -- well-formedness
  have hperm_src : S'.src.Perm S.src := by
    rw [hsrc', hsrcEq]
    cases S.revOf b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact List.Perm.append_left P₁ (List.Perm.cons b (List.perm_append_singleton a P₂).symm)
    · exact List.Perm.append_left P₁
        ((List.Perm.swap b a P₂).trans (List.Perm.cons b (List.perm_append_singleton a P₂).symm))
  have wf : S'.WF := by
    refine ⟨hperm_src.nodup_iff.mpr hS.nodup, hS.perm.trans hperm_src.symm, fun i hi => ?_⟩
    have hi' := hperm_src.mem_iff.mp hi
    rw [hlen]
    by_cases hia : i = a
    · rw [ite_eq_left hia]
      exact hlpos
    · rw [ite_eq_right hia]
      by_cases hib : i = b
      · rw [ite_eq_left hib]
        omega
      · rw [ite_eq_right hib]
        exact hS.pos i hi'
  -- the images of the bands other than `b` stay below the image of `b`
  have hbelow : ∀ i ∈ S.src, i ≠ b → S.imgStart i + S.lenOf i ≤ S.imgStart b := by
    intro i hi hib
    have hiQ : i ∈ S.img.dropLast := by
      have := hS.mem_img.mpr hi
      rw [ei] at this
      rcases List.mem_append.mp this with h | h
      · exact h
      · exact absurd (List.mem_singleton.mp h) hib
    have h1 := startOn_add_le S.lenOf hiQ
    have h2 : S.imgStart i = startOn S.lenOf S.img.dropLast i := by
      unfold imgStart
      conv_lhs => rw [ei]
      exact startOn_left _ _ hiQ
    have h3 : (S.img.dropLast.map S.lenOf).sum = S.imgStart b := by
      unfold imgStart
      conv_rhs => rw [ei]
      exact (startOn_mid _ _ hbQ).symm
    omega
  have hb_src_le : S.srcStart b + S.lenOf b ≤ S.srcStart a := by
    rw [hsB, hsAP]
    omega
  -- the coordinates of the bands of the reduced system, in the old system
  have hcoord : ∀ x < S'.size, ∃ i ∈ S.src, ∃ t < S'.lenOf i, S'.band x = i ∧
      S'.perm x = S'.imgStart i + S'.offsetImg i t ∧ x = S'.srcStart i + t := by
    intro x hx
    obtain ⟨i, hi, t, ht, rfl⟩ := exists_src wf hx
    exact ⟨i, hperm_src.mem_iff.mp hi, t, ht, band_srcStart_add wf hi ht, perm_srcStart_add wf hi ht, rfl⟩
  -- a coordinate of the new source of `a`: two steps
  have ha2 : ∀ t < S.lenOf a,
      S.perm (S'.srcStart a + t) = S.srcStart a + (if S.revOf b then S.lenOf a - 1 - t else t) ∧
      S.band (S'.srcStart a + t) = b ∧
      S.band (S.perm (S'.srcStart a + t)) = a ∧
      S.perm (S.perm (S'.srcStart a + t)) =
        S.imgStart a + S.offsetImg a (if S.revOf b then S.lenOf a - 1 - t else t) := by
    intro t ht
    have e0 : S'.srcStart a + t = S.srcStart b + ((if S.revOf b then 0 else S.lenOf b - S.lenOf a) + t) := by
      rw [hsrcA, Nat.add_assoc]
    have hob : (if S.revOf b then 0 else S.lenOf b - S.lenOf a) + t < S.lenOf b := by
      cases S.revOf b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have e1 : S.perm (S'.srcStart a + t) = S.srcStart a + (if S.revOf b then S.lenOf a - 1 - t else t) := by
      rw [e0, perm_srcStart_add hS hb' hob]
      unfold offsetImg
      cases S.revOf b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hot : (if S.revOf b then S.lenOf a - 1 - t else t) < S.lenOf a := by
      cases S.revOf b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    refine ⟨e1, by rw [e0]; exact band_srcStart_add hS hb' hob, ?_, ?_⟩
    · rw [e1]
      exact band_srcStart_add hS ha' hot
    · rw [e1]
      exact perm_srcStart_add hS ha' hot
  refine ⟨wf, hsize, hlpos, ?_, ?_, ⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · -- the slice
    cases S.revOf b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · -- the function addresses
    intro i hi
    rw [hfnAt]
    by_cases hia : i = a
    · rw [ite_eq_left hia, List.length_append, List.length_singleton]
      omega
    · rw [ite_eq_right hia, List.length_append, List.length_singleton]
      have := hfn i (hperm_src.mem_iff.mp hi)
      omega
  · -- the first return
    intro x hx
    obtain ⟨i, hi, t, ht, -, hp, rfl⟩ := hcoord x hx
    rw [hp]
    by_cases hia : i = a
    · subst hia
      rw [hlen, ite_eq_left rfl] at ht
      obtain ⟨e1, -, -, e2⟩ := ha2 t ht
      have hlow := hbelow i hi hab
      have hoa := offsetImg_lt (S := S) (i := i) (t := if S.revOf b then S.lenOf i - 1 - t else t) (by
        cases S.revOf b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
      rw [(firstReturn_eq_two (by rw [e1]; omega) (by rw [e2]; omega)).2, e2, himgStart i hi]
      congr 1
      unfold offsetImg
      rw [hrev, ite_eq_left rfl, hlen, ite_eq_left rfl]
      exact (offset_tie (S.revOf i) (S.revOf b) ht).symm
    · by_cases hib : i = b
      · subst hib
        rw [hlenB] at ht
        have ht' : (if S.revOf i then S.lenOf a else 0) + t < S.lenOf i := by
          cases S.revOf i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        have h1 : S.perm (S'.srcStart i + t) =
            S.imgStart i + S.offsetImg i ((if S.revOf i then S.lenOf a else 0) + t) := by
          rw [hsrcB, Nat.add_assoc]; exact perm_srcStart_add hS hi ht'
        have ho : S.offsetImg i ((if S.revOf i then S.lenOf a else 0) + t) = if S.revOf i then
            S.lenOf i - S.lenOf a - 1 - t else t := by
          unfold offsetImg
          exact offset_front (S.revOf i) (S.lenOf i) (S.lenOf a) t
        rw [firstReturn_eq_of_lt (by rw [h1, ho]; cases S.revOf i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          omega), h1, himgStart i hi, ho]
        unfold offsetImg
        rw [hrev_ne i hia, hlenB]
      · have ht' : t < S.lenOf i := by rwa [hlen_ne i hib] at ht
        have h1 : S.perm (S'.srcStart i + t) = S.imgStart i + S.offsetImg i t := by
          rw [hsrcStart i hi hia hib]; exact perm_srcStart_add hS hi ht'
        have hlow := hbelow i hi hib
        have ho := offsetImg_lt (S := S) ht'
        rw [firstReturn_eq_of_lt (by rw [h1]; omega), h1, himgStart i hi]
        unfold offsetImg
        rw [hrev_ne i hia, hlen_ne i hib]
  · -- the successors of the deleted coordinates
    intro d hd1 hd2
    have hlow := hbelow a ha' hab
    have e : d = S.srcStart a + (d - S.srcStart a) := by omega
    rw [e, perm_srcStart_add hS ha' (by omega)]
    have := offsetImg_lt (S := S) (i := a) (t := d - S.srcStart a) (by omega)
    omega
  · -- the predecessors of the deleted coordinates
    intro x hx hpx
    obtain ⟨i, hi, t, ht, rfl⟩ := exists_src hS hx
    rw [perm_srcStart_add hS hi ht] at hpx ⊢
    by_cases hib : i = b
    · subst hib
      unfold offsetImg at hpx ⊢
      refine ⟨?_, ?_, ?_, by rw [band_srcStart_add hS hi ht]⟩
      all_goals
        by_cases hr : S.revOf i = true
        · simp only [ite_eq_left hr] at hpx ⊢
          omega
        · simp only [ite_eq_right hr] at hpx ⊢
          omega
    · have hlow := hbelow i hi hib
      have := offsetImg_lt (S := S) ht
      omega
  · -- the functions
    intro V ι x hx
    obtain ⟨i, hi, t, ht, hband, -, rfl⟩ := hcoord x hx
    unfold transFn
    rw [hband, hfnAt]
    by_cases hia : i = a
    · subst hia
      rw [hlen, ite_eq_left rfl] at ht
      obtain ⟨e1, hbx, hbA, e2⟩ := ha2 t ht
      have hlow := hbelow i hi hab
      have hoa := offsetImg_lt (S := S) (i := i) (t := if S.revOf b then S.lenOf i - 1 - t else t) (by
        cases S.revOf b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
      rw [ite_eq_left rfl, (firstReturn_eq_two (f := S.perm) (M' := S'.size) (by rw [e1]; omega)
          (by rw [e2]; omega)).1, compAlong_two, fnEval_push_comp, hbA, hbx]
      rfl
    · rw [ite_eq_right hia]
      by_cases hib : i = b
      · subst hib
        rw [hlenB] at ht
        have ht' : (if S.revOf i then S.lenOf a else 0) + t < S.lenOf i := by
          cases S.revOf i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        have h1 : S.perm (S'.srcStart i + t) =
            S.imgStart i + S.offsetImg i ((if S.revOf i then S.lenOf a else 0) + t) := by
          rw [hsrcB, Nat.add_assoc]; exact perm_srcStart_add hS hi ht'
        have ho : S.offsetImg i ((if S.revOf i then S.lenOf a else 0) + t) = if S.revOf i then
            S.lenOf i - S.lenOf a - 1 - t else t := by
          unfold offsetImg
          exact offset_front (S.revOf i) (S.lenOf i) (S.lenOf a) t
        have hbx : S.band (S'.srcStart i + t) = i := by rw [hsrcB, Nat.add_assoc]; exact band_srcStart_add hS hi ht'
        rw [retTime_eq_one (by rw [h1, ho]; cases S.revOf i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          omega), compAlong_one, fnEval_append _ _ _ (hfn i hi), hbx]
      · have ht' : t < S.lenOf i := by rwa [hlen_ne i hib] at ht
        have h1 : S.perm (S'.srcStart i + t) = S.imgStart i + S.offsetImg i t := by
          rw [hsrcStart i hi hia hib]; exact perm_srcStart_add hS hi ht'
        have hlow := hbelow i hi hib
        have ho := offsetImg_lt (S := S) ht'
        rw [retTime_eq_one (by rw [h1]; omega), compAlong_one, fnEval_append _ _ _ (hfn i hi),
          hsrcStart i hi hia hib, band_srcStart_add hS hi ht']

/-- **The step at a win of the last image band.** -/
theorem step_image (fp : List (FnNode B)) {a b : ℕ} (ha : S.src.getLast? = some a) (hb : S.img.getLast? = some b)
    (hab : a ≠ b) (hlt : S.lenOf a < S.lenOf b) :
    step S fp = some (((((S.bands.set b (S.lenOf b - S.lenOf a, S.revOf b, S.fnAt b)).set a
          (S.lenOf a, S.revOf a ^^ S.revOf b, fp.length)),
          (if S.revOf b then insertBefore b a S.src.dropLast else insertAfter b a S.src.dropLast), S.img) : System ℕ),
      fp ++ [.comp (S.fnAt a) (S.fnAt b)],
      .move (S.lenOf a) (S.srcStart b + if S.revOf b then 0 else S.lenOf b - S.lenOf a) (S.revOf b) (S.fnAt b)) := by
  unfold step
  rw [ha, hb]
  simp [hab, hlt, Nat.not_lt.mpr hlt.le]

end System

end SymPlGH.Algorithm.Bands
