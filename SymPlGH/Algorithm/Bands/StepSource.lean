module

public import SymPlGH.Algorithm.Bands.Step

/-!
# A win of the last source band

See Lemma 14.34. When the last band `a` of the source line is longer than the last band `b` of the image
line, the final `|b|` coordinates are the image of `b` and a suffix of the source of `a`. They are deleted, `a` is
shortened by `|b|`, and `b` takes the removed part of the image of `a`, just after the shortened `a` when `a` keeps the
order and just before it when `a` reverses, with the product of the two signs and the composite of the two functions
(`System.sourceSpec`). A coordinate of the source of `b` returns to the prefix after two steps, through the deleted
coordinates; every other coordinate after one.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

namespace System

variable {B : Type} {S : System ℕ} {fp : List (FnNode B)}

/-- **A win of the last source band.** -/
theorem sourceSpec (hS : S.WF) (hfn : FnOK S fp) {a b : ℕ} (ha : S.src.getLast? = some a)
    (hb : S.img.getLast? = some b) (hab : a ≠ b) (hlt : S.lenOf b < S.lenOf a) :
    StepSpec S ((((S.bands.set a (S.lenOf a - S.lenOf b, S.revOf a, S.fnAt a)).set b
          (S.lenOf b, S.revOf a ^^ S.revOf b, fp.length)), S.src,
          if S.revOf a then insertBefore a b S.img.dropLast else insertAfter a b S.img.dropLast) : System ℕ)
      fp (fp ++ [.comp (S.fnAt a) (S.fnAt b)]) (S.lenOf b) (S.srcStart b) (S.revOf b) (S.fnAt b) := by
  set S' : System ℕ := (((S.bands.set a (S.lenOf a - S.lenOf b, S.revOf a, S.fnAt a)).set b
    (S.lenOf b, S.revOf a ^^ S.revOf b, fp.length)), S.src,
    if S.revOf a then insertBefore a b S.img.dropLast else insertAfter a b S.img.dropLast) with hS'
  -- the bands
  have ha' : a ∈ S.src := mem_src_of_getLast? ha
  have hb' : b ∈ S.src := mem_src_of_img_getLast? hS hb
  have hlpos : 0 < S.lenOf b := hS.pos b hb'
  have haL : a < S.bands.length := lt_length_of_lenOf_pos S (hS.pos a ha')
  have hbL : b < S.bands.length := lt_length_of_lenOf_pos S hlpos
  have hbL' : b < (S.bands.set a (S.lenOf a - S.lenOf b, S.revOf a, S.fnAt a)).length := by rwa [List.length_set]
  have hlen : ∀ i, S'.lenOf i =
      if i = b then S.lenOf b else if i = a then S.lenOf a - S.lenOf b else S.lenOf i := by
    intro i
    change lenOf (((S.bands.set a _).set b _, _, _) : System ℕ) i = _
    rw [lenOf_set _ _ _ _ _ hbL', lenOf_set _ _ _ _ _ haL]
    rfl
  have hrev : ∀ i, S'.revOf i = if i = b then (S.revOf a ^^ S.revOf b) else S.revOf i := by
    intro i
    change revOf (((S.bands.set a _).set b _, _, _) : System ℕ) i = _
    rw [revOf_set _ _ _ _ _ hbL', revOf_set _ _ _ _ _ haL]
    by_cases hib : i = b
    · rw [ite_eq_left hib, ite_eq_left hib]
    · rw [ite_eq_right hib, ite_eq_right hib]
      by_cases hia : i = a
      · rw [ite_eq_left hia, hia]
      · rw [ite_eq_right hia]
        rfl
  have hfnAt : ∀ i, S'.fnAt i = if i = b then fp.length else S.fnAt i := by
    intro i
    unfold fnAt
    change ((fnOf (((S.bands.set a _).set b _, _, _) : System ℕ) i).getD 0) = _
    rw [fnOf_set _ _ _ _ _ hbL', fnOf_set _ _ _ _ _ haL]
    by_cases hib : i = b
    · rw [ite_eq_left hib, ite_eq_left hib]
      rfl
    · rw [ite_eq_right hib, ite_eq_right hib]
      by_cases hia : i = a
      · rw [ite_eq_left hia, hia]
        rfl
      · rw [ite_eq_right hia]
        rfl
  have hlen_ne : ∀ i, i ≠ a → S'.lenOf i = S.lenOf i := by
    intro i hia
    rw [hlen]
    by_cases hib : i = b
    · rw [ite_eq_left hib, hib]
    · rw [ite_eq_right hib, ite_eq_right hia]
  have hrev_ne : ∀ i, i ≠ b → S'.revOf i = S.revOf i := by
    intro i hib
    rw [hrev, ite_eq_right hib]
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
  have haQ : a ∈ S.img.dropLast := by
    have := hS.mem_img.mpr ha'
    rw [ei] at this
    rcases List.mem_append.mp this with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h) hab
  have hndQ : S.img.dropLast.Nodup := hS.img_nodup.sublist (List.dropLast_sublist _)
  obtain ⟨Q₁, Q₂, hQe, haQ₁, haQ₂⟩ := exists_split_of_mem hndQ haQ
  have hbQ₁ : b ∉ Q₁ := fun h => hbQ (by rw [hQe]; exact List.mem_append_left _ h)
  have hbQ₂ : b ∉ Q₂ := fun h => hbQ (by rw [hQe]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have himgEq : S.img = Q₁ ++ a :: (Q₂ ++ [b]) := by rw [ei, hQe]; simp
  have himg' : S'.img = if S.revOf a then Q₁ ++ b :: a :: Q₂ else Q₁ ++ a :: b :: Q₂ := by
    change (if S.revOf a then insertBefore a b S.img.dropLast else insertAfter a b S.img.dropLast) = _
    rw [hQe, insertBefore_eq Q₂ haQ₁, insertAfter_eq Q₂ haQ₁]
  -- the starts and lengths
  have hsumP : (S.src.dropLast.map S'.lenOf).sum = (S.src.dropLast.map S.lenOf).sum :=
    sum_map_congr _ fun j hj => hlen_ne j (fun e => haP (e ▸ hj))
  have hsumQ₁ : (Q₁.map S'.lenOf).sum = (Q₁.map S.lenOf).sum :=
    sum_map_congr _ fun j hj => hlen_ne j (fun e => haQ₁ (e ▸ hj))
  have hstQ₁ : ∀ i, startOn S'.lenOf Q₁ i = startOn S.lenOf Q₁ i :=
    startOn_congr_all _ fun j hj => hlen_ne j (fun e => haQ₁ (e ▸ hj))
  have hstQ₂ : ∀ i, startOn S'.lenOf Q₂ i = startOn S.lenOf Q₂ i :=
    startOn_congr_all _ fun j hj => hlen_ne j (fun e => haQ₂ (e ▸ hj))
  have hsrcStart : ∀ i ∈ S.src, S'.srcStart i = S.srcStart i := by
    intro i hi
    change startOn S'.lenOf S.src i = startOn S.lenOf S.src i
    rw [es] at hi ⊢
    rcases List.mem_append.mp hi with hi | hi
    · rw [startOn_left _ _ hi, startOn_left _ _ hi]
      exact startOn_congr_all _ (fun j hj => hlen_ne j (fun e => haP (e ▸ hj))) i
    · rw [List.mem_singleton.mp hi, startOn_mid _ _ haP, startOn_mid _ _ haP, hsumP]
  have hsize : S'.size + S.lenOf b = S.size := by
    change (S.src.map S'.lenOf).sum + S.lenOf b = (S.src.map S.lenOf).sum
    rw [es, List.map_append, List.map_append, List.sum_append, List.sum_append, hsumP]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlen a, ite_eq_right hab]
    simp only [↓reduceIte]
    omega
  have hsA : S.srcStart a + S.lenOf a = S.size := srcStart_last hS ha
  have hiB : S.imgStart b + S.lenOf b = S.size := imgStart_last hS hb
  have hiA : S.imgStart a = (Q₁.map S.lenOf).sum := by
    unfold imgStart
    rw [himgEq, startOn_mid _ _ haQ₁]
  have himgStart : ∀ i ∈ S.src, i ≠ a → i ≠ b → S'.imgStart i = S.imgStart i := by
    intro i hi hia hib
    have hiI := hS.mem_img.mpr hi
    rw [himgEq] at hiI
    unfold imgStart
    rw [himgEq, himg']
    rcases List.mem_append.mp hiI with h1 | h2
    · cases S.revOf a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rw [startOn_left _ _ h1, startOn_left _ _ h1, hstQ₁]
    · have hiQ₁ : i ∉ Q₁ := fun h => by
        have := hS.img_nodup
        rw [himgEq] at this
        exact (List.nodup_append.mp this).2.2 i h i h2 rfl
      have hi2 : i ∈ Q₂ := by
        rcases List.mem_cons.mp h2 with h | h
        · exact absurd h hia
        · rcases List.mem_append.mp h with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h) hib
      rw [startOn_right _ _ hiQ₁, startOn_cons_of_ne _ (Ne.symm hia), startOn_left _ _ hi2]
      cases S.revOf a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rw [startOn_right _ _ hiQ₁]
      · rw [startOn_cons_of_ne _ (Ne.symm hia), startOn_cons_of_ne _ (Ne.symm hib), hlen a, hlen b, hsumQ₁, hstQ₂,
          ite_eq_right hab, ite_eq_left rfl, ite_eq_left rfl]
        omega
      · rw [startOn_cons_of_ne _ (Ne.symm hib), startOn_cons_of_ne _ (Ne.symm hia), hlen a, hlen b, hsumQ₁, hstQ₂,
          ite_eq_right hab, ite_eq_left rfl, ite_eq_left rfl]
        omega
  have himgA : S'.imgStart a = S.imgStart a + if S.revOf a then S.lenOf b else 0 := by
    unfold imgStart
    rw [himg', ← imgStart, hiA]
    cases S.revOf a <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [startOn_mid _ _ haQ₁, hsumQ₁]
      rfl
    · rw [startOn_right _ _ haQ₁, startOn_cons_of_ne _ (Ne.symm hab), startOn_cons_self, hsumQ₁, hlen b,
        ite_eq_left rfl, Nat.add_zero]
  have himgB : S'.imgStart b = S.imgStart a + if S.revOf a then 0 else S.lenOf a - S.lenOf b := by
    unfold imgStart
    rw [himg', ← imgStart, hiA]
    cases S.revOf a <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [startOn_right _ _ hbQ₁, startOn_cons_of_ne _ hab, startOn_cons_self, hsumQ₁, hlen a, ite_eq_right hab,
        ite_eq_left rfl, Nat.add_zero]
    · rw [startOn_mid _ _ hbQ₁, hsumQ₁, Nat.add_zero]
  -- well-formedness
  have hperm' : S'.img.Perm S'.src := by
    change S'.img.Perm S.src
    refine List.Perm.trans ?_ hS.perm
    rw [himg', himgEq]
    cases S.revOf a <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact List.Perm.append_left Q₁ (List.Perm.cons a (List.perm_append_singleton b Q₂).symm)
    · exact List.Perm.append_left Q₁
        ((List.Perm.swap a b Q₂).trans (List.Perm.cons a (List.perm_append_singleton b Q₂).symm))
  have wf : S'.WF := by
    refine ⟨hS.nodup, hperm', fun i hi => ?_⟩
    rw [hlen]
    by_cases hib : i = b
    · rw [ite_eq_left hib]
      exact hlpos
    · rw [ite_eq_right hib]
      by_cases hia : i = a
      · rw [ite_eq_left hia]
        omega
      · rw [ite_eq_right hia]
        exact hS.pos i hi
  -- the images of the bands other than `b` stay below the deleted coordinates
  have hbelow : ∀ i ∈ S.src, i ≠ b → S.imgStart i + S.lenOf i ≤ S.size - S.lenOf b := by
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
    have h1 := startOn_add_le S.lenOf hbP
    have h2 : S.srcStart b = startOn S.lenOf S.src.dropLast b := by
      unfold srcStart
      conv_lhs => rw [es]
      exact startOn_left _ _ hbP
    have h3 : S.srcStart a = (S.src.dropLast.map S.lenOf).sum := by
      unfold srcStart
      conv_lhs => rw [es]
      exact startOn_mid _ _ haP
    omega
  -- the two steps of a coordinate of the source of `b`
  have hb2 : ∀ t < S.lenOf b,
      S.perm (S.srcStart b + t) = S.srcStart a + (S.lenOf a - S.lenOf b + S.offsetImg b t) ∧
      S.perm (S.perm (S.srcStart b + t)) =
        S.imgStart a + S.offsetImg a (S.lenOf a - S.lenOf b + S.offsetImg b t) ∧
      S.band (S.perm (S.srcStart b + t)) = a := by
    intro t ht
    have ho := offsetImg_lt (S := S) ht
    have e1 : S.perm (S.srcStart b + t) = S.srcStart a + (S.lenOf a - S.lenOf b + S.offsetImg b t) := by
      rw [perm_srcStart_add hS hb' ht]
      omega
    refine ⟨e1, ?_, ?_⟩
    · rw [e1]
      exact perm_srcStart_add hS ha' (by omega)
    · rw [e1]
      exact band_srcStart_add hS ha' (by omega)
  -- the coordinates of the bands of the reduced system
  have hcoord : ∀ x < S'.size, ∃ i ∈ S.src, ∃ t < S'.lenOf i, x = S.srcStart i + t ∧ S'.band x = i ∧
      S'.perm x = S'.imgStart i + S'.offsetImg i t := by
    intro x hx
    obtain ⟨i, hi, t, ht, rfl⟩ := exists_src wf hx
    exact ⟨i, hi, t, ht, by rw [hsrcStart i hi], band_srcStart_add wf hi ht, perm_srcStart_add wf hi ht⟩
  have hlenS : ∀ i ∈ S.src, ∀ t < S'.lenOf i, i ≠ b → t < S.lenOf i := by
    intro i _ t ht hib
    rw [hlen, ite_eq_right hib] at ht
    by_cases hia : i = a
    · rw [ite_eq_left hia] at ht
      rw [hia]
      omega
    · rwa [ite_eq_right hia] at ht
  refine ⟨wf, hsize, hlpos, by omega, ?_, ⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · -- the function addresses
    intro i hi
    rw [hfnAt]
    by_cases hib : i = b
    · rw [ite_eq_left hib, List.length_append, List.length_singleton]
      omega
    · rw [ite_eq_right hib, List.length_append, List.length_singleton]
      have := hfn i hi
      omega
  · -- the first return
    intro x hx
    obtain ⟨i, hi, t, ht, rfl, -, hp⟩ := hcoord x hx
    rw [hp]
    by_cases hib : i = b
    · subst hib
      rw [hlen, ite_eq_left rfl] at ht
      obtain ⟨e1, e2, -⟩ := hb2 t ht
      have ho := offsetImg_lt (S := S) ht
      have hlow := hbelow a ha' hab
      have hoa := offsetImg_lt (S := S) (i := a) (t := S.lenOf a - S.lenOf i + S.offsetImg i t) (by omega)
      rw [(firstReturn_eq_two (by omega) (by rw [e2]; omega)).2, e2, himgB]
      unfold offsetImg
      rw [hrev, ite_eq_left rfl, hlen, ite_eq_left rfl, Nat.add_assoc]
      congr 1
      exact (offset_two (S.revOf a) (S.revOf i) ht hlt.le).symm
    · have ht' := hlenS i hi t ht hib
      have h1 : S.perm (S.srcStart i + t) = S.imgStart i + S.offsetImg i t := perm_srcStart_add hS hi ht'
      have hlow := hbelow i hi hib
      have ho := offsetImg_lt (S := S) ht'
      rw [firstReturn_eq_of_lt (by rw [h1]; omega), h1]
      by_cases hia : i = a
      · subst hia
        rw [hlen, ite_eq_right hib, ite_eq_left rfl] at ht
        rw [himgA, Nat.add_assoc]
        congr 1
        unfold offsetImg
        rw [hrev_ne i hib, hlen, ite_eq_right hib, ite_eq_left rfl]
        exact offset_short (S.revOf i) ht
      · rw [himgStart i hi hia hib]
        unfold offsetImg
        rw [hrev_ne i hib, hlen_ne i hia]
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
      refine ⟨by omega, by omega, ?_, by rw [band_srcStart_add hS hi ht]⟩
      rw [Nat.add_sub_cancel_left, show S.imgStart i = S'.size by omega]
      rfl
    · have hlow := hbelow i hi hib
      have := offsetImg_lt (S := S) ht
      omega
  · -- the functions
    intro V ι x hx
    obtain ⟨i, hi, t, ht, rfl, hband, -⟩ := hcoord x hx
    unfold transFn
    rw [hband, hfnAt]
    by_cases hib : i = b
    · subst hib
      rw [hlen, ite_eq_left rfl] at ht
      obtain ⟨e1, e2, hbA⟩ := hb2 t ht
      have ho := offsetImg_lt (S := S) ht
      have hlow := hbelow a ha' hab
      have hoa := offsetImg_lt (S := S) (i := a) (t := S.lenOf a - S.lenOf i + S.offsetImg i t) (by omega)
      rw [ite_eq_left rfl, (firstReturn_eq_two (f := S.perm) (M' := S'.size) (by omega) (by rw [e2]; omega)).1,
        compAlong_two, fnEval_push_comp, hbA, band_srcStart_add hS hi ht]
      rfl
    · rw [ite_eq_right hib]
      have ht' := hlenS i hi t ht hib
      have h1 : S.perm (S.srcStart i + t) = S.imgStart i + S.offsetImg i t := perm_srcStart_add hS hi ht'
      have hlow := hbelow i hi hib
      have ho := offsetImg_lt (S := S) ht'
      rw [retTime_eq_one (by rw [h1]; omega), compAlong_one, fnEval_append _ _ _ (hfn i hi),
        band_srcStart_add hS hi ht']

/-- **The step at a win of the last source band.** -/
theorem step_source (fp : List (FnNode B)) {a b : ℕ} (ha : S.src.getLast? = some a) (hb : S.img.getLast? = some b)
    (hab : a ≠ b) (hlt : S.lenOf b < S.lenOf a) :
    step S fp = some (((((S.bands.set a (S.lenOf a - S.lenOf b, S.revOf a, S.fnAt a)).set b
          (S.lenOf b, S.revOf a ^^ S.revOf b, fp.length)), S.src,
          if S.revOf a then insertBefore a b S.img.dropLast else insertAfter a b S.img.dropLast) : System ℕ),
      fp ++ [.comp (S.fnAt a) (S.fnAt b)], .move (S.lenOf b) (S.srcStart b) (S.revOf b) (S.fnAt b)) := by
  unfold step
  rw [ha, hb]
  simp [hab, hlt]

end System

end SymPlGH.Algorithm.Bands
