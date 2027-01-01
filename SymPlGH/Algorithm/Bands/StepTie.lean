module

public import SymPlGH.Algorithm.Bands.Step

/-!
# A tie of the last bands

See Section 29. When the last band `a` of the source line and the last band `b` of the image line are
distinct and of one length, the final interval is the source of `a` and the image of `b`. It is deleted, `a` is dropped,
and `b` takes the image of `a`, with the product of the two signs and the composite of the two functions
(`System.tie_spec`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

namespace System

variable {B : Type} {S : System ℕ} {fp : List (FnNode B)}

/-- **A tie of the last bands.** -/
theorem tie_spec (hS : S.WF) (hfn : FnOK S fp) {a b : ℕ} (ha : S.src.getLast? = some a)
    (hb : S.img.getLast? = some b) (hab : a ≠ b) (heq : S.lenOf a = S.lenOf b) :
    StepSpec S (((S.bands.set b (S.lenOf a, S.revOf a ^^ S.revOf b, fp.length)), S.src.dropLast,
          replaceFirst a b S.img.dropLast) : System ℕ)
      fp (fp ++ [.comp (S.fnAt a) (S.fnAt b)]) (S.lenOf a) (S.srcStart b) (S.revOf b) (S.fnAt b) := by
  set S' : System ℕ := ((S.bands.set b (S.lenOf a, S.revOf a ^^ S.revOf b, fp.length)), S.src.dropLast,
    replaceFirst a b S.img.dropLast) with hS'
  -- the bands
  have ha' : a ∈ S.src := mem_src_of_getLast? ha
  have hb' : b ∈ S.src := mem_src_of_img_getLast? hS hb
  have hlpos : 0 < S.lenOf b := hS.pos b hb'
  have hbL : b < S.bands.length := lt_length_of_lenOf_pos S hlpos
  have hlen : ∀ i, S'.lenOf i = S.lenOf i := by
    intro i
    change lenOf ((S.bands.set b _, _, _) : System ℕ) i = _
    rw [lenOf_set _ _ _ _ _ hbL]
    by_cases hib : i = b
    · rw [ite_eq_left hib, hib, heq]
    · rw [ite_eq_right hib]
      rfl
  have hrev : ∀ i, S'.revOf i = if i = b then (S.revOf a ^^ S.revOf b) else S.revOf i := by
    intro i
    change revOf ((S.bands.set b _, _, _) : System ℕ) i = _
    rw [revOf_set _ _ _ _ _ hbL]
    by_cases hib : i = b
    · rw [ite_eq_left hib, ite_eq_left hib]
    · rw [ite_eq_right hib, ite_eq_right hib]
      rfl
  have hfnAt : ∀ i, S'.fnAt i = if i = b then fp.length else S.fnAt i := by
    intro i
    unfold fnAt
    change ((fnOf ((S.bands.set b _, _, _) : System ℕ) i).getD 0) = _
    rw [fnOf_set _ _ _ _ _ hbL]
    by_cases hib : i = b
    · rw [ite_eq_left hib, ite_eq_left hib]
      rfl
    · rw [ite_eq_right hib, ite_eq_right hib]
      rfl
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
  have himgEq : S.img = Q₁ ++ a :: (Q₂ ++ [b]) := by rw [ei, hQe]; simp
  have himg' : S'.img = Q₁ ++ b :: Q₂ := by
    change replaceFirst a b S.img.dropLast = _
    rw [hQe, replaceFirst_eq Q₂ haQ₁]
  -- the starts and lengths
  have hsrcStart : ∀ i ∈ S'.src, S'.srcStart i = S.srcStart i := by
    intro i hi
    change startOn S'.lenOf S.src.dropLast i = startOn S.lenOf S.src i
    conv_rhs => rw [es]
    rw [startOn_left _ _ hi]
    exact startOn_congr_all _ (fun j _ => hlen j) i
  have hsize : S'.size + S.lenOf a = S.size := by
    change (S.src.dropLast.map S'.lenOf).sum + S.lenOf a = (S.src.map S.lenOf).sum
    conv_rhs => rw [es]
    rw [sum_map_congr _ (fun j _ => hlen j), List.map_append, List.sum_append]
    simp
  have hsA : S.srcStart a + S.lenOf a = S.size := srcStart_last hS ha
  have hiB : S.imgStart b + S.lenOf b = S.size := imgStart_last hS hb
  have hiA : S.imgStart a = (Q₁.map S.lenOf).sum := by
    unfold imgStart
    rw [himgEq, startOn_mid _ _ haQ₁]
  have himgStart : ∀ i ∈ S'.src, i ≠ b → S'.imgStart i = S.imgStart i := by
    intro i hi hib
    have hia : i ≠ a := fun e => haP (e ▸ hi)
    have hiI := hS.mem_img.mpr (List.mem_of_mem_dropLast hi)
    rw [himgEq] at hiI
    unfold imgStart
    rw [himgEq, himg']
    rcases List.mem_append.mp hiI with h1 | h2
    · rw [startOn_left _ _ h1, startOn_left _ _ h1]
      exact startOn_congr_all _ (fun j _ => hlen j) i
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
      have eR : startOn S.lenOf (Q₁ ++ a :: (Q₂ ++ [b])) i =
          (Q₁.map S.lenOf).sum + (S.lenOf a + startOn S.lenOf Q₂ i) := by
        rw [startOn_right _ _ hiQ₁, startOn_cons_of_ne _ (Ne.symm hia), startOn_left _ _ hi2]
      have eL : startOn S'.lenOf (Q₁ ++ b :: Q₂) i =
          (Q₁.map S'.lenOf).sum + (S'.lenOf b + startOn S'.lenOf Q₂ i) := by
        rw [startOn_right _ _ hiQ₁, startOn_cons_of_ne _ (Ne.symm hib)]
      rw [eL, eR, hlen b, sum_map_congr _ (fun j _ => hlen j), startOn_congr_all _ (fun j _ => hlen j) i, heq]
  have himgB : S'.imgStart b = S.imgStart a := by
    unfold imgStart
    rw [himg', ← imgStart, hiA, startOn_mid _ _ hbQ₁, sum_map_congr _ (fun j _ => hlen j)]
  -- well-formedness
  have hperm' : S'.img.Perm S'.src := by
    change S'.img.Perm S.src.dropLast
    rw [himg']
    have h := hS.perm
    rw [himgEq, es] at h
    refine (List.perm_append_right_iff [a]).mp (List.Perm.trans ?_ h)
    rw [List.append_assoc, List.cons_append]
    refine List.Perm.append_left Q₁ ?_
    exact (List.Perm.cons b (List.perm_append_singleton a Q₂)).trans
      ((List.Perm.swap a b Q₂).trans (List.Perm.cons a (List.perm_append_singleton b Q₂).symm))
  have wf : S'.WF := by
    refine ⟨hS.nodup.sublist (List.dropLast_sublist _), hperm', fun i hi => ?_⟩
    rw [hlen]
    exact hS.pos i (List.mem_of_mem_dropLast hi)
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
      S.perm (S.srcStart b + t) = S.srcStart a + S.offsetImg b t ∧
      S.perm (S.perm (S.srcStart b + t)) = S.imgStart a + S.offsetImg a (S.offsetImg b t) ∧
      S.band (S.perm (S.srcStart b + t)) = a := by
    intro t ht
    have ho := offsetImg_lt (S := S) ht
    have e1 : S.perm (S.srcStart b + t) = S.srcStart a + S.offsetImg b t := by
      rw [perm_srcStart_add hS hb' ht]
      omega
    refine ⟨e1, ?_, ?_⟩
    · rw [e1]
      exact perm_srcStart_add hS ha' (by omega)
    · rw [e1]
      exact band_srcStart_add hS ha' (by omega)
  -- the coordinates of the bands of the reduced system
  have hcoord : ∀ x < S'.size, ∃ i ∈ S'.src, ∃ t < S.lenOf i, x = S.srcStart i + t ∧ S'.band x = i ∧
      S'.perm x = S'.imgStart i + S'.offsetImg i t := by
    intro x hx
    obtain ⟨i, hi, t, ht, rfl⟩ := exists_src wf hx
    exact ⟨i, hi, t, by rwa [hlen] at ht, by rw [hsrcStart i hi], band_srcStart_add wf hi ht,
      perm_srcStart_add wf hi ht⟩
  refine ⟨wf, hsize, by omega, by omega, ?_, ⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · -- the function addresses
    intro i hi
    rw [hfnAt]
    by_cases hib : i = b
    · rw [ite_eq_left hib, List.length_append, List.length_singleton]
      omega
    · rw [ite_eq_right hib, List.length_append, List.length_singleton]
      have := hfn i (List.mem_of_mem_dropLast hi)
      omega
  · -- the first return
    intro x hx
    obtain ⟨i, hi, t, ht, rfl, -, hp⟩ := hcoord x hx
    have hi' : i ∈ S.src := List.mem_of_mem_dropLast hi
    rw [hp]
    by_cases hib : i = b
    · subst hib
      obtain ⟨e1, e2, -⟩ := hb2 t ht
      have ho := offsetImg_lt (S := S) ht
      have hlow := hbelow a ha' hab
      have hoa := offsetImg_lt (S := S) (i := a) (t := S.offsetImg i t) (by omega)
      rw [(firstReturn_eq_two (by omega) (by rw [e2]; omega)).2, e2, himgB]
      congr 1
      unfold offsetImg
      rw [hrev, ite_eq_left rfl, hlen, heq]
      have := offset_two (S.revOf a) (S.revOf i) ht (le_refl (S.lenOf i))
      rw [Nat.sub_self, Nat.zero_add] at this
      rw [this]
      cases S.revOf a <;> simp
    · have h1 : S.perm (S.srcStart i + t) = S.imgStart i + S.offsetImg i t := perm_srcStart_add hS hi' ht
      have hlow := hbelow i hi' hib
      have ho := offsetImg_lt (S := S) ht
      rw [firstReturn_eq_of_lt (by rw [h1]; omega), h1, himgStart i hi hib]
      unfold offsetImg
      rw [hrev_ne i hib, hlen]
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
      unfold offsetImg
      rw [heq]
    · have hlow := hbelow i hi hib
      have := offsetImg_lt (S := S) ht
      omega
  · -- the functions
    intro V ι x hx
    obtain ⟨i, hi, t, ht, rfl, hband, -⟩ := hcoord x hx
    have hi' : i ∈ S.src := List.mem_of_mem_dropLast hi
    unfold transFn
    rw [hband, hfnAt]
    by_cases hib : i = b
    · subst hib
      obtain ⟨e1, e2, hbA⟩ := hb2 t ht
      have ho := offsetImg_lt (S := S) ht
      have hlow := hbelow a ha' hab
      have hoa := offsetImg_lt (S := S) (i := a) (t := S.offsetImg i t) (by omega)
      rw [ite_eq_left rfl, (firstReturn_eq_two (f := S.perm) (M' := S'.size) (by omega) (by rw [e2]; omega)).1,
        compAlong_two, fnEval_push_comp, hbA, band_srcStart_add hS hi' ht]
      rfl
    · rw [ite_eq_right hib]
      have h1 : S.perm (S.srcStart i + t) = S.imgStart i + S.offsetImg i t := perm_srcStart_add hS hi' ht
      have hlow := hbelow i hi' hib
      have ho := offsetImg_lt (S := S) ht
      rw [retTime_eq_one (by rw [h1]; omega), compAlong_one, fnEval_append _ _ _ (hfn i hi'),
        band_srcStart_add hS hi' ht]

/-- **The step at a tie of the last bands.** -/
theorem step_tie (fp : List (FnNode B)) {a b : ℕ} (ha : S.src.getLast? = some a) (hb : S.img.getLast? = some b)
    (hab : a ≠ b) (heq : S.lenOf a = S.lenOf b) :
    step S fp = some ((((S.bands.set b (S.lenOf a, S.revOf a ^^ S.revOf b, fp.length)), S.src.dropLast,
          replaceFirst a b S.img.dropLast) : System ℕ),
      fp ++ [.comp (S.fnAt a) (S.fnAt b)], .move (S.lenOf a) (S.srcStart b) (S.revOf b) (S.fnAt b)) := by
  unfold step
  rw [ha, hb]
  simp [hab, heq]

end System

end SymPlGH.Algorithm.Bands
