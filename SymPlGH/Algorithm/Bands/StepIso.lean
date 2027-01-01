module

public import SymPlGH.Algorithm.Bands.Step

/-!
# The isolated final interval

See Lemma 14.34. When the last band of the source line is the last band of the image line, the final
interval of its length is mapped to itself; removing it leaves the permutation on the remaining prefix unchanged
(`step_isoSpec`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

namespace System

variable {S : System ℕ}

/-- **The isolation** of the last band of both lines. -/
theorem isoSpec (hS : S.WF) {a : ℕ} (ha : S.src.getLast? = some a) (hb : S.img.getLast? = some a) :
    IsoSpec S ((S.bands, S.src.dropLast, S.img.dropLast) : System ℕ) (S.lenOf a) (S.revOf a) (S.fnAt a) := by
  set S' : System ℕ := (S.bands, S.src.dropLast, S.img.dropLast) with hS'
  have es := eq_dropLast_append ha
  have ei := eq_dropLast_append hb
  have hlen : S'.lenOf = S.lenOf := rfl
  have hrev : S'.revOf = S.revOf := rfl
  have hfn : S'.fnAt = S.fnAt := rfl
  have hndP : S.src.dropLast.Nodup := hS.nodup.sublist (List.dropLast_sublist _)
  have hPQ : S.img.dropLast.Perm S.src.dropLast := by
    have h := hS.perm
    rw [es, ei] at h
    exact List.perm_append_right_iff _ |>.mp h
  have haP : a ∉ S.src.dropLast := by
    have := hS.nodup
    rw [es] at this
    exact fun hm => (List.nodup_append.mp this).2.2 a hm a (List.mem_singleton_self a) rfl
  have haQ : a ∉ S.img.dropLast := fun hm => haP (hPQ.mem_iff.mp hm)
  have hsrc : ∀ i ∈ S'.src, S'.srcStart i = S.srcStart i := by
    intro i hi
    change startOn S.lenOf S.src.dropLast i = startOn S.lenOf S.src i
    conv_rhs => rw [es]
    exact (startOn_left S.lenOf [a] hi).symm
  have himg : ∀ i ∈ S'.src, S'.imgStart i = S.imgStart i := by
    intro i hi
    change startOn S.lenOf S.img.dropLast i = startOn S.lenOf S.img i
    conv_rhs => rw [ei]
    exact (startOn_left S.lenOf [a] (hPQ.mem_iff.mpr hi)).symm
  have wf : S'.WF := ⟨hndP, hPQ, fun i hi => hS.pos i (List.mem_of_mem_dropLast hi)⟩
  have hsize : S'.size + S.lenOf a = S.size := by
    change (S.src.dropLast.map S.lenOf).sum + S.lenOf a = (S.src.map S.lenOf).sum
    conv_rhs => rw [es]
    simp
  have hsA : S.srcStart a = S'.size := by
    have := srcStart_last hS ha
    omega
  have hiA : S.imgStart a = S'.size := by
    have := imgStart_last hS hb
    omega
  have ha' : a ∈ S.src := mem_src_of_getLast? ha
  refine ⟨wf, hsize, hS.pos a ha', ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, t, ht, rfl⟩ := exists_src wf hx
    have hi' : i ∈ S.src := List.mem_of_mem_dropLast hi
    rw [perm_srcStart_add wf hi ht, hsrc i hi, perm_srcStart_add hS hi' (by rwa [hlen] at ht), himg i hi]
    rfl
  · intro x hx
    obtain ⟨i, hi, t, ht, rfl⟩ := exists_src wf hx
    have hi' : i ∈ S.src := List.mem_of_mem_dropLast hi
    rw [band_srcStart_add wf hi ht, hsrc i hi, band_srcStart_add hS hi' (by rwa [hlen] at ht)]
    rfl
  · intro t ht
    rw [← hsA, perm_srcStart_add hS ha' ht, band_srcStart_add hS ha' ht, hiA, hsA]
    exact ⟨rfl, rfl⟩

/-- **The step at an isolated band.** -/
theorem step_iso {B : Type} (fp : List (FnNode B)) {a : ℕ} (ha : S.src.getLast? = some a)
    (hb : S.img.getLast? = some a) :
    step S fp = some (((S.bands, S.src.dropLast, S.img.dropLast) : System ℕ), fp,
      .iso (S.lenOf a) (S.revOf a) (S.fnAt a)) := by
  unfold step
  rw [ha, hb]
  simp

end System

end SymPlGH.Algorithm.Bands
