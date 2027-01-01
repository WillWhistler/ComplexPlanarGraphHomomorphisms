module

public import SymPlGH.Decision.Even.Open.SeedRead
public import SymPlGH.Decision.Even.Open.NameSums

/-!
# The pairs of the seed state as sums over named incidences

See Section 14. The map of a pair of white
corners sums the edge coupon over the assignments of the strings of grade one at the two incidences. Naming these
incidences at the two white corners (`SeedMap.enm`, the names `(y, j)` of the dart `y` of a white corner, apart from all
the legs of the root trees, which sit at the roots and the black corners), the map of a pair is a sum over its named
incidences (`SeedMap.pairMap_eq`), so the contraction of the whole state can be summed over the incidences of all the
pairs outside the legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {Kt : OpenKit} (EK : EntKit Kt)
  (vcp : V → VCoupon)

/-- **The names of the incidence of a white corner** (the string of grade one of its shore). -/
def enm (y : SM.D) : List ℕ := (List.range (EK.str (SM.shore y.1) 1).length).map (SM.nm y)

/-- The entrance names at a dart have no duplicates. -/
theorem enm_nodup (y : SM.D) : (SM.enm EK y).Nodup :=
  (List.nodup_range).map_on fun _ _ _ _ e => (SM.nm_injective e).2

/-- Every entrance name at a dart carries the code of the dart. -/
theorem mem_enm {y : SM.D} {n : ℕ} (h : n ∈ SM.enm EK y) : dartNum n = SM.code y := by
  unfold enm at h
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
  exact SM.dartNum_nm y j

/-- The letters of the entrance names at an odd dart are the entrance string of its shore. -/
theorem ltr_enm (y : SM.D) (hy : y.2.val % 2 = 1) : (SM.enm EK y).map (SM.ltr EK vcp) = EK.str (SM.shore y.1) 1 := by
  unfold enm
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, ltr_nm, letterAt]
  have h0 : y.2.val ≠ 0 := by omega
  have he : ¬ y.2.val % 2 = 0 := by omega
  simp only [h0, he, ↓reduceIte]
  rw [List.getD_eq_getElem _ _ (by simpa using h₁)]

/-- The legs of the root trees sit at the roots and the black corners. -/
theorem dartNum_leg {n : ℕ} {v : V} (h : n ∈ (SM.tree EK vcp v).legs) :
    ∃ d : SM.D, dartNum n = SM.code d ∧ d.2.val % 2 = 0 := by
  rw [SM.tree_legs EK vcp v, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨i, hi, hn⟩ | hn
  · have hi' := List.mem_range.mp hi
    refine ⟨SM.stripDart v (i + 1), SM.dartNum_strip EK vcp v (List.mem_append.mp hn), ?_⟩
    rw [SM.stripDart_val v (by omega)]
    omega
  · exact ⟨SM.root v, SM.dartNum_dec vcp v hn, by simp [root]⟩

/-- The names of an incidence are not legs. -/
theorem enm_not_leg {y : SM.D} (hy : y.2.val % 2 = 1) {n : ℕ} (h : n ∈ SM.enm EK y) (v : V) :
    n ∉ (SM.tree EK vcp v).legs := by
  intro h'
  obtain ⟨d, hd, hd2⟩ := SM.dartNum_leg EK vcp h'
  rw [SM.mem_enm EK h] at hd
  have := SM.code_injective hd
  subst this
  omega

/-- The legs of a white corner are legs of the root tree of its vertex. -/
theorem legsOf_sub (y : SM.D) {n : ℕ} (h : n ∈ SM.legsOf EK vcp y) : n ∈ (SM.tree EK vcp y.1).legs := by
  unfold legsOf at h
  split_ifs at h with hy
  · rw [SM.tree_legs EK vcp]
    unfold cornerLegs at h
    rw [List.mem_append] at h ⊢
    have hi : SM.cornerIdx y ≤ SM.half y.1 := by
      have := y.2.isLt
      simp only [cornerIdx]
      omega
    have hi1 : 1 ≤ SM.cornerIdx y := by simp only [cornerIdx]; omega
    rcases h with h | h
    · split_ifs at h with h1
      · simp at h
      · left
        exact List.mem_flatMap.mpr ⟨SM.cornerIdx y - 1 - 1, List.mem_range.mpr (by omega),
          List.mem_append_right _ (by rwa [show SM.cornerIdx y - 1 - 1 + 1 = SM.cornerIdx y - 1 by omega])⟩
    · split_ifs at h with h1
      · exact Or.inr h
      · left
        exact List.mem_flatMap.mpr ⟨SM.cornerIdx y - 1, List.mem_range.mpr (by omega),
          List.mem_append_left _ (by rwa [show SM.cornerIdx y - 1 + 1 = SM.cornerIdx y by omega])⟩
  · simp at h

/-- **The term of a pair** at an assignment of all the names: the edge coupon at the two incidences and the contents of
the two corners. -/
def pairTerm (y y' : SM.D) (ℓ : ℕ → ℕ) : ℂ :=
  EK.edge ((SM.enm EK y ++ SM.enm EK y').map ℓ) *
    SM.content EK vcp y.1 (SM.cornerIdx y) ((SM.legsOf EK vcp y).map ℓ) ((SM.enm EK y).map ℓ) *
    SM.content EK vcp y'.1 (SM.cornerIdx y') ((SM.legsOf EK vcp y').map ℓ) ((SM.enm EK y').map ℓ)

/-- **The map of a pair is the sum of its term over its named incidences.** -/
theorem pairMap_eq {y y' : SM.D} (hy : y.2.val % 2 = 1) (hy' : y'.2.val % 2 = 1) (hR : SM.shore y.1 = true)
    (hL : SM.shore y'.1 = false) (hne : y ≠ y') (ℓ : ℕ → ℕ) :
    SM.pairMap EK vcp y y' ((SM.legsOf EK vcp y ++ SM.legsOf EK vcp y').map ℓ) =
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.enm EK y ++ SM.enm EK y') (SM.pairTerm EK vcp y y') ℓ := by
  have hnd : (SM.enm EK y ++ SM.enm EK y').Nodup := by
    refine List.nodup_append.mpr ⟨SM.enm_nodup EK y, SM.enm_nodup EK y', fun a ha b hb e => ?_⟩
    subst e
    exact hne (SM.code_injective ((SM.mem_enm EK ha).symm.trans (SM.mem_enm EK hb)))
  have hW : (SM.enm EK y ++ SM.enm EK y').map (SM.ltr EK vcp) = EK.str true 1 ++ EK.str false 1 := by
    rw [List.map_append, SM.ltr_enm EK vcp y hy, SM.ltr_enm EK vcp y' hy', hR, hL]
  have hlen : (SM.enm EK y).length = (EK.str true 1).length := by
    rw [← hR]; simp [enm]
  -- the legs keep their values over the incidences
  have e : ∀ ℓ', Visits (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.enm EK y ++ SM.enm EK y') ℓ ℓ' →
      SM.pairTerm EK vcp y y' ℓ' = (fun w => EK.edge w *
        SM.content EK vcp y.1 (SM.cornerIdx y) ((SM.legsOf EK vcp y).map ℓ) (w.take (EK.str true 1).length) *
        SM.content EK vcp y'.1 (SM.cornerIdx y') ((SM.legsOf EK vcp y').map ℓ) (w.drop (EK.str true 1).length))
          ((SM.enm EK y ++ SM.enm EK y').map ℓ') := by
    intro ℓ' hv
    have hlegs : ∀ z : SM.D, (SM.legsOf EK vcp z).map ℓ' = (SM.legsOf EK vcp z).map ℓ := fun z =>
      map_eq_of_agree fun n hn => hv.2 n fun h' => by
        rcases List.mem_append.mp h' with h' | h'
        · exact SM.enm_not_leg EK vcp hy h' z.1 (SM.legsOf_sub EK vcp z hn)
        · exact SM.enm_not_leg EK vcp hy' h' z.1 (SM.legsOf_sub EK vcp z hn)
    simp only [pairTerm, hlegs, List.map_append]
    rw [← hlen, List.take_left' (by simp), List.drop_left' (by simp)]
  rw [sumVars_congr_on _ _ _ _ ℓ e]
  have hb := sumVars_block Kt.dim (SM.ltr EK vcp) (SM.enm EK y ++ SM.enm EK y') hnd
    (EK.str true 1 ++ EK.str false 1) (fst_map_eq hW) (fun w => EK.edge w *
      SM.content EK vcp y.1 (SM.cornerIdx y) ((SM.legsOf EK vcp y).map ℓ) (w.take (EK.str true 1).length) *
      SM.content EK vcp y'.1 (SM.cornerIdx y') ((SM.legsOf EK vcp y').map ℓ) (w.drop (EK.str true 1).length)) ℓ
  refine Eq.trans ?_ hb.symm
  unfold pairMap
  rw [List.map_append, List.take_left' (by simp), List.drop_left' (by simp)]

end SeedMap

end SymPlGH.Decision.Even.Open
