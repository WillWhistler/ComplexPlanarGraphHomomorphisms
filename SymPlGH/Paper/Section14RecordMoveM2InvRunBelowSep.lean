module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunBelow
public import SymPlGH.Paper.Section14RecordMoveM2InvRunKeysNodup

/-!
# The nodes below the contents and the maps stay apart after the contraction (proof of Lemma 14.23)

The nodes below an old content or map are the old ones (`m2_below_old`); below the new content and the new map lie
the fresh cups of the two chains and the nodes below the old content and the old map (`m2_below_top₁`,
`m2_below_top₂`). The fresh cups are new nodes, the others old, so the lists stay without repetition and apart
(`m2Core_belowSep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

variable (hI : RunInvCore K r) (h : m2Core r d = some r') (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1)
  (hform : ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2)

include hI h hface hform in
/-- **The nodes below an old node after the contraction**, with any fuel above it, are those before. -/
theorem m2_below_old {j G : ℕ} (hj : j < r.exprs.length) (hG : j < G) :
    r'.below G j = r.below (r.exprs.length + 1) j := by
  have hB' := m2Core_exprsBackward hI h hface hform
  rw [below_stable r' hB' j G (r.exprs.length + 1) hG (by omega)]
  exact below_extend_eq (by rw [m2Core_exprs h, List.append_assoc]) hI.exprBackward _ j hj

include hI h hface hform in
theorem m2_below_top₁ (hpn : r.m2Pn d ≠ []) :
    r'.below (r'.exprs.length + 1) (r.exprs.length + ((r.m2Pn d).length - 1)) =
      ((List.range (r.m2Pn d).length).reverse.map (r.exprs.length + ·)) ++
        r.below (r.exprs.length + 1) (r.m2CupFace d).2.2 := by
  have hL : 0 < (r.m2Pn d).length := List.length_pos_iff.mpr hpn
  have hlen := length_m2Op_exprs h
  have hc := (m2_content_facts hI hface).1
  have e := below_chain₁ h ((r.m2Pn d).length - 1) (by omega) (r.exprs.length + (r.m2Pn d).length + 1)
  rw [show r.exprs.length + (r.m2Pn d).length + 1 + ((r.m2Pn d).length - 1) + 1 = r'.exprs.length + 1 by omega,
    show (r.m2Pn d).length - 1 + 1 = (r.m2Pn d).length by omega] at e
  rw [e, m2_below_old hI h hface hform hc (by omega)]

include hI h hface hform in
theorem m2_below_top₂ (hpn : r.m2Pn d ≠ []) :
    r'.below (r'.exprs.length + 1) (r.exprs.length + (r.m2Pn d).length + ((r.m2Pn d).length - 1)) =
      ((List.range (r.m2Pn d).length).reverse.map (r.exprs.length + (r.m2Pn d).length + ·)) ++
        r.below (r.exprs.length + 1) (r.m2Form d).map := by
  have hL : 0 < (r.m2Pn d).length := List.length_pos_iff.mpr hpn
  have hlen := length_m2Op_exprs h
  have hm := (m2_map_facts hI hface hform).1
  have e := below_chain₂ h ((r.m2Pn d).length - 1) (by omega) (r.exprs.length + (r.m2Pn d).length + 1)
  rw [show r.exprs.length + (r.m2Pn d).length + 1 + ((r.m2Pn d).length - 1) + 1 = r'.exprs.length + 1 by omega,
    show (r.m2Pn d).length - 1 + 1 = (r.m2Pn d).length by omega] at e
  rw [e, m2_below_old hI h hface hform hm (by omega)]

/-- A count over the faces with the fresh nodes in front of the one face with a property. -/
theorem count_flatMap_front {F : Type} (P : F → Bool) (X : List ℕ) (g : F → List ℕ) (κ : ℕ) :
    ∀ l : List F, (l.filter P).length ≤ 1 →
      (l.flatMap fun f => (if P f then X else []) ++ g f).count κ ≤ X.count κ + (l.flatMap g).count κ
  | [], _ => by simp
  | f :: l, h => by
    rw [List.filter_cons] at h
    simp only [List.flatMap_cons, List.count_append]
    by_cases hp : P f = true
    · simp only [hp, ↓reduceIte, List.length_cons] at h
      have e : (l.flatMap fun f => (if P f then X else []) ++ g f) = l.flatMap g := by
        refine List.flatMap_congr fun x hx => ?_
        have : P x = false := by
          by_contra hc
          have : 0 < (l.filter P).length := List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, by simpa using hc⟩)
          omega
        simp [this]
      rw [e]; simp only [hp, ↓reduceIte]; omega
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      have := count_flatMap_front P X g κ l h
      simp only [hp, Bool.false_eq_true, ↓reduceIte, List.count_nil]
      omega

theorem nodup_front {X Y : List ℕ} {n : ℕ} (hX : X.Nodup) (hY : Y.Nodup) (hXn : ∀ x ∈ X, n ≤ x) (hYn : ∀ y ∈ Y, y < n)
    {Z : List ℕ} (hZ : ∀ κ, Z.count κ ≤ X.count κ + Y.count κ) : Z.Nodup := by
  refine List.nodup_iff_count_le_one.mpr fun κ => ?_
  have h1 := hZ κ
  by_cases hk : κ ∈ X
  · have : Y.count κ = 0 := List.count_eq_zero.mpr fun hy => by have := hXn κ hk; have := hYn κ hy; omega
    have := List.nodup_iff_count_le_one.mp hX κ; omega
  · have : X.count κ = 0 := List.count_eq_zero.mpr hk
    have := List.nodup_iff_count_le_one.mp hY κ; omega

include hI h hface hform in
/-- **The nodes below the contents and the maps of the forms after the contraction are visited once each.** -/
theorem m2Core_belowSep : r'.BelowSep := by
  have hold := hI.belowSep
  obtain ⟨hc0, hra0⟩ := m2CupFace_mem hface
  obtain ⟨hfm0, hfn0⟩ := m2Form_mem hform
  have hone := filter_mem_length_le r.faces Prod.fst (r.m2Ra d) hI.facesNodup.1
  have hcont : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := fun f hf => by
    obtain ⟨its, hl⟩ := hI.contentLegs f hf
    exact lt_of_exprLegs_some hl
  have hlen := length_m2Op_exprs h
  have hBlt : ∀ j < r.exprs.length, ∀ x ∈ r.below (r.exprs.length + 1) j, x < r.exprs.length :=
    fun j hj x hx => below_lt_length r hI.exprBackward _ j hj x hx
  have hfc : ∀ f ∈ r.faces, r.m2Ra d ∈ f.1 → f = r.m2CupFace d := fun f hf hra =>
    eq_of_filter_length_le hone hf hc0 (by simpa using hra) (by simpa using hra0)
  have hcontents := m2Core_contents h
  have hfaces : ∀ f' ∈ r'.faces, ∃ f ∈ r.faces, f'.2.2 =
      if r.m2Ra d ∈ f.1 then cupChainTop (r.m2Pn d) f.2.2 r.exprs.length else f.2.2 := by
    intro f' hf'
    have hmem : f'.2.2 ∈ r'.faces.map (fun f => f.2.2) := List.mem_map_of_mem hf'
    rw [hcontents, List.mem_map] at hmem
    obtain ⟨f, hf, he⟩ := hmem
    exact ⟨f, hf, he.symm⟩
  by_cases hpn : r.m2Pn d = []
  · -- no cup: the contents and forms keep their nodes
    have hC : r'.faces.map (fun f => f.2.2) = r.faces.map fun f => f.2.2 := by
      rw [hcontents]; refine List.map_congr_left fun f _ => ?_; split <;> simp [cupChainTop, hpn]
    have hF := m2Core_forms h
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpn)] at hF
    have bc : ∀ f ∈ r.faces, r'.below (r'.exprs.length + 1) f.2.2 = r.below (r.exprs.length + 1) f.2.2 :=
      fun f hf => m2_below_old hI h hface hform (hcont f hf) (by have := hcont f hf; omega)
    have bm : ∀ fm ∈ r.forms, r'.below (r'.exprs.length + 1) fm.map = r.below (r.exprs.length + 1) fm.map :=
      fun fm hfm => m2_below_old hI h hface hform (form_lt hI hfm).2 (by have := (form_lt hI hfm).2; omega)
    refine ⟨?_, ?_, fun f' hf' fm hfm hne x hx hx' => ?_⟩
    · rw [hC, List.flatMap_map, List.flatMap_congr fun f hf => bc f hf, ← List.flatMap_map]; exact hold.1
    · rw [hF, List.flatMap_map, List.flatMap_congr fun fm hfm => bm fm hfm, ← List.flatMap_map]; exact hold.2.1
    · rw [hF] at hfm
      obtain ⟨f, hf, he⟩ := hfaces f' hf'
      have e' : f'.2.2 = f.2.2 := by rw [he]; split <;> simp [cupChainTop, hpn]
      rw [e', bc f hf] at hx
      rw [bm fm hfm] at hx'
      exact hold.2.2 f hf fm hfm (by rw [← e']; exact hne) x hx hx'
  · have hL : 0 < (r.m2Pn d).length := List.length_pos_iff.mpr hpn
    set ch₁ := (List.range (r.m2Pn d).length).reverse.map (r.exprs.length + ·)
    set ch₂ := (List.range (r.m2Pn d).length).reverse.map (r.exprs.length + (r.m2Pn d).length + ·)
    have hch₁ : ∀ x ∈ ch₁, r.exprs.length ≤ x ∧ x < r.exprs.length + (r.m2Pn d).length := by
      intro x hx; simp only [ch₁, List.mem_map, List.mem_reverse, List.mem_range] at hx
      obtain ⟨k, hk, rfl⟩ := hx; omega
    have hch₂ : ∀ x ∈ ch₂, r.exprs.length + (r.m2Pn d).length ≤ x := by
      intro x hx; simp only [ch₂, List.mem_map, List.mem_reverse, List.mem_range] at hx
      obtain ⟨k, hk, rfl⟩ := hx; omega
    have nd₁ : ch₁.Nodup := List.Nodup.map (fun a b e => by simpa using e) (List.nodup_reverse.mpr List.nodup_range)
    have nd₂ : ch₂.Nodup := List.Nodup.map (fun a b e => by simpa using e) (List.nodup_reverse.mpr List.nodup_range)
    have top₁ := m2_below_top₁ hI h hface hform hpn
    have top₂ := m2_below_top₂ hI h hface hform hpn
    have bc : ∀ f ∈ r.faces, r'.below (r'.exprs.length + 1)
        (if r.m2Ra d ∈ f.1 then cupChainTop (r.m2Pn d) f.2.2 r.exprs.length else f.2.2) =
        (if decide (r.m2Ra d ∈ f.1) then ch₁ else []) ++ r.below (r.exprs.length + 1) f.2.2 := by
      intro f hf
      by_cases hra : r.m2Ra d ∈ f.1
      · simp only [hra, ↓reduceIte, decide_true, cupChainTop, hpn]
        rw [show r.exprs.length + (r.m2Pn d).length - 1 = r.exprs.length + ((r.m2Pn d).length - 1) by omega, top₁,
          hfc f hf hra]
      · simp only [hra, ↓reduceIte, decide_false, Bool.false_eq_true, List.nil_append]
        exact m2_below_old hI h hface hform (hcont f hf) (by have := hcont f hf; omega)
    have hF := m2Core_forms h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hpn), cupChainTop_of_ne hpn, cupChainTop_of_ne hpn] at hF
    have bm : ∀ fm ∈ r.forms, r'.below (r'.exprs.length + 1) fm.map = r.below (r.exprs.length + 1) fm.map :=
      fun fm hfm => m2_below_old hI h hface hform (form_lt hI hfm).2 (by have := (form_lt hI hfm).2; omega)
    refine ⟨?_, ?_, fun f' hf' fm hfm hne x hx hx' => ?_⟩
    · rw [hcontents, List.flatMap_map, List.flatMap_congr bc]
      refine nodup_front nd₁ hold.1 (fun x hx => (hch₁ x hx).1) (fun y hy => ?_) fun κ => ?_
      · obtain ⟨c, hc, hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
        exact hBlt _ (hcont f hf) y hy
      · rw [List.flatMap_map]
        exact count_flatMap_front (fun f => decide (r.m2Ra d ∈ f.1)) ch₁ _ κ r.faces hone
    · rw [hF, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton]
      simp only
      rw [show r.exprs.length + (r.m2Pn d).length + ((r.m2Pn d).length - 1) =
        r.exprs.length + (r.m2Pn d).length + ((r.m2Pn d).length - 1) from rfl, top₂]
      have e1 : ((r.forms.filter fun fm => fm.node ≠ (r.m2CupFace d).2.2).map BVForm.map).flatMap
          (r'.below (r'.exprs.length + 1)) =
          ((r.forms.filter fun fm => fm.node ≠ (r.m2CupFace d).2.2).map BVForm.map).flatMap
            (r.below (r.exprs.length + 1)) := by
        rw [List.flatMap_map, List.flatMap_map]
        exact List.flatMap_congr fun fm hfm => bm fm (List.mem_of_mem_filter hfm)
      rw [e1]
      refine nodup_front nd₂ hold.2.1 hch₂ (fun y hy => ?_) fun κ => ?_
      · obtain ⟨c, hc, hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨fm, hfm, rfl⟩ := List.mem_map.mp hc
        have := hBlt _ (form_lt hI hfm).2 y hy; omega
      · have c3 := count_flatMap_filter (fun fm : BVForm => r.below (r.exprs.length + 1) fm.map)
          (fun fm => decide (fm.node ≠ (r.m2CupFace d).2.2)) r.forms κ
        have c4 := count_le_flatMap (fun fm : BVForm => r.below (r.exprs.length + 1) fm.map)
          (List.mem_filter.mpr ⟨hfm0, by simp [hfn0]⟩ : r.m2Form d ∈ r.forms.filter
            fun fm => !decide (fm.node ≠ (r.m2CupFace d).2.2)) κ
        have eA : ((r.forms.filter fun fm => fm.node ≠ (r.m2CupFace d).2.2).map BVForm.map).flatMap
            (r.below (r.exprs.length + 1)) = (r.forms.filter fun fm => decide (fm.node ≠ (r.m2CupFace d).2.2)).flatMap
              (fun fm : BVForm => r.below (r.exprs.length + 1) fm.map) := by
          rw [List.flatMap_map]
        have eY : (r.forms.map BVForm.map).flatMap (r.below (r.exprs.length + 1)) =
            r.forms.flatMap (fun fm : BVForm => r.below (r.exprs.length + 1) fm.map) := by
          rw [List.flatMap_map]
        rw [eA, eY, List.count_append, List.count_append]
        simp only [ch₂] at *
        omega
    · rw [hF] at hfm
      obtain ⟨f, hf, he⟩ := hfaces f' hf'
      rcases List.mem_append.mp hfm with hfm | hfm
      · have hfm' := List.mem_of_mem_filter hfm
        have hnc : fm.node ≠ (r.m2CupFace d).2.2 := by simpa using (List.mem_filter.mp hfm).2
        rw [bm fm hfm'] at hx'
        rw [he, bc f hf] at hx
        rcases List.mem_append.mp hx with hx | hx
        · split at hx
          · have := (hch₁ x hx).1; have := hBlt _ (form_lt hI hfm').2 x hx'; omega
          · simp at hx
        · by_cases hra : r.m2Ra d ∈ f.1
          · rw [hfc f hf hra] at hx
            exact hold.2.2 _ hc0 fm hfm' hnc x hx hx'
          · refine hold.2.2 f hf fm hfm' (fun e => hne ?_) x hx hx'
            rw [he]; simp [hra, e]
      · rw [List.mem_singleton] at hfm
        subst hfm
        simp only at hne hx'
        rw [top₂] at hx'
        by_cases hra : r.m2Ra d ∈ f.1
        · exfalso; apply hne; rw [he]; simp [hra, cupChainTop, hpn]; omega
        · rw [he] at hx
          simp only [hra, ↓reduceIte] at hx
          rw [m2_below_old hI h hface hform (hcont f hf) (by have := hcont f hf; omega)] at hx
          rcases List.mem_append.mp hx' with hx' | hx'
          · have := hch₂ x hx'; have := hBlt _ (hcont f hf) x hx; omega
          · have hne' : (r.m2Form d).node ≠ f.2.2 := by
              rw [hfn0]; intro e
              have := List.inj_on_of_nodup_map hI.contentsFree.1 hc0 hf e
              exact hra (this ▸ hra0)
            exact hold.2.2 f hf _ hfm0 hne' x hx hx'

end SymPlGH.Paper.Section14Record
