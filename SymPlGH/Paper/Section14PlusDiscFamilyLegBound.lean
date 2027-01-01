module

public import SymPlGH.Paper.Section14PlusDiscFamilyMapCost

/-! The leg table when application nodes read previously paid maps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- Pay for each applied map from the local budget of the application,
leaving only argument references to be charged to earlier nodes. -/
theorem MapsPaid.cost_bound {es : List ENode} (hpaid : MapsPaid es)
    (hlin : ∀ j, (es.flatMap ENode.argRefs).count j ≤ 1)
    (hback : ∀ k (h : k < es.length), ∀ a ∈ es[k].refs, a < k)
    (μ : ℕ → ℕ) (B : ℕ) (hc : DiscNodeCost es μ B) :
    ∀ j < es.length, μ j ≤ es.length * ((es.length + 1) * B) := by
  let args := fun k => (es.getD k (.cup 0)).argRefs
  have hcharge : ∀ e ∈ es, B + (e.refs.map μ).sum ≤
      (es.length + 1) * B + (e.argRefs.map μ).sum := by
    intro e he
    rw [Nat.succ_mul]
    cases e with
    | apply m a =>
      have hm := hpaid μ B hc m a he
      simp only [ENode.argRefs, ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    | _ => exact Nat.add_le_add_right (Nat.le_add_left B (es.length * B)) _
  have hstep : ∀ k < es.length, μ k ≤ (es.length + 1) * B + ((args k).map μ).sum := by
    intro k hk
    unfold args
    rw [List.getD_eq_getElem _ _ hk]
    exact (hc k es[k] (List.getElem?_eq_getElem hk)).trans (hcharge _ (List.getElem_mem hk))
  have hlin' : ∀ j, (readBy args es.length).count j ≤ 1 := by
    have h : readBy args es.length = es.flatMap ENode.argRefs :=
      flatMap_range_getD ENode.argRefs (.cup 0) es
    rw [h]
    exact hlin
  have hback' : ∀ k < es.length, ∀ a ∈ args k, a < k := by
    intro k hk a ha
    apply hback k hk a
    unfold args at ha
    rw [List.getD_eq_getElem _ _ hk] at ha
    generalize es[k] = e at ha ⊢
    cases e with
    | apply m b => simp only [ENode.argRefs] at ha; simp [ENode.refs, List.mem_singleton.mp ha]
    | _ => exact ha
  have h := (linear_size_le μ args (fun _ => (es.length + 1) * B) es.length
    hstep hlin' hback' es.length le_rfl).2
  simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using h

private theorem paid_leg_quartic (A B T n m u : ℕ) (hm : m ≤ n) (hn : n ≤ T)
    (hu : u ≤ m * (n * ((n + 1) * (10 * T + 30)) + 1)) :
    2 * A + 1 + 2 * (u + 1) ≤ 200 * (2 * (2 * A + 1 + B) + 1 + T + 1) ^ 4 := by
  have hut : u ≤ T * (T * ((T + 1) * (10 * T + 30)) + 1) :=
    hu.trans (Nat.mul_le_mul (hm.trans hn) (Nat.add_le_add_right
      (Nat.mul_le_mul hn (Nat.mul_le_mul_right _ (Nat.add_le_add_right hn 1))) 1))
  ring_nf at hut ⊢
  omega

/-- The leg table at every prefix of the fold fits a quartic bound when
argument references are linear and applied maps are paid. -/
theorem legsFold_bound_paid (lens : List ℕ) (ens : List (ENode × Option (List Item × List Item)))
    (hpaid : MapsPaid (ens.map Prod.fst))
    (hlin : ∀ j, ((ens.map Prod.fst).flatMap ENode.argRefs).count j ≤ 1)
    (hback : ∀ k (h : k < ens.length), ∀ a ∈ (ens[k]).1.refs, a < k) :
    ∀ consumed remaining, ens = consumed ++ remaining →
      LStB.size (consumed.foldl legsStep (lens, [])) ≤
        200 * ((prodBitEncoding LStB (listBitEncoding LEntB)).size ((lens, []), ens) + 1) ^ 4 := by
  intro consumed remaining hsplit
  have hm : consumed.length ≤ ens.length := by rw [hsplit]; simp
  have hc : consumed = ens.take consumed.length := by rw [hsplit]; simp
  set n := ens.length
  set T := (listBitEncoding LEntB).size ens
  have hF : consumed.foldl legsStep (lens, []) = (lens, legsAt lens ens consumed.length) := by
    have h1 := foldl_legsStep_fst lens consumed []
    rw [legsAt, ← hc]
    exact Prod.ext h1 rfl
  rw [hF]
  let μ := fun j => OLegsB.size ((legsAt lens ens n).getD j none)
  have hcost : DiscNodeCost (ens.map Prod.fst) μ (10 * T + 30) := by
    intro k e hk
    obtain ⟨hk0, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    rw [List.getElem_map]
    have hk' : k < ens.length := by simpa using hk0
    have he : (legsAt lens ens n).getD k none = legsDyn lens (legsAt lens ens k) ens[k].1 ens[k].2 := by
      rw [legsAt_getD lens ens n (k + 1) k (by omega) le_rfl (by omega), legsAt_succ lens ens k hk',
        List.getD_append_right _ _ _ _ (by rw [length_legsAt lens ens k (by omega)])]
      simp [length_legsAt lens ens k (by omega)]
    have hs := legsDyn_size lens (legsAt lens ens k) ens[k].1 ens[k].2
    simp only [Prod.mk.eta] at hs
    have ht : LEntB.size ens[k] ≤ T :=
      elementSize_le_listBitEncodingSize LEntB (List.getElem_mem hk')
    have hsum : (ens[k].1.refs.map fun a => OLegsB.size ((legsAt lens ens k).getD a none)).sum =
        (ens[k].1.refs.map μ).sum := by
      congr 1
      apply List.map_congr_left
      intro a ha
      exact congrArg OLegsB.size (legsAt_getD lens ens n k a (by omega) le_rfl (hback k hk' a ha)).symm
    rw [hsum] at hs
    change OLegsB.size ((legsAt lens ens n).getD k none) ≤ _
    rw [he]
    omega
  have hback' : ∀ k (h : k < (ens.map Prod.fst).length), ∀ a ∈ (ens.map Prod.fst)[k].refs, a < k := by
    intro k hk
    rw [List.getElem_map]
    exact hback k (by simpa using hk)
  have hμ := hpaid.cost_bound hlin hback' μ _ hcost
  simp only [List.length_map] at hμ
  have hel : ∀ x ∈ (legsAt lens ens consumed.length).map (fun o => OLegsB.size o + 1),
      x ≤ n * ((n + 1) * (10 * T + 30)) + 1 := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
    rw [length_legsAt lens ens _ hm] at hj
    have hg : (legsAt lens ens consumed.length)[j] = (legsAt lens ens n).getD j none := by
      rw [legsAt_getD lens ens n consumed.length j hm le_rfl hj,
        List.getD_eq_getElem _ _ (by rw [length_legsAt lens ens _ hm]; exact hj)]
    rw [hg]
    exact Nat.add_le_add_right (hμ j (by omega)) 1
  have hsum := List.sum_le_length_nsmul _ _ hel
  rw [List.length_map, length_legsAt lens ens _ hm, smul_eq_mul] at hsum
  rw [prodBitEncoding_size, lacc_size, prodBitEncoding_size, prodBitEncoding_size]
  exact paid_leg_quartic _ _ T n consumed.length _ hm (length_le_listBitEncodingSize LEntB ens) hsum


end SymPlGH.Paper.Section14Record
