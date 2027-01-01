module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvForms

/-!
# The nodes below the contents and the maps after the pass (proof of Theorem 14.10, `Clearing`, on records)

Below an old node the record after the pass has the old nodes (`below_append_eq`, with enough fuel
`below_fuel_eq`); below the last cup of a chain lie the cups of the chain and the nodes below the node it starts on
(`below_chain_eq`). So the nodes below the contents, and below the maps of the forms, are visited once each after the
pass, and nothing below a content lies below the map of a form of another node (`passRec_belowSep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Nodes below a node -/

theorem below_succ' (r : Record) (F i : ℕ) :
    r.below (F + 1) i = i :: ((r.exprs.getD i (.cup 0)).refs.flatMap (r.below F)) := rfl

/-- **Enough fuel reaches all nodes below**: with backward references, the nodes below `u` are the same for all
fuel above `u`. -/
theorem below_fuel_eq {r : Record} (hB : r.ExprsBackward) : ∀ (u F G : ℕ), u < F → u < G →
    r.below F u = r.below G u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro F G hF hG
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    obtain ⟨G, rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
    rw [below_succ', below_succ']
    congr 1
    refine List.flatMap_congr fun c hc => ?_
    by_cases hu : u < r.exprs.length
    · rw [List.getD_eq_getElem _ _ hu] at hc
      have := hB u hu c hc
      exact ih c this F G (by omega) (by omega)
    · rw [List.getD_eq_default _ _ (by omega)] at hc
      simp [ENode.refs] at hc

/-- **Appended nodes leave the nodes below an old node.** -/
theorem below_append_eq {r r' : Record} {new : List ENode} (hn : r'.exprs = r.exprs ++ new)
    (hB : r.ExprsBackward) : ∀ (F u : ℕ), u < r.exprs.length → r'.below F u = r.below F u
  | 0, _, _ => rfl
  | F + 1, u, hu => by
    rw [below_succ', below_succ']
    have e : r'.exprs.getD u (.cup 0) = r.exprs.getD u (.cup 0) := by
      rw [hn, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left hu,
        List.getD_eq_getElem _ _ hu]
    rw [e]
    congr 1
    refine List.flatMap_congr fun c hc => ?_
    rw [List.getD_eq_getElem _ _ hu] at hc
    exact below_append_eq hn hB F c (lt_trans (hB u hu c hc) hu)

/-- The nodes below an old node are old. -/
theorem below_lt {r : Record} (hB : r.ExprsBackward) : ∀ (F u : ℕ), u < r.exprs.length →
    ∀ x ∈ r.below F u, x < r.exprs.length
  | 0, _, _, x, hx => by simp [Record.below] at hx
  | F + 1, u, hu, x, hx => by
    rw [below_succ'] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
      rw [List.getD_eq_getElem _ _ hu] at hc
      exact below_lt hB F c (lt_trans (hB u hu c hc) hu) x hx

/-- **Below the `j`-th node of a chain of placed cups**: the cups before it and the nodes below the node it starts
on. -/
theorem below_chain_eq (r' : Record) (ps : List ℕ) (a n pos : ℕ)
    (hch : ∀ j (hj : j < ps.length), ∃ hi : n + j < r'.exprs.length, r'.exprs[n + j] =
      .placeCup ps[j] (chainBase a n j) (pos + nodesLetters r'.program (ps.take j))) :
    ∀ j ≤ ps.length, ∀ F,
      r'.below (F + j) (chainBase a n j) = ((List.range j).reverse.map (n + ·)) ++ r'.below F a := by
  intro j
  induction j with
  | zero => intro _ F; rfl
  | succ j ih =>
    intro hj F
    obtain ⟨hi, he⟩ := hch j hj
    have hb : chainBase a n (j + 1) = n + j := by simp [chainBase]
    rw [hb, show F + (j + 1) = (F + j) + 1 by omega, below_succ', List.getD_eq_getElem _ _ hi, he]
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [ih (by omega) F, List.range_succ, List.reverse_append]
    simp

theorem flatMap_ite_one {α β : Type} (P : α → Bool) (X : List β) :
    ∀ l : List α, (l.filter P).length = 1 → (l.flatMap fun a => if P a then X else []) = X
  | [], h => by simp at h
  | a :: l, h => by
    rw [List.flatMap_cons]
    by_cases hP : P a = true
    · rw [List.filter_cons_of_pos hP, List.length_cons] at h
      have h0 : l.filter P = [] := List.length_eq_zero_iff.mp (by omega)
      have : (l.flatMap fun a => if P a then X else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro b hb
        have : P b = false := by
          by_contra hb'
          have := List.mem_filter.mpr ⟨hb, by simpa using hb'⟩
          rw [h0] at this; simp at this
        simp [this]
      simp [hP, this]
    · rw [List.filter_cons_of_neg hP] at h
      simp [hP, flatMap_ite_one P X l h]

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

section Sep

variable (hS : StageInv K letters r) (hs : PassSpot r k)
  (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2)

include hS hs hform in
/-- **After the pass the nodes below the contents and the maps of the forms are visited once each**, and nothing below
a content lies below the map of a form of another node. -/
theorem passRec_belowSep : (r.passRec k).BelowSep := by
  have hE := passRec_extends hS hs
  obtain ⟨new, hn⟩ := hE.exprs
  have hBk' := passRec_exprsBackward hS hs hform
  have hlen := length_passRec_exprs hs
  have hpn := passPn_ne hs
  have hL : 0 < (r.passPn k).length := List.length_pos_iff.mpr hpn
  obtain ⟨hc0, hk0⟩ := passCupFace_mem hs.face_k
  obtain ⟨hfm0, hfn0⟩ := passForm_mem hform
  obtain ⟨hc, hcf⟩ := pass_content_facts hS hs
  obtain ⟨hm, hmf, hmc⟩ := pass_map_facts hS hform
  have hcont : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := fun f hf => by
    obtain ⟨its, hl, -⟩ := hS.contentItems f hf
    exact lt_of_exprLegs_some hl
  set n₀ := r.exprs.length
  set L := (r.passPn k).length
  set F₀ := (r.passRec k).exprs.length + 1
  set B : ℕ → List ℕ := fun u => r.below (n₀ + 1) u
  -- old nodes
  have hold : ∀ u, u < n₀ → (r.passRec k).below F₀ u = B u := by
    intro u hu
    rw [below_fuel_eq hBk' u F₀ (n₀ + 1) (by omega) (by omega)]
    exact below_append_eq hn hS.exprBackward _ u hu
  have hBlt : ∀ u, u < n₀ → ∀ x ∈ B u, x < n₀ := fun u hu => below_lt hS.exprBackward _ u hu
  -- the chains
  have hch₁ := below_chain_eq (r.passRec k) (r.passPn k) (r.passCupFace k).2.2 n₀ (r.passPos k)
    (fun j hj => by obtain ⟨hi, he⟩ := passRec_getElem_first hs j hj; exact ⟨hi, by rw [he]; rfl⟩) L le_rfl
    (F₀ - L)
  have hch₂ := below_chain_eq (r.passRec k) (r.passPn k) (r.passForm k).map (n₀ + L) (r.passPos k)
    (fun j hj => by obtain ⟨hi, he⟩ := passRec_getElem_second hs j hj; exact ⟨hi, by rw [he]; rfl⟩) L le_rfl
    (F₀ - L)
  rw [show F₀ - L + L = F₀ by omega, ← cupChainTop_eq_chainBase] at hch₁ hch₂
  have hc₁ : (r.passRec k).below (F₀ - L) (r.passCupFace k).2.2 = B (r.passCupFace k).2.2 := by
    rw [below_fuel_eq hBk' _ (F₀ - L) (n₀ + 1) (by omega) (by omega)]
    exact below_append_eq hn hS.exprBackward _ _ hc
  have hc₂ : (r.passRec k).below (F₀ - L) (r.passForm k).map = B (r.passForm k).map := by
    rw [below_fuel_eq hBk' _ (F₀ - L) (n₀ + 1) (by omega) (by omega)]
    exact below_append_eq hn hS.exprBackward _ _ hm
  rw [hc₁] at hch₁
  rw [hc₂] at hch₂
  set C₁ := (List.range L).reverse.map (n₀ + ·)
  set C₂ := (List.range L).reverse.map (n₀ + L + ·)
  have hC₁ : ∀ x ∈ C₁, n₀ ≤ x ∧ x < n₀ + L := by
    intro x hx; simp only [C₁, List.mem_map, List.mem_reverse, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx; omega
  have hC₂ : ∀ x ∈ C₂, n₀ + L ≤ x := by
    intro x hx; simp only [C₂, List.mem_map, List.mem_reverse, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx; omega
  have hnd₁ : C₁.Nodup := (List.nodup_reverse.mpr List.nodup_range).map fun a b h => by omega
  have hnd₂ : C₂.Nodup := (List.nodup_reverse.mpr List.nodup_range).map fun a b h => by omega
  have hone := filter_mem_length_le r.faces Prod.fst k hS.facesNodup.1
  have hone' : (r.faces.filter fun f => decide (k ∈ f.1)).length = 1 := by
    have : 0 < (r.faces.filter fun f => decide (k ∈ f.1)).length :=
      List.length_pos_iff_exists_mem.mpr ⟨_, List.mem_filter.mpr ⟨hc0, by simpa using hk0⟩⟩
    omega
  -- the contents after the pass
  have hcontent : ∀ f ∈ r.faces, (r.passRec k).below F₀
      (if k ∈ f.1 then cupChainTop (r.passPn k) f.2.2 n₀ else f.2.2) =
      (if decide (k ∈ f.1) then C₁ else []) ++ B f.2.2 := by
    intro f hf
    by_cases hk : k ∈ f.1
    · have hfc : f = r.passCupFace k := face_unique hS hf hc0 hk hk0
      subst hfc
      simp only [hk, ite_true, decide_true]
      exact hch₁
    · simp only [hk, ite_false, decide_false, List.nil_append]
      exact hold _ (hcont f hf)
  have hmaps : ∀ fm ∈ (r.passRec k).forms, ((fm ∈ r.forms ∧ fm.node ≠ (r.passCupFace k).2.2) ∧
      (r.passRec k).below F₀ fm.map = B fm.map) ∨
      (fm.node = cupChainTop (r.passPn k) (r.passCupFace k).2.2 n₀ ∧
        (r.passRec k).below F₀ fm.map = C₂ ++ B (r.passForm k).map) := by
    intro fm hfm
    rw [passRec_forms hs.fz_ne, List.mem_append, List.mem_filter, List.mem_singleton] at hfm
    rcases hfm with ⟨h1, h2⟩ | rfl
    · exact Or.inl ⟨⟨h1, by simpa using h2⟩, hold _ (form_lt' hS h1).2⟩
    · exact Or.inr ⟨rfl, hch₂⟩
  obtain ⟨sep₁, sep₂, sep₃⟩ := hS.belowSep
  refine ⟨?_, ?_, ?_⟩
  · -- the contents
    rw [passRec_faces hs.fz_ne, List.map_map]
    have e : ((r.faces.map ((fun f => f.2.2) ∘ fun f =>
        (f.1, f.1.map (r.passE k f), if k ∈ f.1 then cupChainTop (r.passPn k) f.2.2 n₀ else f.2.2))).flatMap
          ((r.passRec k).below F₀)) =
        r.faces.flatMap fun f => (if decide (k ∈ f.1) then C₁ else []) ++ B f.2.2 := by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun f hf => hcontent f hf
    rw [e]
    refine ((flatMap_append_fun' _ _ r.faces).nodup_iff).mpr ?_
    rw [flatMap_ite_one _ C₁ r.faces hone']
    have hold₁ : (r.faces.flatMap fun f => B f.2.2).Nodup := by
      have := sep₁; rw [List.flatMap_map] at this; exact this
    refine List.nodup_append.mpr ⟨hnd₁, hold₁, fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hb
    have := hBlt _ (hcont f hf) a hx
    have := (hC₁ a ha).1
    omega
  · -- the maps
    rw [passRec_forms hs.fz_ne, List.map_append, List.flatMap_append]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show cupChainTop (r.passPn k) (r.passForm k).map (n₀ + L) = cupChainTop (r.passPn k) (r.passForm k).map
      (n₀ + L) from rfl, hch₂]
    have e₁ : ((r.forms.filter fun fm => fm.node ≠ (r.passCupFace k).2.2).map BVForm.map).flatMap
        ((r.passRec k).below F₀) =
        ((r.forms.filter fun fm => fm.node ≠ (r.passCupFace k).2.2).map BVForm.map).flatMap B := by
      refine List.flatMap_congr fun u hu => ?_
      obtain ⟨fm, hfm, rfl⟩ := List.mem_map.mp hu
      exact hold _ (form_lt' hS (List.mem_filter.mp hfm).1).2
    rw [e₁]
    -- the old maps: the filtered ones and the map of the form of the face of `k`
    have hrest : (r.forms.filter fun fm => !decide (fm.node ≠ (r.passCupFace k).2.2)) = [r.passForm k] := by
      have hmem : r.passForm k ∈ r.forms.filter fun fm => !decide (fm.node ≠ (r.passCupFace k).2.2) :=
        List.mem_filter.mpr ⟨hfm0, by simp [hfn0]⟩
      have hle : (r.forms.filter fun fm => !decide (fm.node ≠ (r.passCupFace k).2.2)).length ≤ 1 := by
        have hnd := hS.formsNodup.1.sublist ((List.filter_sublist
          (p := fun fm => !decide (fm.node ≠ (r.passCupFace k).2.2))).map BVForm.node)
        rcases hl : r.forms.filter (fun fm => !decide (fm.node ≠ (r.passCupFace k).2.2)) with _ | ⟨a, _ | ⟨b, l⟩⟩
        · rw [hl]; simp
        · rw [hl]; simp
        · exfalso
          rw [hl] at hnd
          have ha : a.node = (r.passCupFace k).2.2 := by
            have := List.mem_filter.mp (show a ∈ r.forms.filter _ by rw [hl]; simp); simpa using this.2
          have hb : b.node = (r.passCupFace k).2.2 := by
            have := List.mem_filter.mp (show b ∈ r.forms.filter _ by rw [hl]; simp); simpa using this.2
          simp only [List.map_cons, List.nodup_cons, List.mem_cons, ha, hb, true_or, not_true] at hnd
          exact hnd.1
      rcases hl : r.forms.filter (fun fm => !decide (fm.node ≠ (r.passCupFace k).2.2)) with _ | ⟨a, _ | ⟨b, l⟩⟩
      · rw [hl] at hmem; simp at hmem
      · rw [hl] at hmem ⊢; simp at hmem; rw [hmem]
      · rw [hl] at hle; simp at hle
    have hperm : ((r.forms.map BVForm.map).flatMap B).Perm
        (((r.forms.filter fun fm => fm.node ≠ (r.passCupFace k).2.2).map BVForm.map).flatMap B ++
          B (r.passForm k).map) := by
      have := ((List.filter_append_perm (fun fm => decide (fm.node ≠ (r.passCupFace k).2.2)) r.forms).map
        BVForm.map).flatMap_right B
      rw [hrest] at this
      simpa [List.map_append, List.flatMap_append] using this.symm
    have hold₂ : ((r.forms.map BVForm.map).flatMap B).Nodup := sep₂
    have hnd₃ := hperm.nodup_iff.mp hold₂
    have : (((r.forms.filter fun fm => fm.node ≠ (r.passCupFace k).2.2).map BVForm.map).flatMap B ++
        (C₂ ++ B (r.passForm k).map)).Perm (C₂ ++ (((r.forms.filter fun fm => fm.node ≠ (r.passCupFace k).2.2).map
          BVForm.map).flatMap B ++ B (r.passForm k).map)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    refine this.nodup_iff.mpr (List.nodup_append.mpr ⟨hnd₂, hnd₃, fun a ha b hb hab => ?_⟩)
    subst hab
    have hlt : a < n₀ := by
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hb
        obtain ⟨fm, hfm, rfl⟩ := List.mem_map.mp hu
        exact hBlt _ (form_lt' hS (List.mem_filter.mp hfm).1).2 a hx
      · exact hBlt _ hm a hb
    have := hC₂ a ha
    omega
  · -- apart
    intro f' hf' fm' hfm' hne x hx hx'
    rw [passRec_faces hs.fz_ne] at hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    rw [hcontent f hf] at hx
    rcases hmaps fm' hfm' with ⟨⟨h1, h2⟩, hb⟩ | ⟨h1, hb⟩
    · rw [hb] at hx'
      have hxlt := hBlt _ (form_lt' hS h1).2 x hx'
      rcases List.mem_append.mp hx with hx | hx
      · split at hx
        · have := (hC₁ x hx).1; omega
        · simp at hx
      · by_cases hk : k ∈ f.1
        · have hfc : f = r.passCupFace k := face_unique hS hf hc0 hk hk0
          subst hfc
          exact sep₃ _ hf fm' h1 h2 x hx hx'
        · have hne' : fm'.node ≠ f.2.2 := by simpa [hk] using hne
          exact sep₃ f hf fm' h1 hne' x hx hx'
    · rw [hb] at hx'
      by_cases hk : k ∈ f.1
      · have hfc := face_unique hS hf hc0 hk hk0
        subst hfc
        exfalso; apply hne; rw [h1]; simp only [if_pos hk0]; rfl
      · simp only [hk, decide_false, ite_false, List.nil_append] at hx
        have hxlt := hBlt _ (hcont f hf) x hx
        rcases List.mem_append.mp hx' with hx' | hx'
        · have := hC₂ x hx'; omega
        · have hfc : f ≠ r.passCupFace k := fun e => hk (e ▸ hk0)
          have hne' : (r.passForm k).node ≠ f.2.2 := by
            rw [hfn0]
            intro e
            exact hfc (List.inj_on_of_nodup_map hS.contentsFree.1 hf hc0 e.symm)
          exact sep₃ f hf _ hfm0 hne' x hx hx'

end Sep

end SymPlGH.Paper.Section14Record
