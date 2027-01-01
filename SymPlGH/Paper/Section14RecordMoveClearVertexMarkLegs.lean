module

public import SymPlGH.Paper.Section14RecordMoveClearVertexMarkVal

/-!
# Legs, renamings and letters below a stack (proof of Theorem 14.10, `Clearing`)

The legs of the chains of a normal form are the sides of the stack, the legs of the tree and the names of the cups,
each once (`pushes_legs`); renamings of lists of distinct legs read on appended lists (`renameLegs_app_left`,
`renameLegs_app_right`, `renameLegs_swap`); renamed legs of trees (`CTree.mapLegs_congr_cv`); and the letters of the
sides of the stacks at a gap (`stackLetters_left`, `stackLetters_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The legs of the chains -/

theorem cupLegs_cons' (x : Word × List ℕ × List ℕ) (cu : List (Word × List ℕ × List ℕ)) :
    cupLegs (x :: cu) = x.2.1 ++ x.2.2 ++ cupLegs cu := by simp [cupLegs]

theorem cupLegs_append' (cu₁ cu₂ : List (Word × List ℕ × List ℕ)) :
    cupLegs (cu₁ ++ cu₂) = cupLegs cu₁ ++ cupLegs cu₂ := by simp [cupLegs]

theorem count_nearFlat_stackRight (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ))
    (h : ps.length = β.length) (n : ℕ) :
    (nearFlat (stackRight ps β)).count n = ((β.map Prod.snd).reverse.flatten).count n := by
  rw [← nearFlat_stackRight ps β h, List.count_reverse]

/-- **The legs of the chains of a normal form**: the sides of the stack, the legs of the tree and the names of the
cups, each once. -/
theorem pushes_legs {ps : StripStack} {X : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    (h : Pushes ps X ch cu) : (ch.flatMap CTree.legs).Perm (nearFlat ps ++ X.legs ++ farFlat ps ++ cupLegs cu) := by
  induction h with
  | leaf ps k => simp [legs_stackOn_cv, CTree.legs, cupLegs]
  | decoder ps d a => simp [legs_stackOn_cv, CTree.legs, cupLegs]
  | nil ps => simp [legs_stackOn_cv, CTree.legs, CForest.legs, cupLegs]
  | strip ps S a b c chains cups _ ih =>
    rw [List.perm_iff_count]
    intro n
    have h₁ := ih.count_eq n
    simp only [nearFlat_append, farFlat_append, List.count_append, CTree.legs] at h₁ ⊢
    omega
  | one ps c chains cups _ ih => simpa [CTree.legs, CForest.legs] using ih
  | cons ps c c' cs block chains chains' cups cups' hb _ _ ih₁ ih₂ =>
    have hl : ps.length = block.length := hb.length_eq
    rw [List.perm_iff_count]
    intro n
    have h₁ := ih₁.count_eq n
    have h₂ := ih₂.count_eq n
    have h₃ := count_nearFlat_stackRight ps block hl n
    rw [nearFlat_stackLeft ps block hl, farFlat_stackLeft ps block hl] at h₁
    rw [farFlat_stackRight ps block hl] at h₂
    simp only [List.flatMap_append, List.count_append, CTree.legs, CForest.legs, cupLegs_append', cupLegs_cons',
      cupBlock] at h₁ h₂ ⊢
    omega

theorem count_le_one_of_nodup {l : List ℕ} (h : l.Nodup) (n : ℕ) : l.count n ≤ 1 :=
  List.nodup_iff_count_le_one.mp h n

theorem one_le_count_of_mem {l : List ℕ} {n : ℕ} (h : n ∈ l) : 1 ≤ l.count n := List.count_pos_iff.mpr h

theorem nodup_of_count {l l' : List ℕ} (h : l'.Nodup) (hc : ∀ n, l.count n ≤ l'.count n) : l.Nodup :=
  List.nodup_iff_count_le_one.mpr fun n => (hc n).trans (count_le_one_of_nodup h n)

theorem ghostLegs_sub {ch : List CTree} {n : ℕ} (h : n ∈ ghostLegs ch) : n ∈ ch.flatMap CTree.legs := by
  obtain ⟨c, hc, hn⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨c, (List.mem_filter.mp hc).1, hn⟩

/-! ## Renamings on appended lists -/

theorem renameLegs_app_left {A₁ A₂ B₁ B₂ : List ℕ} (hl : A₁.length = B₁.length) {n : ℕ} (h : n ∈ A₁) :
    renameLegs (A₁ ++ A₂) (B₁ ++ B₂) n = renameLegs A₁ B₁ n := by
  unfold renameLegs
  have hi : A₁.idxOf n < B₁.length := hl ▸ List.idxOf_lt_length_of_mem h
  rw [if_pos (List.mem_append_left _ h), if_pos h, List.idxOf_append, if_pos h,
    List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left hi]

theorem renameLegs_app_right {A₁ A₂ B₁ B₂ : List ℕ} (hl : A₁.length = B₁.length) {n : ℕ} (h : n ∉ A₁) :
    renameLegs (A₁ ++ A₂) (B₁ ++ B₂) n = renameLegs A₂ B₂ n := by
  unfold renameLegs
  by_cases h₂ : n ∈ A₂
  · rw [if_pos (List.mem_append_right _ h₂), if_pos h₂, List.idxOf_append, if_neg h]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hl]
    simp
  · rw [if_neg (by simp [h, h₂]), if_neg h₂]

theorem map_renameLegs_self {A B : List ℕ} (hA : A.Nodup) (hl : A.length = B.length) :
    A.map (renameLegs A B) = B :=
  List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by
    simp only [List.getElem_map]
    exact renameLegs_getElem B hA i (by simpa using h₁) h₂

theorem renameLegs_swap {A₁ A₂ A₃ B₁ B₂ B₃ : List ℕ} (l₁ : A₁.length = B₁.length) (l₂ : A₂.length = B₂.length)
    (hd : ∀ n ∈ A₁, n ∉ A₂) (n : ℕ) :
    renameLegs (A₁ ++ A₂ ++ A₃) (B₁ ++ B₂ ++ B₃) n = renameLegs (A₂ ++ A₁ ++ A₃) (B₂ ++ B₁ ++ B₃) n := by
  simp only [List.append_assoc]
  by_cases h₁ : n ∈ A₁
  · rw [renameLegs_app_left l₁ h₁, renameLegs_app_right l₂ (hd n h₁), renameLegs_app_left l₁ h₁]
  · by_cases h₂ : n ∈ A₂
    · rw [renameLegs_app_right l₁ h₁, renameLegs_app_left l₂ h₂, renameLegs_app_left l₂ h₂]
    · rw [renameLegs_app_right l₁ h₁, renameLegs_app_right l₂ h₂, renameLegs_app_right l₂ h₂,
        renameLegs_app_right l₁ h₁]

/-! ## Renamed legs of trees -/

mutual
theorem CTree.mapLegs_congr_cv (f g : ℕ → ℕ) : ∀ t : CTree, (∀ n ∈ t.legs, f n = g n) → t.mapLegs f = t.mapLegs g
  | .copy cs, h => by
    simp only [CTree.legs] at h
    simp only [CTree.mapLegs, CForest.mapLegs_congr_cv f g cs h]
  | .strip W a b c, h => by
    simp only [CTree.legs, List.mem_append] at h
    simp only [CTree.mapLegs, List.map_congr_left (fun x hx => h x (Or.inl hx)),
      List.map_congr_left (fun x hx => h x (Or.inr (Or.inr hx))),
      CTree.mapLegs_congr_cv f g c (fun x hx => h x (Or.inr (Or.inl hx)))]
  | .decoder d a, h => by
    simp only [CTree.legs] at h
    simp only [CTree.mapLegs, List.map_congr_left h]
  | .leaf k, _ => rfl

theorem CForest.mapLegs_congr_cv (f g : ℕ → ℕ) : ∀ cs : CForest, (∀ n ∈ cs.legs, f n = g n) →
    cs.mapLegs f = cs.mapLegs g
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.legs, List.mem_append] at h
    simp only [CForest.mapLegs, CTree.mapLegs_congr_cv f g t (fun x hx => h x (Or.inl hx)),
      CForest.mapLegs_congr_cv f g rest (fun x hx => h x (Or.inr hx))]
end

theorem map_fix_cv {f : ℕ → ℕ} {l : List ℕ} (h : ∀ n ∈ l, f n = n) : l.map f = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left h

mutual
theorem CTree.mapLegs_fix_cv (f : ℕ → ℕ) : ∀ t : CTree, (∀ n ∈ t.legs, f n = n) → t.mapLegs f = t
  | .copy cs, h => by
    simp only [CTree.legs] at h
    simp only [CTree.mapLegs, CForest.mapLegs_fix_cv f cs h]
  | .strip W a b c, h => by
    simp only [CTree.legs, List.mem_append] at h
    simp only [CTree.mapLegs, map_fix_cv (fun x hx => h x (Or.inl hx)),
      map_fix_cv (fun x hx => h x (Or.inr (Or.inr hx))),
      CTree.mapLegs_fix_cv f c (fun x hx => h x (Or.inr (Or.inl hx)))]
  | .decoder d a, h => by
    simp only [CTree.legs] at h
    simp only [CTree.mapLegs, map_fix_cv h]
  | .leaf k, _ => rfl

theorem CForest.mapLegs_fix_cv (f : ℕ → ℕ) : ∀ cs : CForest, (∀ n ∈ cs.legs, f n = n) → cs.mapLegs f = cs
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.legs, List.mem_append] at h
    simp only [CForest.mapLegs, CTree.mapLegs_fix_cv f t (fun x hx => h x (Or.inl hx)),
      CForest.mapLegs_fix_cv f rest (fun x hx => h x (Or.inr hx))]
end

mutual
theorem CTree.legs_mapLegs_cv (f : ℕ → ℕ) : ∀ t : CTree, (t.mapLegs f).legs = t.legs.map f
  | .copy cs => by simp only [CTree.mapLegs, CTree.legs, CForest.legs_mapLegs_cv f cs]
  | .strip W a b c => by simp [CTree.mapLegs, CTree.legs, CTree.legs_mapLegs_cv f c]
  | .decoder d a => by simp [CTree.mapLegs, CTree.legs]
  | .leaf k => rfl

theorem CForest.legs_mapLegs_cv (f : ℕ → ℕ) : ∀ cs : CForest, (cs.mapLegs f).legs = cs.legs.map f
  | .nil => rfl
  | .cons t rest => by
    simp [CForest.mapLegs, CForest.legs, CTree.legs_mapLegs_cv f t, CForest.legs_mapLegs_cv f rest]
end

/-! ## Letters of the stacks at a gap -/

theorem flatten_map_eq_of_lengths {f : ℕ → Letter} : ∀ {A : List (List ℕ)} {W : List Word},
    List.Forall₂ (fun a w => a.length = w.length) A W → A.flatten.map f = W.flatten →
    List.Forall₂ (fun a w => a.map f = w) A W
  | [], [], .nil, _ => .nil
  | a :: A, w :: W, .cons h₁ h₂, h => by
    simp only [List.flatten_cons, List.map_append] at h
    obtain ⟨e₁, e₂⟩ := List.append_inj h (by simp [h₁])
    exact .cons e₁ (flatten_map_eq_of_lengths h₂ e₂)

theorem forall₂_reverse_cv {α γ : Type} {R : α → γ → Prop} : ∀ {A : List α} {B : List γ}, List.Forall₂ R A B →
    List.Forall₂ R A.reverse B.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h₁ h₂ => by
    simp only [List.reverse_cons]
    exact List.rel_append (forall₂_reverse_cv h₂) (.cons h₁ .nil)

theorem forall₂_of_reverse_cv {α γ : Type} {R : α → γ → Prop} {A : List α} {B : List γ}
    (h : List.Forall₂ R A.reverse B.reverse) : List.Forall₂ R A B := by
  simpa using forall₂_reverse_cv h

theorem forall₂_swap_cv {α γ : Type} {R : α → γ → Prop} : ∀ {A : List α} {B : List γ}, List.Forall₂ R A B →
    List.Forall₂ (fun b a => R a b) B A
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h₁ h₂ => .cons h₁ (forall₂_swap_cv h₂)

/-- The first sides of a block, read against the words of the stack. -/
theorem block_fst_letters (L : ℕ → Letter) {ps : List (Word × List ℕ × List ℕ)} {β : List (List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β)
    (h : (β.map Prod.fst).reverse.flatten.map L = (ps.map Prod.fst).reverse.flatten) :
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) => gp.1.map L = x.1) ps β := by
  have hl : List.Forall₂ (fun a w => a.length = w.length) (β.map Prod.fst).reverse (ps.map Prod.fst).reverse := by
    refine forall₂_reverse_cv ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (forall₂_swap_cv hb).imp fun {_ _} h => h.1
  have := forall₂_of_reverse_cv (flatten_map_eq_of_lengths hl h)
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at this
  exact forall₂_swap_cv this

/-- The second sides of a block, read against the flipped words of the stack. -/
theorem block_snd_letters (L : ℕ → Letter) {ps : List (Word × List ℕ × List ℕ)} {β : List (List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β)
    (h : (β.map Prod.snd).reverse.flatten.map L = (ps.map Prod.fst).reverse.flatten.map flipLetter) :
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) => gp.2.map L = x.1.map flipLetter)
      ps β := by
  have hl : List.Forall₂ (fun a w => a.length = w.length) (β.map Prod.snd).reverse
      (ps.map fun x => x.1.map flipLetter).reverse := by
    refine forall₂_reverse_cv ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (forall₂_swap_cv hb).imp fun {_ _} h => by simp [h.2]
  have h' : (β.map Prod.snd).reverse.flatten.map L = (ps.map fun x => x.1.map flipLetter).reverse.flatten := by
    rw [h, List.map_flatten, List.map_reverse, List.map_map]
    rfl
  have := forall₂_of_reverse_cv (flatten_map_eq_of_lengths hl h')
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at this
  exact forall₂_swap_cv this

theorem stackLetters_left (L : ℕ → Letter) : ∀ {ps : List (Word × List ℕ × List ℕ)} {β : List (List ℕ × List ℕ)},
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) => gp.1.map L = x.1) ps β →
    StackLetters L ps → StackLetters L (stackLeft ps β)
  | [], [], .nil, _ => fun _ h => by simp [stackLeft] at h
  | x :: ps, g :: β, .cons h₁ h₂, hL => by
    intro y hy
    simp only [stackLeft, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨(hL x List.mem_cons_self).1, h₁⟩
    · exact stackLetters_left L h₂ (fun z hz => hL z (List.mem_cons_of_mem _ hz)) y hy

theorem stackLetters_right (L : ℕ → Letter) : ∀ {ps : List (Word × List ℕ × List ℕ)} {β : List (List ℕ × List ℕ)},
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) => gp.2.map L = x.1.map flipLetter) ps β →
    StackLetters L ps → StackLetters L (stackRight ps β)
  | [], [], .nil, _ => fun _ h => by simp [stackRight] at h
  | x :: ps, g :: β, .cons h₁ h₂, hL => by
    intro y hy
    simp only [stackRight, List.mem_cons] at hy
    rcases hy with rfl | hy
    · refine ⟨?_, (hL x List.mem_cons_self).2⟩
      rw [List.map_reverse, h₁, dualWord_eq_map_flip]
    · exact stackLetters_right L h₂ (fun z hz => hL z (List.mem_cons_of_mem _ hz)) y hy

end SymPlGH.Decision.Even.Open
