module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvSwap
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvBelow

/-!
# The unshaded bigon on records: the nodes below the contents and the maps (proof of Lemma 14.23, `Boxes`)

A replacement of the content of a face and its form (`Record.FaceSwap`) whose new content lies on new nodes above the
old content, and whose new map lies on other new nodes above the old map, keeps the nodes below the contents and
below the maps of the forms visited once each (`FaceSwap.belowSep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

attribute [local instance] Classical.propDecidable

/-- **A list with one entry replaced, mapped to lists**, up to order. -/
theorem flatMap_set_perm {α β : Type} (f : α → List β) (L : List α) {i : ℕ} (hi : i < L.length) (y : α) :
    ((L.set i y).flatMap f ++ f L[i]).Perm (L.flatMap f ++ f y) := by
  have hL : L = L.take i ++ L[i] :: L.drop (i + 1) := by simp
  have hS : L.set i y = L.take i ++ y :: L.drop (i + 1) := by rw [List.set_eq_take_append_cons_drop, if_pos hi]
  rw [hS]
  conv_rhs => rw [hL]
  rw [List.perm_iff_count]
  intro c
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append]
  omega

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} : ∀ {L : List α}, (∀ x ∈ L, f x = g x) →
    L.flatMap f = L.flatMap g
  | [], _ => rfl
  | x :: L, h => by
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, flatMap_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

namespace Record.FaceSwap

variable {s s' : Record} {fi : ℕ} {fm fm' : BVForm} {new : List ENode}

theorem below_old (h : s.FaceSwap s' fi fm fm' new) (hBk : s.ExprsBackward) {u : ℕ} (hu : u < s.exprs.length) :
    s'.below (s'.exprs.length + 1) u = s.below (s.exprs.length + 1) u := by
  rw [below_append_eq h.exprs hBk _ u hu, below_fuel_eq hBk u (s'.exprs.length + 1) (s.exprs.length + 1)
    (by have := h.extends_.length_le; omega) (by omega)]

theorem forms_set (h : s.FaceSwap s' fi fm fm' new) (hnd : (s.forms.map BVForm.node).Nodup) :
    ∃ j, ∃ hj : j < s.forms.length, s.forms[j] = fm ∧ s'.forms = s.forms.set j fm' := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp h.mem
  refine ⟨j, hj, e, ?_⟩
  rw [h.forms]
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  by_cases hk : k = j
  · subst hk; simp [e]
  · have hk' : k < s.forms.length := by simpa using h₂
    rw [List.getElem_set_ne (Ne.symm hk), List.getElem_map]
    have : (s.forms[k]'hk').node ≠ fm.node := by
      intro e'
      rw [← e] at e'
      exact hk ((List.Nodup.getElem_inj_iff (List.Nodup.of_map _ hnd)).mp
        (List.inj_on_of_nodup_map hnd (List.getElem_mem _) (List.getElem_mem _) e'))
    simp [this]

theorem nodup_of_perm_cancel {L X A T : List ℕ} (hp : (X ++ T).Perm (L ++ (A ++ T))) (hL : L.Nodup) (hA : A.Nodup)
    (hd : ∀ x ∈ L, ∀ y ∈ A, x ≠ y) : X.Nodup := by
  have : X.Perm (L ++ A) := by
    rw [← List.append_assoc] at hp
    exact (List.perm_append_right_iff T).mp hp
  exact this.nodup_iff.mpr (List.nodup_append.mpr ⟨hL, hA, hd⟩)

/-- **The nodes below the contents and the maps stay visited once each.** -/
theorem belowSep (h : s.FaceSwap s' fi fm fm' new) (hBk : s.ExprsBackward) (hsep : s.BelowSep)
    (hcf : s.ContentsFree) (hnd : (s.forms.map BVForm.node).Nodup ∧ (s.forms.map BVForm.map).Nodup)
    (hO : OldBelow s)
    (hA : ∃ A : List ℕ, A.Nodup ∧ (∀ x ∈ A, s.exprs.length ≤ x) ∧
      s'.below (s'.exprs.length + 1) fm'.node = A ++ s.below (s.exprs.length + 1) fm.node)
    (hB : ∃ B : List ℕ, B.Nodup ∧ (∀ x ∈ B, s.exprs.length ≤ x) ∧
      s'.below (s'.exprs.length + 1) fm'.map = B ++ s.below (s.exprs.length + 1) fm.map) :
    s'.BelowSep := by
  obtain ⟨A, hAn, hAge, hAe⟩ := hA
  obtain ⟨B, hBn, hBge, hBe⟩ := hB
  set n := s.exprs.length with hn
  have hlt : ∀ u < n, ∀ x ∈ s.below (n + 1) u, x < n := fun u hu x hx => below_lt hBk _ u hu x hx
  have hfi := h.face
  have hc : (s.faces.map fun f => f.2.2)[fi]'(by simpa using hfi) = fm.node := by
    have := h.content
    simp only [Record.contentOf] at this
    rw [List.getD_eq_getElem _ _ hfi] at this
    simpa using this
  have hcn : fm.node < n := (hO.forms fm h.mem).1
  have hmn : fm.map < n := (hO.forms fm h.mem).2
  have hc'n : n ≤ fm'.node := h.node_new.1
  have hm'n : n ≤ fm'.map := h.map_new.1
  have hL : s'.faces.map (fun f => f.2.2) = (s.faces.map fun f => f.2.2).set fi fm'.node := by
    rw [h.faces, map_content_modify]
  obtain ⟨j, hj, hjf, hfs⟩ := h.forms_set hnd.1
  refine ⟨?_, ?_, ?_⟩
  · -- the contents
    set g : ℕ → List ℕ := fun u => if u = fm'.node then A ++ s.below (n + 1) fm.node else s.below (n + 1) u with hg
    have hgo : ∀ u ∈ s.faces.map (fun f => f.2.2), g u = s.below (n + 1) u := by
      intro u hu
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
      have := hO.faces f hf
      simp only [hg, if_neg (show f.2.2 ≠ fm'.node by omega)]
    have h₁ : (s'.faces.map fun f => f.2.2).flatMap (s'.below (s'.exprs.length + 1)) =
        ((s.faces.map fun f => f.2.2).set fi fm'.node).flatMap g := by
      rw [hL]
      refine flatMap_congr_mem fun u hu => ?_
      rcases set_mem_cases hu with rfl | ⟨k, hk, -, e⟩
      · simp only [hg, if_pos rfl]; exact hAe
      · have hu' : u ∈ s.faces.map (fun f => f.2.2) := e ▸ List.getElem_mem _
        rw [hgo u hu']
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu'
        exact h.below_old hBk (hO.faces f hf)
    have hp := flatMap_set_perm g (s.faces.map fun f => f.2.2) (by simpa using hfi) fm'.node
    rw [hc, flatMap_congr_mem hgo] at hp
    have hgc : g fm.node = s.below (n + 1) fm.node := by simp only [hg, if_neg (show fm.node ≠ fm'.node by omega)]
    have hgc' : g fm'.node = A ++ s.below (n + 1) fm.node := by simp only [hg, if_pos rfl]
    rw [hgc, hgc'] at hp
    rw [h₁]
    refine nodup_of_perm_cancel hp hsep.1 hAn fun x hx y hy e => ?_
    obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
    have := hlt _ (hO.faces f hf) x hx
    have := hAge y hy
    omega
  · -- the maps
    have hM : s'.forms.map BVForm.map = (s.forms.map BVForm.map).set j fm'.map := by
      rw [hfs, List.map_set]
    set g : ℕ → List ℕ := fun u => if u = fm'.map then B ++ s.below (n + 1) fm.map else s.below (n + 1) u with hg
    have hgo : ∀ u ∈ s.forms.map BVForm.map, g u = s.below (n + 1) u := by
      intro u hu
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
      have := (hO.forms f hf).2
      simp only [hg, if_neg (show f.map ≠ fm'.map by omega)]
    have h₁ : (s'.forms.map BVForm.map).flatMap (s'.below (s'.exprs.length + 1)) =
        ((s.forms.map BVForm.map).set j fm'.map).flatMap g := by
      rw [hM]
      refine flatMap_congr_mem fun u hu => ?_
      rcases set_mem_cases hu with rfl | ⟨k, hk, -, e⟩
      · simp only [hg, if_pos rfl]; exact hBe
      · have hu' : u ∈ s.forms.map BVForm.map := e ▸ List.getElem_mem _
        rw [hgo u hu']
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu'
        exact h.below_old hBk (hO.forms f hf).2
    have hp := flatMap_set_perm g (s.forms.map BVForm.map) (by simpa using hj) fm'.map
    have hjm : (s.forms.map BVForm.map)[j]'(by simpa using hj) = fm.map := by simp [hjf]
    rw [hjm, flatMap_congr_mem hgo] at hp
    have hgc : g fm.map = s.below (n + 1) fm.map := by simp only [hg, if_neg (show fm.map ≠ fm'.map by omega)]
    have hgc' : g fm'.map = B ++ s.below (n + 1) fm.map := by simp only [hg, if_pos rfl]
    rw [hgc, hgc'] at hp
    rw [h₁]
    refine nodup_of_perm_cancel hp hsep.2.1 hBn fun x hx y hy e => ?_
    obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
    have := hlt _ (hO.forms f hf).2 x hx
    have := hBge y hy
    omega
  · -- across
    intro f' hf' g' hg' hne x hx hx'
    have hgcases : g' = fm' ∨ (g' ∈ s.forms ∧ g'.node ≠ fm.node) := by
      rw [h.forms] at hg'; exact mem_forms_replace hg'
    rcases h.content_cases hcf hf' with e | ⟨f₀, hf₀, e, hne₀⟩
    · rw [e, hAe] at hx
      rcases hgcases with rfl | ⟨hg, hgn⟩
      · exact hne e.symm
      · rw [h.below_old hBk (hO.forms g' hg).2] at hx'
        rcases List.mem_append.mp hx with hx | hx
        · have := hAge x hx; have := hlt _ (hO.forms g' hg).2 x hx'; omega
        · obtain ⟨f₁, hf₁, e₁⟩ := h.content_mem
          exact hsep.2.2 f₁ hf₁ g' hg (by rw [e₁]; exact hgn) x (e₁ ▸ hx) hx'
    · rw [← e, h.below_old hBk (hO.faces f₀ hf₀)] at hx
      rcases hgcases with rfl | ⟨hg, hgn⟩
      · rw [hBe] at hx'
        rcases List.mem_append.mp hx' with hx' | hx'
        · have := hBge x hx'; have := hlt _ (hO.faces f₀ hf₀) x hx; omega
        · exact hsep.2.2 f₀ hf₀ fm h.mem (Ne.symm hne₀) x hx hx'
      · rw [h.below_old hBk (hO.forms g' hg).2] at hx'
        exact hsep.2.2 f₀ hf₀ g' hg (by rw [e]; exact hne) x hx hx'

/-! ## The nodes below the new content and map -/

theorem below_getD {r : Record} {F i : ℕ} {e : ENode} (h : r.exprs[i]? = some e) :
    r.below (F + 1) i = i :: e.refs.flatMap (r.below F) := by
  rw [below_succ']
  congr 2
  rw [List.getD_eq_getElem?_getD, h]; rfl

/-- **Below the nodes of a rotation.** -/
theorem below_rot {s s' : Record} (hBk : s.ExprsBackward) {eR eL : ENode} {m cn k c : ℕ}
    (he : s'.exprs = s.exprs ++ [eR, eL, .rotMap s.exprs.length (s.exprs.length + 1) m k,
      .scalar c (s.exprs.length + 2), .rotate cn k])
    (heR : eR.refs = []) (heL : eL.refs = []) (hm : m < s.exprs.length) (hcn : cn < s.exprs.length) :
    s'.below (s'.exprs.length + 1) (s.exprs.length + 4) = [s.exprs.length + 4] ++ s.below (s.exprs.length + 1) cn ∧
      s'.below (s'.exprs.length + 1) (s.exprs.length + 3) =
        [s.exprs.length + 3, s.exprs.length + 2, s.exprs.length, s.exprs.length + 1] ++
          s.below (s.exprs.length + 1) m := by
  set n := s.exprs.length with hn
  have hl : s'.exprs.length + 1 = n + 6 := by rw [he]; simp [hn]
  have g : ∀ j (hj : j < 5), s'.exprs[n + j]? = [eR, eL, ENode.rotMap n (n + 1) m k, ENode.scalar c (n + 2),
      ENode.rotate cn k][j]? := by
    intro j hj; rw [he, List.getElem?_append_right (by omega)]; simp [hn]
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega)
  have g3 := g 3 (by omega); have g4 := g 4 (by omega)
  simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at g0 g1 g2 g3 g4
  have old : ∀ F u, u < n → n < F → s'.below F u = s.below (n + 1) u := by
    intro F u hu hF
    rw [below_append_eq he hBk F u hu, below_fuel_eq hBk u F (n + 1) (by omega) (by omega)]
  rw [hl]
  refine ⟨?_, ?_⟩
  · rw [show n + 6 = (n + 5) + 1 from rfl, below_getD g4]
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil, old (n + 5) cn hcn (by omega)]
    rfl
  · rw [show n + 6 = (n + 5) + 1 from rfl, below_getD g3]
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show n + 5 = (n + 4) + 1 from rfl, below_getD g2]
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show n + 4 = (n + 3) + 1 from rfl, below_getD (show s'.exprs[n]? = some eR from g0),
      below_getD (show s'.exprs[n + 1]? = some eL from g1), heR, heL, old (n + 4) m hm (by omega)]
    simp

/-- **Below the nodes of a cup.** -/
theorem below_cup {s s' : Record} (hBk : s.ExprsBackward) {P m cn pos : ℕ}
    (he : s'.exprs = s.exprs ++ [.placeCup P m pos, .placeCup P cn pos])
    (hm : m < s.exprs.length) (hcn : cn < s.exprs.length) :
    s'.below (s'.exprs.length + 1) (s.exprs.length + 1) = [s.exprs.length + 1] ++ s.below (s.exprs.length + 1) cn ∧
      s'.below (s'.exprs.length + 1) s.exprs.length = [s.exprs.length] ++ s.below (s.exprs.length + 1) m := by
  set n := s.exprs.length with hn
  have hl : s'.exprs.length + 1 = n + 3 := by rw [he]; simp [hn]
  have g0 : s'.exprs[n]? = some (.placeCup P m pos) := by
    rw [he, List.getElem?_append_right (by omega)]; simp [hn]
  have g1 : s'.exprs[n + 1]? = some (.placeCup P cn pos) := by
    rw [he, List.getElem?_append_right (by omega)]; simp [hn]
  have old : ∀ F u, u < n → n < F → s'.below F u = s.below (n + 1) u := by
    intro F u hu hF
    rw [below_append_eq he hBk F u hu, below_fuel_eq hBk u F (n + 1) (by omega) (by omega)]
  rw [hl]
  refine ⟨?_, ?_⟩
  · rw [show n + 3 = (n + 2) + 1 from rfl, below_getD g1]
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil, old (n + 2) cn hcn (by omega)]
    rfl
  · rw [show n + 3 = (n + 2) + 1 from rfl, below_getD g0]
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil, old (n + 2) m hm (by omega)]
    rfl

end Record.FaceSwap

end SymPlGH.Paper.Section14Record
