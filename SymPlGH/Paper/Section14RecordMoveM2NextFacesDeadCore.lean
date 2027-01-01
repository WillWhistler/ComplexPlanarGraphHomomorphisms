module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesDeadEntries

/-!
# Capping a map at a block of two lists of legs (proof of Lemma 14.23)

A map `G` on a reading `U F₁ F₂ V` that, at every valid labelling, is a content `c` on the list `P F₁ F₂ S`, capped
at the block `F₁ F₂` (the first sides carrying the word `Y`, the second its dual), is at every labelling of `U V` the
sum over the assignments `a` of `Y` of `c` at `P a a^rev S` (`ghostCap_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

theorem valid_of_forall_lt {dim : ℕ → ℕ} {ltr : ℕ → Letter} {N : List ℕ} {ℓ : ℕ → ℕ}
    (h : ∀ n ∈ N, ℓ n < dim (ltr n).1) : Valid dim (N.map ltr) (N.map ℓ) := by
  induction N with
  | nil => exact List.Forall₂.nil
  | cons n N ih =>
    exact List.Forall₂.cons (h n List.mem_cons_self) (ih fun m hm => h m (List.mem_cons_of_mem _ hm))

theorem forall_lt_of_valid {dim : ℕ → ℕ} {ltr : ℕ → Letter} {N : List ℕ} {l : List ℕ}
    (h : Valid dim (N.map ltr) l) (ℓ : ℕ → ℕ) (hl : N.map ℓ = l) : ∀ n ∈ N, ℓ n < dim (ltr n).1 := by
  subst hl
  induction N with
  | nil => intro n hn; exact absurd hn List.not_mem_nil
  | cons m N ih =>
    intro n hn
    cases h with
    | cons h₁ h₂ =>
      rcases List.mem_cons.mp hn with rfl | hn
      · exact h₁
      · exact ih h₂ n hn

/-- **A map capped at a block of two lists of legs**, against a content on another list holding the block. -/
theorem ghostCap_block (dim : ℕ → ℕ) (ltr : ℕ → Letter) {Y : Word} {F₁ F₂ U V P S : List ℕ}
    (hnd : (F₁ ++ F₂).Nodup) (hF₁ : F₁.map ltr = Y) (hF₂ : F₂.map ltr = SymPlGH.NativeOwner.WordNode.dualWord Y)
    (hne : F₁ ≠ []) (hU : ∀ n ∈ U, n ∉ F₁ ++ F₂) (hV : ∀ n ∈ V, n ∉ F₁ ++ F₂) (hP : ∀ n ∈ P, n ∉ F₁ ++ F₂)
    (hS : ∀ n ∈ S, n ∉ F₁ ++ F₂) {G c : List ℕ → ℂ}
    (hG : ∀ ℓ' : ℕ → ℕ, (∀ n ∈ P ++ F₁ ++ F₂ ++ S, ℓ' n < dim (ltr n).1) →
      G ((U ++ F₁ ++ F₂ ++ V).map ℓ') = c ((P ++ F₁ ++ F₂ ++ S).map ℓ'))
    (ℓ : ℕ → ℕ) (hℓ : ∀ n ∈ P ++ S, ℓ n < dim (ltr n).1) :
    ghostCap dim Y (F₁ ++ F₂) (U ++ F₁ ++ F₂ ++ V) G ((U ++ V).map ℓ) =
      sumOver dim Y (fun a => c (P.map ℓ ++ a ++ a.reverse ++ S.map ℓ)) := by
  obtain ⟨x, rest, hxr⟩ := List.exists_cons_of_ne_nil hne
  have hx : x ∈ F₁ ++ F₂ := by rw [hxr]; simp
  have hL : U ++ F₁ ++ F₂ ++ V = U ++ x :: (rest ++ F₂) ++ V := by rw [hxr]; simp
  have hx₁ : x ∈ F₁ := by rw [hxr]; exact List.mem_cons_self
  have hany : (F₁ ++ F₂).any (fun n => decide (n ∈ U ++ F₁ ++ F₂ ++ V)) = true :=
    List.any_eq_true.mpr ⟨x, hx, by simp [hx₁]⟩
  have hidx : (U ++ F₁ ++ F₂ ++ V).findIdx (fun n => decide (n ∈ F₁ ++ F₂)) = U.length := by
    rw [hL]; exact findIdx_block hU hx _
  unfold ghostCap
  rw [if_pos hany, hidx]
  simp only [List.map_append, List.take_left' (List.length_map _), List.drop_left' (List.length_map _)]
  have hlen₂ : F₂.length = F₁.length := by
    have h1 := congrArg List.length hF₁
    have h2 := congrArg List.length hF₂
    simp only [List.length_map, SymPlGH.Paper.Section14Record.length_dualWord'] at h1 h2
    omega
  refine sumOver_congr' dim Y fun a ha => ?_
  have hla : a.length = F₁.length := by rw [← ha.length_eq, ← hF₁, List.length_map]
  set ℓa := assign ℓ (F₁ ++ F₂) (a ++ a.reverse) with hℓa
  have hmap : (F₁ ++ F₂).map ℓa = a ++ a.reverse := map_assign ℓ _ _ hnd (by simp [hla, hlen₂])
  have hsplit := hmap
  rw [List.map_append] at hsplit
  obtain ⟨e₁, e₂⟩ := List.append_inj hsplit (by simp [hla])
  have hoff : ∀ X : List ℕ, (∀ n ∈ X, n ∉ F₁ ++ F₂) → X.map ℓa = X.map ℓ := fun X hX =>
    List.map_congr_left fun n hn => assign_of_not_mem ℓ _ _ (hX n hn)
  have hval : ∀ n ∈ P ++ F₁ ++ F₂ ++ S, ℓa n < dim (ltr n).1 := by
    intro n hn
    simp only [List.mem_append] at hn
    rcases hn with ((hn | hn) | hn) | hn
    · show assign ℓ (F₁ ++ F₂) (a ++ a.reverse) n < _
      rw [assign_of_not_mem ℓ _ _ (hP n hn)]; exact hℓ n (List.mem_append_left _ hn)
    · have hv : Valid dim (F₁.map ltr) (F₁.map ℓa) := by rw [hF₁, e₁]; exact ha
      exact forall_lt_of_valid hv ℓa rfl n hn
    · have hv : Valid dim (F₂.map ltr) (F₂.map ℓa) := by rw [hF₂, e₂]; exact valid_dualWord_reverse ha
      exact forall_lt_of_valid hv ℓa rfl n hn
    · show assign ℓ (F₁ ++ F₂) (a ++ a.reverse) n < _
      rw [assign_of_not_mem ℓ _ _ (hS n hn)]; exact hℓ n (List.mem_append_right _ hn)
  have h := hG ℓa hval
  simp only [List.map_append, e₁, e₂, hoff U hU, hoff V hV, hoff P hP, hoff S hS] at h
  simpa only [List.append_assoc] using h


/-- **The reading of a face from the legs of the entries of its darts.** -/
theorem Deco.reading_of_legs {E : Type} (dc : Deco E) {L : List E} {Ls : List (List ℕ)}
    (h : List.Forall₂ (fun (ww : E × E) (l : List ℕ) => dc.entry ww.1 ww.2 = l.map Sum.inl)
      (L.zip (L.rotate (L.length - 1))) Ls) :
    dc.reading L = (Ls.reverse.flatten).map Sum.inl := by
  rw [Deco.reading_eq_entries, forall₂_map_eq h, List.map_flatten, List.map_reverse]

/-- A flattened list rotated by whole members is the flattened list rotated. -/
theorem flatten_rotate_exists {α : Type} (Ls : List (List α)) (j : ℕ) :
    ∃ t, (Ls.rotate j).flatten = Ls.flatten.rotate t := by
  rw [List.rotate_eq_drop_append_take_mod]
  refine ⟨(Ls.take (j % Ls.length)).flatten.length, ?_⟩
  rw [List.flatten_append]
  calc (Ls.drop (j % Ls.length)).flatten ++ (Ls.take (j % Ls.length)).flatten
      = ((Ls.take (j % Ls.length)).flatten ++ (Ls.drop (j % Ls.length)).flatten).rotate
          (Ls.take (j % Ls.length)).flatten.length := (List.rotate_append_length_eq _ _).symm
    _ = Ls.flatten.rotate (Ls.take (j % Ls.length)).flatten.length := by
        rw [← List.flatten_append, List.take_append_drop]

/-- **Entries along a cycle, read from another dart.** -/
theorem forall₂_entries_rotate {E β : Type} {φ : Equiv.Perm E} {L : List E} (hL : IsCycleList φ L)
    {P : E × E → β → Prop} {Ls : List β} (h : List.Forall₂ P (L.zip (L.rotate (L.length - 1))) Ls) (j : ℕ) :
    List.Forall₂ P ((L.rotate j).zip ((L.rotate j).rotate ((L.rotate j).length - 1))) (Ls.rotate j) := by
  have hL' : IsCycleList φ (L.rotate j) := hL.rotate j
  obtain ⟨hlen, hall⟩ := (forall₂_entries_iff hL P Ls).mp h
  refine (forall₂_entries_iff hL' P _).mpr ⟨by simp [hlen], fun k hk hk' => ?_⟩
  have hpos : 0 < L.length := by simp at hk; omega
  have e₁ : (L.rotate j)[k] = L[(k + j) % L.length]'(Nat.mod_lt _ hpos) := by
    rw [List.getElem_rotate]
  have e₂ : (Ls.rotate j)[k] = Ls[(k + j) % Ls.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.getElem_rotate]
  rw [e₁, e₂]
  have := hall ((k + j) % L.length) (Nat.mod_lt _ hpos) (by rw [hlen]; exact Nat.mod_lt _ hpos)
  simp only [hlen] at this ⊢
  exact this

/-- **A block without repetition splits a list at one place.** -/
theorem append_block_unique {X Y Z X' Z' : List ℕ} (hnd : (X ++ Y ++ Z).Nodup) (hne : Y ≠ [])
    (h : X ++ Y ++ Z = X' ++ Y ++ Z') : X = X' ∧ Z = Z' := by
  obtain ⟨b, Y', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hb : b ∉ X := fun hbX => by
    have := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 b hbX b List.mem_cons_self
    exact this rfl
  have hnd' := hnd
  rw [h] at hnd'
  have hb' : b ∉ X' := fun hbX => by
    have := (List.nodup_append.mp (List.nodup_append.mp hnd').1).2.2 b hbX b List.mem_cons_self
    exact this rfl
  have i₁ : (X ++ (b :: Y') ++ Z).idxOf b = X.length := by
    rw [List.append_assoc, List.idxOf_append_of_notMem hb]; simp
  have i₂ : (X' ++ (b :: Y') ++ Z').idxOf b = X'.length := by
    rw [List.append_assoc, List.idxOf_append_of_notMem hb']; simp
  have hlen : X.length = X'.length := by rw [← i₁, ← i₂, h]
  obtain ⟨hX, hr⟩ := List.append_inj (by simpa only [List.append_assoc] using h) hlen
  exact ⟨hX, List.append_cancel_left hr⟩

end SymPlGH.Paper.Section14Record
