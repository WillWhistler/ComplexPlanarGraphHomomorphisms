module

public import SymPlGH.Paper.Section14RecordMoveWBClearWrapFix

/-!
# The diagram of a record after a change of listing, and after appended nodes (proof of Theorem 14.10, `Clearing`)

The match of a face of the state with a face of the record survives listing the record's face from another dart when
the new content agrees with the rotated old one at the index lists as long as its reading (`FaceMatch.rotate_valid`).
So the relisted record describes the same state with the same enumeration (`relistPlain_denotesE`); appending nodes
to the program or to the expressions, the readings, trees and faces kept, does too (`denotesE_of_grow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The match of a face kept by listing it from another dart**, the contents compared at index lists as long as
the reading. -/
theorem FaceMatch.rotate_valid {K : RecordKit} {r r' : Record} {nm nm' : Naming} {Dt : Type} {m : ℕ}
    {e : Dt ≃ Fin m} {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter}
    {f f' : List ℕ × List (List RItem) × ℕ} {ds : List Dt} {R : List ℕ → ℂ} {reading : List SymPlGH.Decision.Even.Open.Item}
    (h : FaceMatch K r nm e entry ltr f ds R reading) (k : ℕ) (hk : k ≤ f.1.length)
    (hlen : f.2.1.length = f.1.length) (hin : ∀ i ∈ f.1, i < m)
    (hf1 : f'.1 = f.1.rotate k) (hf2 : f'.2.1 = f.2.1.rotate k)
    (hitems : ∀ its ∈ f.2.1, readingLegs r'.program nm' its = readingLegs r.program nm its)
    (hval : ∀ l, l.length = (readingLegs r.program nm (Record.faceReading f)).length →
      contentMap K r' f'.2.2 l = contentMap K r f.2.2
      (l.rotate (l.length - (readingLegs r.program nm ((f.2.1.drop k).reverse.flatten)).length))) :
    FaceMatch K r' nm' e entry ltr f' ds R reading := by
  obtain ⟨hent, j, t, hj, hrd, hR⟩ := h
  set D := dartsOf e f.1 with hD
  have hDl : D.length = f.1.length := length_dartsOf e f.1 hin
  have hD' : dartsOf e f'.1 = D.rotate k := by rw [hf1, dartsOf_rotate e f.1 hin]
  have hk2 : k ≤ f.2.1.length := by omega
  obtain ⟨e₁, e₂⟩ := reverse_rotate_split f.2.1 k hk2
  set la := readingLegs r.program nm ((f.2.1.drop k).reverse.flatten)
  set lb := readingLegs r.program nm ((f.2.1.take k).reverse.flatten)
  have hmapL : ∀ X : List (List RItem), (∀ its ∈ X, its ∈ f.2.1) →
      readingLegs r'.program nm' X.flatten = readingLegs r.program nm X.flatten := by
    intro X hX
    rw [readingLegs_flatten, readingLegs_flatten]
    congr 1
    exact List.map_congr_left fun its hits => hitems its (hX its hits)
  have hL : readingLegs r.program nm (Record.faceReading f) = la ++ lb := by
    simp only [Record.faceReading, e₂, List.flatten_append, la, lb, readingLegs, List.flatMap_append]
  have hL' : readingLegs r'.program nm' (Record.faceReading f') = lb ++ la := by
    simp only [Record.faceReading, hf2]
    rw [hmapL _ (fun its hits => List.mem_rotate.mp (List.mem_reverse.mp hits)), e₁]
    simp only [List.flatten_append, la, lb, readingLegs, List.flatMap_append]
  refine ⟨?_, j + (D.length - k), lb.length + t, ?_, ?_, ?_⟩
  · rw [hD', hf2]
    have hrot : (D.rotate k).rotate ((D.rotate k).length - 1) = (D.rotate (D.length - 1)).rotate k := by
      rw [List.length_rotate, List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
    rw [hrot, zip_rotate (by simp)]
    have := forall₂_rotate hent k
    rw [List.forall₂_iff_zip] at this ⊢
    refine ⟨this.1, fun {a b} hab => ?_⟩
    rw [this.2 hab]
    have hb : b ∈ f.2.1 := List.mem_rotate.mp (List.of_mem_zip hab).2
    rw [hitems b hb]
  · rw [hD', hj, ← rotate_add_eq, show k + (j + (D.length - k)) = j + D.length by omega]
    rcases Nat.eq_zero_or_pos D.length with h0 | hpos
    · rw [List.length_eq_zero_iff.mp h0]; simp
    · rw [← List.rotate_mod D (j + D.length), Nat.add_mod_right, List.rotate_mod]
  · rw [hrd, hL, hL', rotate_add_eq, List.map_append, List.map_append,
      show lb.length = (lb.map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item)).length by simp, List.rotate_append_length_eq]
  · intro l hl
    rw [hL', List.map_append] at hl
    have hll : l.length = lb.length + la.length := by
      have := (List.Forall₂.length_eq hl).symm; simpa using this
    have hv := forall₂_rotate hl lb.length
    rw [show lb.length = (lb.map ltr).length by simp, List.rotate_append_length_eq] at hv
    rw [rotate_add_eq, hR _ (by rw [hL, List.map_append]; simp only [List.length_map] at hv; exact hv),
      hval l (by rw [hL, List.length_append]; omega)]
    congr 2
    omega


theorem readingLegs_length_wb (ws : WordProgram) (nm : Naming) :
    ∀ l : List RItem, (readingLegs ws nm l).length = (l.map fun it => (ws.word it.node).length).sum
  | [] => rfl
  | it :: l => by
    simp only [readingLegs, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at *
    rw [← readingLegs, readingLegs_length_wb ws nm l, RItem.legs, length_names]

theorem forall₂_imp_mem_wb {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ x ∈ l, ∀ y, R x y → S x y) → List.Forall₂ S l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hRS => .cons (hRS _ List.mem_cons_self _ h)
      (forall₂_imp_mem_wb t fun x hx => hRS x (List.mem_cons_of_mem _ hx))

/-- One entry of a related list replaced by an entry related to the same partner. -/
theorem forall₂_set_wb {α β : Type} {R S : α → β → Prop} {a b : α} :
    ∀ {l : List α} {l' : List β} (i : ℕ), List.Forall₂ R l l' → (∀ x ∈ l, ∀ y, R x y → S x y) →
      (∀ y, R b y → S a y) → l[i]? = some b → List.Forall₂ S (l.set i a) l'
  | _, _, _, .nil, _, _, hb => by simp at hb
  | x :: l, y :: l', 0, .cons h t, hRS, hab, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    exact .cons (hab _ h) (forall₂_imp_mem_wb t fun x hx => hRS x (List.mem_cons_of_mem _ hx))
  | x :: l, y :: l', i + 1, .cons h t, hRS, hab, hb => by
    simp only [List.getElem?_cons_succ] at hb
    exact .cons (hRS _ List.mem_cons_self _ h)
      (forall₂_set_wb i t (fun x hx => hRS x (List.mem_cons_of_mem _ hx)) hab hb)

/-- A face whose content keeps its value matches as before when nodes are appended to the program and the
expressions. -/
theorem FaceMatch.of_content {K : RecordKit} {r r' : Record} {nm : Naming} {Dt : Type} {m : ℕ}
    {e : Dt ≃ Fin m} {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter}
    {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt} {R : List ℕ → ℂ} {reading : List SymPlGH.Decision.Even.Open.Item}
    (h : FaceMatch K r nm e entry ltr f ds R reading)
    (hp : r'.program = r.program)
    (hc : contentMap K r' f.2.2 = contentMap K r f.2.2) : FaceMatch K r' nm e entry ltr f ds R reading := by
  unfold FaceMatch at h ⊢
  rw [hp, hc]
  exact h

section Relist

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {r : Record} {fi j : ℕ}
  {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The relisted record describes the same state with the same enumeration.** -/
theorem relistPlain_denotesE (hS : StageInv K letters r) (hK : K.DetachedLocal) (hfi : fi < r.faces.length)
    (hj : j ≤ (r.faceGet fi).2.1.length) {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hD : DenotesE Kt K r nm e st) : DenotesE Kt K (r.relistPlain fi j) nm e st := by
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, hv, hfr, ⟨outer, inner, hfaces, ho, ws, hwp, hwf⟩⟩, hlet, hro, hlg, hcor⟩ := hD
  have hmem := faceGet_mem hfi
  obtain ⟨-, hin, hlen⟩ := hS.facesNodup
  have hcont : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := relist_contents_lt hS
  -- the faces other than the relisted one keep their match
  have hkeep : ∀ f ∈ r.faces, ∀ {ds : List Dt} {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item},
      FaceMatch K r nm e st.frame.dc.entry st.ltr f ds R rd →
      FaceMatch K (r.relistPlain fi j) nm e st.frame.dc.entry st.ltr f ds R rd := by
    intro f hf ds R rd h
    exact FaceMatch.of_content h rfl (funext fun l => by
      simp only [contentMap, relist_old_value hS hK (hcont f hf)])
  -- the relisted face
  have hnew : ∀ {ds : List Dt} {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item},
      FaceMatch K r nm e st.frame.dc.entry st.ltr (r.faceGet fi) ds R rd →
      FaceMatch K (r.relistPlain fi j) nm e st.frame.dc.entry st.ltr (r.relistFace fi j r.exprs.length) ds R rd := by
    intro ds R rd h
    refine FaceMatch.rotate_valid h j (by rw [← hlen _ hmem]; exact hj) (hlen _ hmem) (hin _ hmem) rfl rfl
      (fun _ _ => rfl) fun l hl => ?_
    have htc := (relist_tgts hS hfi hj).1
    have hlt : (nodeValue K r (r.faceGet fi).2.2).tgt.length = l.length := by
      rw [hl, readingLegs_length_wb, htc, List.length_append, relist_length_flatMap_itemWord,
        relist_length_flatMap_itemWord, relist_reading hj, List.map_append, List.sum_append]
    show (nodeValue K (r.relistPlain fi j) r.exprs.length).f l [] = (nodeValue K r (r.faceGet fi).2.2).f _ []
    rw [relist_new_value_gen, rotateOut_f _ _ _ _ hlt]
    congr 3
    rw [show ((r.faceGet fi).2.1.drop j).reverse.flatten = r.relistFront fi j from rfl, readingLegs_length_wb,
      Record.relistLetters, relist_length_flatMap_itemWord]
  refine ⟨hdim, ⟨hL, hR, hSh, hC, hN, hv, hfr, ?_⟩, hlet, hro, hlg, hcor⟩
  have hmem0 : outer ∈ r.faces := by rw [hfaces]; exact List.mem_cons_self
  rcases Nat.eq_zero_or_pos fi with h0 | hpos
  · subst h0
    have hget : r.faceGet 0 = outer := by rw [faceGet_eq hfi]; simp [hfaces]
    obtain ⟨ds₀, hp, hfo⟩ := ho
    refine ⟨r.relistFace 0 j r.exprs.length, inner, by rw [relistPlain_faces, hfaces]; rfl,
      ⟨ds₀, hp, hnew (by rw [hget]; exact hfo)⟩, ws, hwp, ?_⟩
    exact forall₂_imp_mem_wb hwf fun x hx _ h => hkeep _ (by rw [hfaces]; exact List.mem_cons_of_mem _ hx) h
  · obtain ⟨i, rfl⟩ : ∃ i, fi = i + 1 := ⟨fi - 1, by omega⟩
    have hget : inner[i]? = some (r.faceGet (i + 1)) := by
      rw [faceGet_eq hfi]; simp [hfaces]
    obtain ⟨ds₀, hp, hfo⟩ := ho
    refine ⟨outer, inner.set i (r.relistFace (i + 1) j r.exprs.length), by rw [relistPlain_faces, hfaces]; rfl,
      ⟨ds₀, hp, hkeep _ hmem0 hfo⟩, ws, hwp, ?_⟩
    exact forall₂_set_wb i hwf (fun x hx _ h => hkeep _ (by rw [hfaces]; exact List.mem_cons_of_mem _ hx) h)
      (fun _ h => hnew h) hget

end Relist

end SymPlGH.Paper.Section14Record
