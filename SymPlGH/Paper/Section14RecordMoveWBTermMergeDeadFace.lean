module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeShapeState

/-!
# The unshaded bigon on records: one face with the dead root closed (Theorem 14.10)

When a face of the state reads the two sides `A`, `B` of a dead root strip next to each other, and the record reads
there the near and the far item of the dead root crossing, removing the two sides from the state and capping the map
of the face at them, and removing the two items from the record and closing its content at them, keeps the face of
the record matching the face of the state (`faceMatch_close`); a face that reads neither keeps matching
(`faceMatch_keep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

theorem closeOut_f_dead (dim : ℕ → ℕ) (i m : ℕ) (x : NVal) (p s : List ℕ) (hp : p.length = i) :
    (NVal.closeOut dim i m x).f (p ++ s) [] =
      sumOver dim ((x.tgt.drop i).take m) (fun u => x.f (p ++ u ++ u.reverse ++ s) []) := by
  simp only [NVal.closeOut]
  rw [List.take_left' hp, List.drop_left' hp]

theorem sumOver_dims_dead (dim : ℕ → ℕ) : ∀ (w w' : Word), w.map (fun a => dim a.1) = w'.map (fun a => dim a.1) →
    ∀ f : List ℕ → ℂ, sumOver dim w f = sumOver dim w' f
  | [], [], _, f => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: w, b :: w', h, f => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [sumOver]
    rw [h.1]
    exact Finset.sum_congr rfl fun i _ => sumOver_dims_dead dim w w' h.2 _

theorem rotate_filter_exists {α : Type} (l : List α) (t : ℕ) (p : α → Bool) :
    ∃ t', (l.rotate t).filter p = (l.filter p).rotate t' := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · rw [List.eq_nil_of_length_eq_zero h0]; exact ⟨0, rfl⟩
  · set k := t % l.length with hk
    have hrot : l.rotate t = l.drop k ++ l.take k := by
      rw [← List.rotate_mod, List.rotate_eq_drop_append_take (Nat.le_of_lt (Nat.mod_lt _ hpos))]
    refine ⟨((l.take k).filter p).length, ?_⟩
    have hsplit : l.filter p = (l.take k).filter p ++ (l.drop k).filter p := by
      rw [← List.filter_append, List.take_append_drop]
    rw [hrot, List.filter_append, hsplit, List.rotate_append_length_eq]

theorem forall₂_imp_mem_dead {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (∀ a ∈ l, ∀ b ∈ m, R a b → S a b) → List.Forall₂ S l m
  | [], [], _, _ => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons h hrest, hS =>
      List.Forall₂.cons (hS _ List.mem_cons_self _ List.mem_cons_self h)
        (forall₂_imp_mem_dead hrest fun a ha b hb => hS a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

theorem readingLegs_append_dead (ws : WordProgram) (nm : Naming) (l₁ l₂ : List RItem) :
    readingLegs ws nm (l₁ ++ l₂) = readingLegs ws nm l₁ ++ readingLegs ws nm l₂ := by
  simp [readingLegs]

theorem readingLegs_faceReading_filter {ws ws' : WordProgram} {nm : Naming} {κ : ℕ} {G : List ℕ}
    (f : List ℕ × List (List RItem) × ℕ)
    (hcorner : ∀ its ∈ f.2.1, readingLegs ws' nm (its.filter fun it => decide (it.key ≠ κ)) =
      (readingLegs ws nm its).filter fun n => !decide (n ∈ G)) :
    readingLegs ws' nm (Record.faceReading (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ κ)), f.2.2)) =
      (readingLegs ws nm (Record.faceReading f)).filter fun n => !decide (n ∈ G) := by
  unfold Record.faceReading
  simp only
  have : ∀ L : List (List RItem), (∀ its ∈ L, its ∈ f.2.1) →
      readingLegs ws' nm (L.map (List.filter fun it => decide (it.key ≠ κ))).reverse.flatten =
        (readingLegs ws nm L.reverse.flatten).filter fun n => !decide (n ∈ G) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons its L ih =>
        simp only [List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil, readingLegs_append_dead, List.filter_append]
        rw [ih fun x hx => hL x (List.mem_cons_of_mem _ hx), hcorner its (hL its List.mem_cons_self)]
  exact this f.2.1 fun _ h => h


section Face

variable {K : RecordKit} {r₁ r₂ : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
  {entry₁ entry₂ : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter}
  {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt} {R R' : List ℕ → ℂ}
  {rd rd' : List SymPlGH.Decision.Even.Open.Item} {κ : ℕ} {A B : List ℕ}

/-- The entries and the reading of a face without the two sides, from those with them. -/
theorem faceMatch_drop_shape (hf : FaceMatch K r₁ nm e entry₁ ltr f ds R rd)
    (hcorner : ∀ its ∈ f.2.1, readingLegs r₂.program nm (its.filter fun it => decide (it.key ≠ κ)) =
      (readingLegs r₁.program nm its).filter fun n => !decide (n ∈ A ++ B))
    (hent : ∀ y ∈ dartsOf e f.1, ∀ p, entry₂ y p = (entry₁ y p).filter (ghostKeep (A ++ B)))
    (hrd : rd' = rd.filter (ghostKeep (A ++ B))) (N : ℕ) :
    List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) => entry₂ ww.1 ww.2 = (readingLegs r₂.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1)))
      (f.2.1.map (List.filter fun it => decide (it.key ≠ κ))) ∧
    ∃ j t t', ds = (dartsOf e f.1).rotate j ∧
      rd = ((readingLegs r₁.program nm (Record.faceReading f)).map Sum.inl).rotate t ∧
      rd' = ((readingLegs r₂.program nm (Record.faceReading (f.1, f.2.1.map (List.filter fun it =>
        decide (it.key ≠ κ)), N))).map Sum.inl).rotate t' ∧
      ∀ l : List ℕ, Valid K.A.dim ((readingLegs r₁.program nm (Record.faceReading f)).map ltr) l →
        R (l.rotate t) = contentMap K r₁ f.2.2 l := by
  obtain ⟨hentries, j, t, hds, hrdt, hRt⟩ := hf
  refine ⟨?_, ?_⟩
  · rw [List.forall₂_map_right_iff]
    refine forall₂_imp_mem_dead hentries fun ww hww its hits h => ?_
    rw [hent ww.1 (List.of_mem_zip hww).1, h, map_inl_filter_ghostKeep, hcorner its hits]
  · obtain ⟨t', ht'⟩ := rotate_filter_exists ((readingLegs r₁.program nm (Record.faceReading f)).map Sum.inl) t
      (ghostKeep (A ++ B))
    refine ⟨j, t, t', hds, hrdt, ?_, hRt⟩
    have e₁ := readingLegs_faceReading_filter (ws := r₁.program) (ws' := r₂.program) (nm := nm) (κ := κ)
      (G := A ++ B) f hcorner
    have e₂ : readingLegs r₂.program nm (Record.faceReading (f.1, f.2.1.map (List.filter fun it =>
        decide (it.key ≠ κ)), N)) = readingLegs r₂.program nm (Record.faceReading (f.1, f.2.1.map
          (List.filter fun it => decide (it.key ≠ κ)), f.2.2)) := rfl
    rw [hrd, hrdt, ht', map_inl_filter_ghostKeep, e₂, e₁]

/-- **A face reading neither side keeps matching.** -/
theorem faceMatch_keep (hf : FaceMatch K r₁ nm e entry₁ ltr f ds R rd)
    (hcorner : ∀ its ∈ f.2.1, readingLegs r₂.program nm (its.filter fun it => decide (it.key ≠ κ)) =
      (readingLegs r₁.program nm its).filter fun n => !decide (n ∈ A ++ B))
    (hent : ∀ y ∈ dartsOf e f.1, ∀ p, entry₂ y p = (entry₁ y p).filter (ghostKeep (A ++ B)))
    (hrd : rd' = rd.filter (ghostKeep (A ++ B)))
    (hfree : ∀ n ∈ readingLegs r₁.program nm (Record.faceReading f), n ∉ A ++ B)
    (hnd : (readingLegs r₁.program nm (Record.faceReading f)).Nodup)
    (hR' : ∀ ℓ : ℕ → ℕ, R' ((itemLegs rd').map ℓ) = R ((itemLegs rd).map ℓ))
    (hval : ∀ l, contentMap K r₂ f.2.2 l = contentMap K r₁ f.2.2 l) :
    FaceMatch K r₂ nm e entry₂ ltr (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ κ)), f.2.2) ds R' rd' := by
  obtain ⟨hent', -⟩ := faceMatch_drop_shape hf hcorner hent hrd f.2.2
  obtain ⟨-, j, t, hds, hrdt, hRt⟩ := hf
  set RL := readingLegs r₁.program nm (Record.faceReading f) with hRL
  have e₁ := readingLegs_faceReading_filter (ws := r₁.program) (ws' := r₂.program) (nm := nm) (κ := κ)
    (G := A ++ B) f hcorner
  have hRL' : readingLegs r₂.program nm (Record.faceReading (f.1, f.2.1.map (List.filter fun it =>
      decide (it.key ≠ κ)), f.2.2)) = RL := by
    rw [e₁, List.filter_eq_self]
    intro n hn; simp [hfree n hn]
  have hrdeq : rd' = rd := by
    rw [hrd, List.filter_eq_self]
    intro x hx
    rw [hrdt] at hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ((List.mem_rotate).mp hx)
    simp [ghostKeep, hfree n hn]
  refine ⟨hent', j, t, hds, by rw [hRL', hrdeq, hrdt], fun l hl => ?_⟩
  rw [hRL'] at hl
  have hlen : l.length = RL.length := by have := hl.length_eq; simpa using this.symm
  -- `l` read through a labelling of the legs
  have hR'l : R' (l.rotate t) = R (l.rotate t) := by
    set ℓ := assign (fun _ => 0) RL l with hℓ
    have hm : RL.map ℓ = l := map_assign _ RL l hnd hlen
    have hrdl : (itemLegs rd).map ℓ = l.rotate t := by
      rw [hrdt, itemLegs_map_inl_rotate, List.map_rotate, hm]
    have h₁ := hR' ℓ
    rw [hrdeq, hrdl] at h₁
    exact h₁
  rw [hR'l, hval]
  exact hRt l hl

/-- **The face of the dead root, closed**: the face reading the two sides `A`, `B` of the dead root strip between `U`
and `V`, without them and capped at them, matches the face of the record without the two items of the root crossing,
with its content closed there. -/
theorem faceMatch_close (hf : FaceMatch K r₁ nm e entry₁ ltr f ds R rd)
    (hcorner : ∀ its ∈ f.2.1, readingLegs r₂.program nm (its.filter fun it => decide (it.key ≠ κ)) =
      (readingLegs r₁.program nm its).filter fun n => !decide (n ∈ A ++ B))
    (hent : ∀ y ∈ dartsOf e f.1, ∀ p, entry₂ y p = (entry₁ y p).filter (ghostKeep (A ++ B)))
    (hrd : rd' = rd.filter (ghostKeep (A ++ B)))
    {U V : List RItem} {near far : RItem} (hread : Record.faceReading f = U ++ near :: far :: V)
    (hnear : readingLegs r₁.program nm [near] = A) (hfar : readingLegs r₁.program nm [far] = B)
    (hnd : (readingLegs r₁.program nm (Record.faceReading f)).Nodup)
    {Y : Word} (hA : A.map ltr = Y) (hB : B.map ltr = WordNode.dualWord Y)
    (hR' : ∀ ℓ : ℕ → ℕ, R' ((itemLegs rd').map ℓ) = sumVars (fun n => K.A.dim (ltr n).1) (A ++ B)
      (fun ℓ' => (if B.map ℓ' = (A.map ℓ').reverse then 1 else 0) * R ((itemLegs rd).map ℓ')) ℓ)
    {N : ℕ} (hval : nodeValue K r₂ N =
      NVal.closeOut K.A.dim (readingLegs r₁.program nm U).length Y.length (nodeValue K r₁ f.2.2))
    (hseg : ((((nodeValue K r₁ f.2.2).tgt.drop (readingLegs r₁.program nm U).length).take Y.length).map
      fun a => K.A.dim a.1) = Y.map fun a => K.A.dim a.1) :
    FaceMatch K r₂ nm e entry₂ ltr (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ κ)), N) ds R' rd' := by
  obtain ⟨hent', j, t, t', hds, hrdt, hrdt', hRt⟩ := faceMatch_drop_shape hf hcorner hent hrd N
  set LU := readingLegs r₁.program nm U with hLU
  set LV := readingLegs r₁.program nm V with hLV
  set RL := readingLegs r₁.program nm (Record.faceReading f) with hRL
  have hRLs : RL = LU ++ A ++ B ++ LV := by
    rw [hRL, hread, readingLegs_append_dead, show near :: far :: V = [near] ++ [far] ++ V from rfl,
      readingLegs_append_dead, readingLegs_append_dead, hnear, hfar]
    simp only [List.append_assoc]
    rfl
  have hnd' : (LU ++ A ++ B ++ LV).Nodup := hRLs ▸ hnd
  have hAB : (A ++ B).Nodup := hnd'.sublist (by
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc A]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
  have hU : ∀ n ∈ LU, n ∉ A ++ B := by
    intro n hn hm
    have := hnd'; rw [List.append_assoc, List.append_assoc, List.nodup_append] at this
    exact this.2.2 n hn n (by simp only [List.mem_append] at hm ⊢; tauto) rfl
  have hV : ∀ n ∈ LV, n ∉ A ++ B := by
    intro n hn hm
    have := hnd'; rw [List.nodup_append] at this
    exact this.2.2 n (by simp only [List.mem_append] at hm ⊢; tauto) n hn rfl
  have e₁ := readingLegs_faceReading_filter (ws := r₁.program) (ws' := r₂.program) (nm := nm) (κ := κ)
    (G := A ++ B) f hcorner
  have hRL' : readingLegs r₂.program nm (Record.faceReading (f.1, f.2.1.map (List.filter fun it =>
      decide (it.key ≠ κ)), N)) = LU ++ LV := by
    show readingLegs r₂.program nm (Record.faceReading (f.1, f.2.1.map (List.filter fun it =>
      decide (it.key ≠ κ)), f.2.2)) = _
    have fU : LU.filter (fun n => !decide (n ∈ A ++ B)) = LU :=
      List.filter_eq_self.mpr fun n hn => by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hU n hn
    have fV : LV.filter (fun n => !decide (n ∈ A ++ B)) = LV :=
      List.filter_eq_self.mpr fun n hn => by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hV n hn
    have fA : A.filter (fun n => !decide (n ∈ A ++ B)) = [] :=
      List.filter_eq_nil_iff.mpr fun n hn => by simp [hn]
    have fB : B.filter (fun n => !decide (n ∈ A ++ B)) = [] :=
      List.filter_eq_nil_iff.mpr fun n hn => by simp [hn]
    rw [e₁, ← hRL, hRLs, List.filter_append, List.filter_append, List.filter_append, fU, fV, fA, fB]
    simp
  refine ⟨hent', j, t', hds, hrdt', fun l hl => ?_⟩
  rw [hRL'] at hl hrdt'
  have hlen : l.length = (LU ++ LV).length := by have := hl.length_eq; simpa using this.symm
  have hUVnd : (LU ++ LV).Nodup := hnd'.sublist (by
    rw [List.append_assoc, List.append_assoc]
    exact ((List.sublist_append_right (A ++ B) LV).trans (by simp)).append_left LU)
  set ℓ := assign (fun _ => 0) (LU ++ LV) l with hℓ
  have hm : (LU ++ LV).map ℓ = l := map_assign _ _ l hUVnd hlen
  have hvalid : ∀ n ∈ LU ++ LV, ℓ n < K.A.dim (ltr n).1 := by
    rw [← valid_map_iff K.A.dim ltr ℓ, hm]; exact hl
  -- the state side
  have h₁ : R' (l.rotate t') = sumVars (fun n => K.A.dim (ltr n).1) (A ++ B)
      (fun ℓ' => (if B.map ℓ' = (A.map ℓ').reverse then 1 else 0) * contentMap K r₁ f.2.2 ((LU ++ A ++ B ++ LV).map ℓ')) ℓ := by
    have hrdl : (itemLegs rd').map ℓ = l.rotate t' := by
      rw [hrdt', itemLegs_map_inl_rotate, List.map_rotate, hm]
    rw [← hrdl, hR' ℓ]
    refine sumVars_congr_on _ _ _ _ ℓ fun ℓ' hv => ?_
    congr 1
    have hrdl' : (itemLegs rd).map ℓ' = (RL.map ℓ').rotate t := by
      rw [hrdt, itemLegs_map_inl_rotate, List.map_rotate]
    rw [hrdl', hRt _ ((valid_map_iff K.A.dim ltr ℓ' RL).mpr fun n hn => ?_), hRLs]
    by_cases hG : n ∈ A ++ B
    · exact hv.1 n hG
    · rw [hv.2 n hG]
      refine hvalid n ?_
      rw [hRLs] at hn
      simp only [List.mem_append] at hn hG ⊢
      tauto
  -- the record side
  have h₂ : contentMap K r₂ N l = sumOver K.A.dim Y
      (fun u => contentMap K r₁ f.2.2 (LU.map ℓ ++ u ++ u.reverse ++ LV.map ℓ)) := by
    unfold contentMap
    rw [hval, ← hm, List.map_append, closeOut_f_dead K.A.dim _ _ _ _ _ (by simp)]
    exact sumOver_dims_dead K.A.dim _ _ hseg _
  rw [h₁, h₂]
  exact sumVars_cap K.A.dim ltr hAB hA hB hU hV (fun l => contentMap K r₁ f.2.2 l) ℓ

theorem rotate_eq_of_mod {α : Type} (l : List α) {a b : ℕ} (h : a % l.length = b % l.length) : l.rotate a = l.rotate b := by
  rw [← List.rotate_mod l a, ← List.rotate_mod l b, h]

/-- **A face read from another place**: rotating the reading by `k` and the map back keeps the match. -/
theorem faceMatch_rotate_read (h : FaceMatch K r₁ nm e entry₁ ltr f ds R rd) {k : ℕ} (hk : k ≤ rd.length) :
    FaceMatch K r₁ nm e entry₁ ltr f ds (SymPlGH.Paper.Section14OpenUnmarked.rotMap R k 0) (rd.rotate k) := by
  obtain ⟨hent, j, t, hds, hrd, hR⟩ := h
  refine ⟨hent, j, t + k, hds, by rw [hrd, List.rotate_rotate], fun l hl => ?_⟩
  have hlen : l.length = rd.length := by
    have := hl.length_eq; rw [hrd]; simpa using this.symm
  unfold SymPlGH.Paper.Section14OpenUnmarked.rotMap
  rw [List.rotate_zero, List.length_rotate, List.rotate_rotate, hlen]
  rw [rotate_eq_of_mod l (b := t) (by rw [hlen, show t + k + (rd.length - k) = t + rd.length by omega,
    Nat.add_mod_right])]
  exact hR l hl

/-- **A face read from its start**: when the match reads the face from the place `k`, the face read from its start
matches with the map rotated by `k`. -/
theorem faceMatch_unrotate_read {k : ℕ} (h : FaceMatch K r₁ nm e entry₁ ltr f ds R (rd.rotate k))
    (hk : k ≤ rd.length) :
    FaceMatch K r₁ nm e entry₁ ltr f ds (SymPlGH.Paper.Section14OpenUnmarked.rotMap R 0 k) rd := by
  obtain ⟨hent, j, t, hds, hrd, hR⟩ := h
  have hrd' : rd = ((readingLegs r₁.program nm (Record.faceReading f)).map Sum.inl).rotate (t + (rd.length - k)) := by
    rw [← List.rotate_rotate, ← hrd, List.rotate_rotate, show k + (rd.length - k) = rd.length by omega,
      List.rotate_length]
  refine ⟨hent, j, t + (rd.length - k), hds, hrd', fun l hl => ?_⟩
  have hlen : l.length = rd.length := by
    have := hl.length_eq; rw [hrd']; simpa using this.symm
  unfold SymPlGH.Paper.Section14OpenUnmarked.rotMap
  rw [List.length_rotate, List.rotate_rotate, List.rotate_rotate, hlen]
  rw [rotate_eq_of_mod l (b := t) (by
    rw [hlen, show t + (rd.length - k) + (rd.length - 0 + k) = t + rd.length + rd.length by omega,
      Nat.add_mod_right, Nat.add_mod_right])]
  exact hR l hl

end Face

end SymPlGH.Paper.Section14Record
