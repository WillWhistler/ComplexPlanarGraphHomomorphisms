module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripTree

/-!
# The strips of an enlarged tree read the words of the cups of the tree (Section 14.10, Lemma 14.47;
Lemma 14.37)

The ports of the cups of an expression in the order of the leaves (`cupQs`) and the targets of its tables of a class in
the order of the leaves (`stripTs`) are read off its leaves (`cupQs_eq`, `stripTs_eq`) at the same places as their
offsets (`cupQs_of_cupOffs`, `stripTs_of_stripOffs`). A tree and an enlarged tree **read matching words**
(`StripW`) when the tree has twice as many cups as the enlarged tree has strips and the cup `2n + 1` reads, on a port
of the program, the word `Y` of the target of the strip `n`. The relation holds between a crossing node and an
enlarged strip around matched trees (`stripW_strip`) and passes through the forests of the products
(`stripW_forest`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Lists

variable {n : ℕ} {S : CouponSignature n}

/-- **The ports of the cups of an expression**, in the order of the leaves. -/
def cupQs : CExpr S → List (ℕ × Bool)
  | .comp f g => cupQs f ++ cupQs g
  | .tensor f g => cupQs f ++ cupQs g
  | .cup q => [q]
  | _ => []

/-- **The targets of the tables of an expression with a label of the class `stripL`**, in the order of the leaves. -/
def stripTs (stripL : ℕ → Bool) : CExpr S → List (ℕ × Bool)
  | .comp f g => stripTs stripL f ++ stripTs stripL g
  | .tensor f g => stripTs stripL f ++ stripTs stripL g
  | .table l _ t => if stripL l then [t] else []
  | _ => []

/-- The port of a cup leaf. -/
def cupPortB (J : CExpr S) : Option (ℕ × Bool) :=
  match J with
  | .cup q => some q
  | _ => none

/-- The target of a table leaf of the class `stripL`. -/
def stripTgtB (stripL : ℕ → Bool) (J : CExpr S) : Option (ℕ × Bool) :=
  match J with
  | .table l _ t => if stripL l then some t else none
  | _ => none

theorem cupQs_eq : ∀ (c : CExpr S) (o : ℕ), cupQs c = (leavesFrom c o).filterMap fun e => cupPortB e.2
  | .comp f g, o => by simp only [cupQs, leavesFrom, List.filterMap_append, ← cupQs_eq f, ← cupQs_eq g]
  | .tensor f g, o => by simp only [cupQs, leavesFrom, List.filterMap_append, ← cupQs_eq f, ← cupQs_eq g]
  | .occ _, _ | .read _, _ | .select _, _ | .table _ _ _, _ | .identity _, _ | .cup _, _ | .cap _, _ => by
      simp [cupQs, leavesFrom, cupPortB]

theorem stripTs_eq (stripL : ℕ → Bool) : ∀ (c : CExpr S) (o : ℕ),
    stripTs stripL c = (leavesFrom c o).filterMap fun e => stripTgtB stripL e.2
  | .comp f g, o => by
      simp only [stripTs, leavesFrom, List.filterMap_append, ← stripTs_eq stripL f, ← stripTs_eq stripL g]
  | .tensor f g, o => by
      simp only [stripTs, leavesFrom, List.filterMap_append, ← stripTs_eq stripL f, ← stripTs_eq stripL g]
  | .occ _, _ | .read _, _ | .select _, _ | .identity _, _ | .cup _, _ | .cap _, _ => by
      simp [stripTs, leavesFrom, stripTgtB]
  | .table l _ t, _ => by
      by_cases h : stripL l <;> simp [stripTs, leavesFrom, stripTgtB, h]

/-- **Two lists read off the same entries at the same places**: the entry `m` of the keys of the entries with a value
is the key of an entry whose value is the entry `m` of the values. -/
theorem filterMap_key_index {α β : Type} (g : α → Option β) :
    ∀ (L : List (ℕ × α)), (L.map Prod.fst).Nodup → ∀ {m v : ℕ},
      (L.filterMap fun e => (g e.2).map fun _ => e.1)[m]? = some v → ∀ {a : α}, (v, a) ∈ L →
        ∃ b, g a = some b ∧ (L.filterMap fun e => g e.2)[m]? = some b
  | [], _, _, _, h, _, _ => by simp at h
  | x :: L, hnd, m, v, h, a, ha => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [List.filterMap_cons] at h ⊢
      cases hx : g x.2 with
      | none =>
          rw [hx] at h
          simp only [Option.map_none] at h
          have ha' : (v, a) ∈ L := by
            rcases List.mem_cons.mp ha with h' | h'
            · exfalso
              subst h'
              have := List.mem_of_getElem? h
              obtain ⟨y, hy, hyv⟩ := List.mem_filterMap.mp this
              obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hyv
              exact hnd.1 (List.mem_map.mpr ⟨y, hy, rfl⟩)
            · exact h'
          exact filterMap_key_index g L hnd.2 h ha'
      | some b₀ =>
          rw [hx] at h
          simp only [Option.map_some] at h
          cases m with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at h
              subst h
              rcases List.mem_cons.mp ha with h' | h'
              · have hax : a = x.2 := (congrArg Prod.snd h')
                exact ⟨b₀, by rw [hax]; exact hx, by simp⟩
              · exact absurd (List.mem_map.mpr ⟨_, h', rfl⟩) hnd.1
          | succ m =>
              simp only [List.getElem?_cons_succ] at h ⊢
              have ha' : (v, a) ∈ L := by
                rcases List.mem_cons.mp ha with h' | h'
                · exfalso
                  subst h'
                  have := List.mem_of_getElem? h
                  obtain ⟨y, hy, hyv⟩ := List.mem_filterMap.mp this
                  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hyv
                  exact hnd.1 (List.mem_map.mpr ⟨y, hy, rfl⟩)
                · exact h'
              exact filterMap_key_index g L hnd.2 h ha'

theorem cupOffs_eq_keys {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}
    (c : CExpr R₀.signature) (o : ℕ) :
    cupOffs c o = (leavesFrom c o).filterMap fun e => (cupPortB e.2).map fun _ => e.1 := by
  unfold cupOffs
  refine List.filterMap_congr rfl fun e _ => ?_
  obtain ⟨a, J⟩ := e
  cases J <;> rfl

theorem stripOffs_eq_keys {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}
    (stripL : ℕ → Bool) (c : CExpr R₀.signature) (o : ℕ) :
    stripOffs stripL c o = (leavesFrom c o).filterMap fun e => (stripTgtB stripL e.2).map fun _ => e.1 := by
  unfold stripOffs
  refine List.filterMap_congr rfl fun e _ => ?_
  obtain ⟨a, J⟩ := e
  cases J <;> simp [stripTgtB] <;> split_ifs <;> rfl

theorem length_filterMap_map {α β γ : Type} (g : α → Option β) (h : α → γ) (L : List α) :
    (L.filterMap fun e => (g e).map fun _ => h e).length = (L.filterMap g).length := by
  induction L with
  | nil => rfl
  | cons a L ih => cases hg : g a <;> simp [List.filterMap_cons, hg, ih]

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The cup at an offset reads the port at the same place.** -/
theorem cupQs_of_cupOffs (c : CExpr R₀.signature) {m oc : ℕ} (h : (cupOffs c 0)[m]? = some oc) {q : ℕ × Bool}
    (hq : (oc, .cup q) ∈ leavesFrom c 0) : (cupQs c)[m]? = some q := by
  rw [cupOffs_eq_keys] at h
  obtain ⟨b, hb, hm⟩ := filterMap_key_index (fun J => cupPortB J) _ (leavesFrom_nodup c 0) h hq
  simp only [cupPortB, Option.some.injEq] at hb
  rw [cupQs_eq c 0, hm, hb]

/-- **The strip at an offset reads the target at the same place.** -/
theorem stripTs_of_stripOffs (stripL : ℕ → Bool) (c : CExpr R₀.signature) {m os : ℕ}
    (h : (stripOffs stripL c 0)[m]? = some os) {l : ℕ} {a t : ℕ × Bool}
    (ht : (os, .table l a t) ∈ leavesFrom c 0) : (stripTs stripL c)[m]? = some t := by
  rw [stripOffs_eq_keys] at h
  obtain ⟨b, hb, hm⟩ := filterMap_key_index (fun J => stripTgtB stripL J) _ (leavesFrom_nodup c 0) h ht
  simp only [stripTgtB] at hb
  split_ifs at hb
  simp only [Option.some.injEq] at hb
  rw [stripTs_eq stripL c 0, hm, hb]

theorem length_cupOffs (c : CExpr R₀.signature) : (cupOffs c 0).length = (cupQs c).length := by
  rw [cupOffs_eq_keys, length_filterMap_map, cupQs_eq c 0]

theorem length_stripOffs (stripL : ℕ → Bool) (c : CExpr R₀.signature) :
    (stripOffs stripL c 0).length = (stripTs stripL c).length := by
  rw [stripOffs_eq_keys, length_filterMap_map (fun e : ℕ × CExpr R₀.signature => stripTgtB stripL e.2),
    stripTs_eq stripL c 0]

/-- **A strip leaf has a place among the strips.** -/
theorem exists_stripOffs (stripL : ℕ → Bool) (c : CExpr R₀.signature) {os l : ℕ} {a t : ℕ × Bool}
    (ht : (os, .table l a t) ∈ leavesFrom c 0) (hl : stripL l = true) :
    ∃ m : ℕ, (stripOffs stripL c 0)[m]? = some os := by
  have hm : os ∈ stripOffs stripL c 0 := by
    rw [stripOffs_eq_keys]
    exact List.mem_filterMap.mpr ⟨_, ht, by simp [stripTgtB, hl]⟩
  obtain ⟨m, hm', h⟩ := List.mem_iff_getElem.mp hm
  exact ⟨m, by rw [List.getElem?_eq_getElem hm', h]⟩

end Lists

/-! ## Matching words -/

section Good

variable (ws ws₂ : WordProgram)

/-- **Cups reading the words of strips**: twice as many cups as strips, and the cup `2n + 1` on a port of the
program `ws` reading the word `Y` of the target of the strip `n` in the program `ws₂`. -/
def StripGood (cs ts : List (ℕ × Bool)) : Prop :=
  cs.length = 2 * ts.length ∧ ∀ (n : ℕ) (t q : ℕ × Bool), ts[n]? = some t → cs[2 * n + 1]? = some q →
    q.1 < ws.length ∧ portWordAt ws q = stripWord (portWordAt ws₂ t)

variable {ws ws₂}

theorem stripGood_nil : StripGood ws ws₂ [] [] := ⟨rfl, fun n t q h => by simp at h⟩

theorem stripGood_append {c₁ t₁ c₂ t₂ : List (ℕ × Bool)} (h₁ : StripGood ws ws₂ c₁ t₁)
    (h₂ : StripGood ws ws₂ c₂ t₂) : StripGood ws ws₂ (c₁ ++ c₂) (t₁ ++ t₂) := by
  refine ⟨by simp [h₁.1, h₂.1]; omega, fun n t q ht hq => ?_⟩
  by_cases hn : n < t₁.length
  · rw [List.getElem?_append_left hn] at ht
    rw [List.getElem?_append_left (by rw [h₁.1]; omega)] at hq
    exact h₁.2 n t q ht hq
  · rw [List.getElem?_append_right (by omega)] at ht
    rw [List.getElem?_append_right (by rw [h₁.1]; omega), h₁.1,
      show 2 * n + 1 - 2 * t₁.length = 2 * (n - t₁.length) + 1 by omega] at hq
    exact h₂.2 _ t q ht hq

theorem stripGood_flatten : ∀ {Cs Ts : List (List (ℕ × Bool))}, List.Forall₂ (StripGood ws ws₂) Cs Ts →
    StripGood ws ws₂ Cs.flatten Ts.flatten
  | [], [], _ => stripGood_nil
  | _ :: _, _ :: _, .cons h hs => stripGood_append h (stripGood_flatten hs)

variable {n : ℕ} {S : CouponSignature n} (stripL : ℕ → Bool)

variable (ws ws₂) in
/-- **A tree and an enlarged tree read matching words**: the cups of the tree read the words of the strips of the
enlarged tree. -/
abbrev StripW (F e : CExpr S) : Prop := StripGood ws ws₂ (cupQs F) (stripTs stripL e)

theorem cupQs_pubForest (dupC : CExpr S) (hd : cupQs dupC = []) :
    ∀ (Gs : List (CExpr S)) (F₁ : CExpr S),
      cupQs (pubForest dupC F₁ Gs) = (Gs.reverse.map cupQs).flatten ++ cupQs F₁
  | [], F₁ => by simp [pubForest]
  | G :: rest, F₁ => by
      simp only [pubForest, cupQs, hd, List.nil_append, cupQs_pubForest dupC hd rest G, List.reverse_cons,
        List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc]

theorem stripTs_privAcc (dp : CExpr S) (hd : stripTs stripL dp = []) :
    ∀ (es : List (CExpr S)) (eacc : CExpr S),
      stripTs stripL (privAcc dp eacc es) = (es.reverse.map (stripTs stripL)).flatten ++ stripTs stripL eacc
  | [], eacc => by simp [privAcc]
  | e :: rest, eacc => by
      simp only [privAcc, stripTs_privAcc dp hd rest, stripTs, hd, List.nil_append, List.reverse_cons,
        List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc]

/-- **Forests of trees reading matching words read matching words.** -/
theorem stripW_forest (dupC dp : CExpr S) (hd : cupQs dupC = []) (hp : stripTs stripL dp = [])
    (F₁ e₁ : CExpr S) (L : List (CExpr S × CExpr S)) (h₁ : StripW ws ws₂ stripL F₁ e₁)
    (hL : ∀ q ∈ L, StripW ws ws₂ stripL q.1 q.2) :
    StripW ws ws₂ stripL (pubForest dupC F₁ (L.map Prod.fst)) (privAcc dp e₁ (L.map Prod.snd)) := by
  show StripGood ws ws₂ _ _
  rw [cupQs_pubForest dupC hd, stripTs_privAcc stripL dp hp]
  refine stripGood_append (stripGood_flatten ?_) h₁
  rw [← List.map_reverse, ← List.map_reverse, List.map_map, List.map_map]
  have hL' : ∀ q ∈ L.reverse, StripW ws ws₂ stripL q.1 q.2 := fun q hq => hL q (List.mem_reverse.mp hq)
  generalize L.reverse = M at hL'
  induction M with
  | nil => exact .nil
  | cons q M ih =>
      exact .cons (hL' q (by simp)) (ih fun q' hq' => hL' q' (by simp [hq']))

theorem cupQs_crossNodeC {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram) (cs : Bool) (Y Yd : ℕ × Bool)
    (cj : CExpr Q.R.signature) : cupQs (Cat.crossNodeC ws₀ cs Y Yd cj) = [Y, Y] ++ cupQs cj := by
  simp [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts,
    PlusCatalogue.crossPinv, PlusCatalogue.crossProgram, cupQs]

theorem stripTs_stripNodeC (I : IslandPorts S) (Yw : Word) (kk : ℕ) (e : CExpr S) (hl : stripL (I.labSl Yw) = true) :
    stripTs stripL (stripNodeC I Yw kk e) = [I.wp (kk + 2)] ++ stripTs stripL e := by
  simp [stripNodeC, stripTs, hl]

/-- **A crossing node and an enlarged strip around trees reading matching words read matching words**, when the
cup of the crossing node, on a port of the program, reads the word `Y` of the target of the strip. -/
theorem stripW_strip {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram) (cs : Bool) (I : IslandPorts Q.R.signature)
    (stripL : ℕ → Bool) {cj ec : CExpr Q.R.signature} (Y Yd : ℕ × Bool) (Yw : Word) (kk : ℕ)
    (hl : stripL (I.labSl Yw) = true) (hY : Y.1 < ws.length)
    (hw : portWordAt ws Y = stripWord (portWordAt ws₂ (I.wp (kk + 2))))
    (h : StripW ws ws₂ stripL cj ec) :
    StripW ws ws₂ stripL (Cat.crossNodeC ws₀ cs Y Yd cj) (stripNodeC I Yw kk ec) := by
  show StripGood ws ws₂ _ _
  rw [cupQs_crossNodeC, stripTs_stripNodeC stripL I Yw kk ec hl]
  exact stripGood_append ⟨rfl, fun n t q ht hq => by
    cases n with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
        simp only [Nat.mul_zero, Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hq
        subst ht hq
        exact ⟨hY, hw⟩
    | succ n => simp at ht⟩ h

end Good

end SymPlGH.Paper.Section14Record
