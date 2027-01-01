module

public import SymPlGH.Even.Direct.RowsPlanar
public import SymPlGH.Even.Direct.CyclicRows
public import SymPlGH.Source.NoncrossingChordWord
public import SymPlGH.Hardness.Ordinary.Coupon.Bouquet
public import Mathlib.Data.List.Rotate

/-!
# Plane rows of a disk reduce to the row of its leads

See Theorem 14.10 and Lemmas 14.11 and 14.23 (the old material of a white face attached to its leads is
a disk on them). A row whose pairs of mates do not cross, with no pair around a free label,
has two adjacent mates (`exists_adjacent_mates`) and loses its pairs one adjacent pair at a time down to its free
labels (`LabelSteps.free_row`). Rows joined by ribbons contract to one row (`LabelSteps.exists_one_row`), and any rows
contract until every ribbon is a loop (`LabelSteps.exists_loopRows`). In plane rows whose ribbons are all loops every
row is noncrossing (`RowsPlanar.noncrossing`: the contour word of the empty forest is the row). Hence in plane rows
split into rows `labO` joined to a lead `xa` and the rest `labC`, with at most one further lead whose mate is joined to
the mate of `xa` in `labC`, the rows `labO` reduce to the row of their leads (`LabelSteps.disk_of_rowsPlanar`).

* `exists_adjacent_mates`, `LabelSteps.free_row`, `RowLink`, `LabelSteps.contract_rows`, `LabelSteps.exists_one_row`,
  `LabelSteps.exists_loopRows`, `RowsPlanar.noncrossing`, `LabelSteps.disk_of_rowsPlanar`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Source.MapCode

open SymPlGH.Record.Direct (row_unique)

open SymPlGH.Source.Rows
open scoped List

variable {α : Type} [DecidableEq α] {p : α → α}

/-! ## Rows of labels -/

omit [DecidableEq α] in
/-- Three members in order in a split list form a sublist. -/
theorem split_sublist_three (a b c : α) (L₁ L₂ L₃ L₄ : List α) :
    [a, b, c] <+ L₁ ++ a :: (L₂ ++ b :: (L₃ ++ c :: L₄)) :=
  ((((((List.nil_sublist L₄).cons_cons c).trans (List.sublist_append_right L₃ _)).cons_cons b).trans
    (List.sublist_append_right L₂ _)).cons_cons a).trans (List.sublist_append_right L₁ _)

omit [DecidableEq α] in
/-- Four members in order in a split list form a sublist. -/
theorem split_sublist_four (a b c d : α) (L₁ L₂ L₃ L₄ L₅ : List α) :
    [a, b, c, d] <+ L₁ ++ a :: (L₂ ++ b :: (L₃ ++ c :: (L₄ ++ d :: L₅))) :=
  ((((((((List.nil_sublist L₅).cons_cons d).trans (List.sublist_append_right L₄ _)).cons_cons c).trans
    (List.sublist_append_right L₃ _)).cons_cons b).trans (List.sublist_append_right L₂ _)).cons_cons a).trans
    (List.sublist_append_right L₁ _)

/-- **A noncrossing row with no pair around a free label has two adjacent mates** when it has a pair: between the
two ends of a pair the labels are closed under mates, and the innermost pair is adjacent. -/
theorem exists_adjacent_mates (hp : Function.Involutive p) (hfree : ∀ a, p a ≠ a) :
    ∀ (n : ℕ) (r : List α), r.length ≤ n → r.Nodup → ChordWordNoncrossing p r →
      (∀ x f, p f ∉ r → ¬ [x, f, p x] <+ r) → ∀ x ∈ r, p x ∈ r → ∃ A B y, r = A ++ y :: p y :: B
  | 0, r, hl, _, _, _, x, hx, _ => by
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)] at hx
      exact absurd hx List.not_mem_nil
  | n + 1, r, hl, nd, nc, op, x, hx, hpx => by
      obtain ⟨z, A, C, B, hr⟩ : ∃ z A C B, r = A ++ z :: (C ++ p z :: B) := by
        obtain ⟨A, T, rfl⟩ := List.append_of_mem hx
        rcases List.mem_append.mp hpx with hA | hT
        · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hA
          exact ⟨p x, A₁, A₂, T, by rw [hp x]; simp⟩
        · rcases List.mem_cons.mp hT with h | h
          · exact absurd h (hfree x)
          · obtain ⟨C, B, rfl⟩ := List.append_of_mem h
            exact ⟨x, A, C, B, rfl⟩
      subst hr
      rcases C with _ | ⟨c, C'⟩
      · exact ⟨A, B, z, by simp⟩
      · have ndT := (List.nodup_append.mp nd).2.1
        have zT : z ∉ (c :: C') ++ p z :: B := (List.nodup_cons.mp ndT).1
        have pzC : p z ∉ c :: C' := fun h =>
          (List.nodup_append.mp (List.nodup_cons.mp ndT).2).2.2 _ h _ List.mem_cons_self rfl
        have subC : c :: C' <+ A ++ z :: ((c :: C') ++ p z :: B) :=
          ((List.sublist_append_left (c :: C') (p z :: B)).cons z).trans (List.sublist_append_right A _)
        -- the labels between `z` and `p z` are closed under mates
        have closed : ∀ f ∈ c :: C', p f ∈ c :: C' := by
          intro f hf
          by_contra hpf
          obtain ⟨C₁, C₂, hC⟩ := List.append_of_mem hf
          have e : A ++ z :: ((c :: C') ++ p z :: B) = A ++ z :: (C₁ ++ f :: (C₂ ++ p z :: B)) := by
            rw [hC]; simp
          by_cases hin : p f ∈ A ++ z :: ((c :: C') ++ p z :: B)
          · rcases List.mem_append.mp hin with hA | hT
            · obtain ⟨A₁, A₂, hA'⟩ := List.append_of_mem hA
              apply nc (p f) z
              rw [hp f, e, hA']
              simpa using split_sublist_four (p f) z f (p z) A₁ A₂ C₁ C₂ B
            · rcases List.mem_cons.mp hT with hz | hT
              · have : f = p z := by rw [← hz, hp f]
                exact pzC (this ▸ hf)
              · rcases List.mem_append.mp hT with hC' | hB
                · exact hpf hC'
                · rcases List.mem_cons.mp hB with hpz | hB
                  · have : f = z := hp.injective hpz
                    exact zT (List.mem_append_left _ (this ▸ hf))
                  · obtain ⟨B₁, B₂, hB'⟩ := List.append_of_mem hB
                    apply nc z f
                    rw [e, hB']
                    simpa using split_sublist_four z f (p z) (p f) A C₁ C₂ B₁ B₂
          · exact op z f hin (by rw [e]; exact split_sublist_three z f (p z) A C₁ C₂ B)
        obtain ⟨A', B', y, hC⟩ := exists_adjacent_mates hp hfree n (c :: C') (by simp at hl ⊢; omega)
          (nd.sublist subC) (nc.sublist subC) (fun x f h sub => h (closed f (sub.subset (by simp))))
          c List.mem_cons_self (closed c List.mem_cons_self)
        exact ⟨A ++ z :: A', B' ++ p z :: B, y, by rw [hC]; simp⟩

/-- A noncrossing row of a fixed-point-free involution reduces by label steps. -/
theorem LabelSteps.free_row_aux (hp : Function.Involutive p) (hfree : ∀ a, p a ≠ a) (n : ℕ) :
    ∀ (r : List α), r.length ≤ n → r.Nodup → ChordWordNoncrossing p r →
      (∀ x f, p f ∉ r → ¬ [x, f, p x] <+ r) → LabelSteps p [r] [r.filter fun f => p f ∉ r] := by
  induction n with
  | zero =>
      intro r hl _ _ _
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]
      exact .refl _
  | succ n ih =>
      intro r hl nd nc op
      by_cases hx : ∃ x ∈ r, p x ∈ r
      · obtain ⟨x, hx, hpx⟩ := hx
        obtain ⟨A, B, y, rfl⟩ := exists_adjacent_mates hp hfree _ _ le_rfl nd nc op x hx hpx
        have sub : A ++ B <+ A ++ y :: p y :: B := (((List.Sublist.refl B).cons (p y)).cons y).append_left A
        have nd' : (y :: p y :: (A ++ B)).Nodup := (List.perm_middle.trans (List.perm_middle.cons y)).nodup_iff.mp nd
        have yAB : y ∉ A ++ B := fun h => (List.nodup_cons.mp nd').1 (List.mem_cons_of_mem _ h)
        have pyAB : p y ∉ A ++ B := (List.nodup_cons.mp (List.nodup_cons.mp nd').2).1
        have iff : ∀ f ∈ A ++ B, (p f ∈ A ++ B ↔ p f ∈ A ++ y :: p y :: B) := by
          intro f hf
          refine ⟨fun h => sub.subset h, fun h => ?_⟩
          have h' : p f ∈ A ∨ p f = y ∨ p f = p y ∨ p f ∈ B := by simpa using h
          rcases h' with h' | h' | h' | h'
          · exact List.mem_append_left _ h'
          · exact absurd (show f = p y by rw [← h', hp f]) (fun e => pyAB (e ▸ hf))
          · exact absurd (hp.injective h') (fun e => yAB (e ▸ hf))
          · exact List.mem_append_right _ h'
        have ihAB := ih (A ++ B) (by simp at hl ⊢; omega) (nd.sublist sub) (nc.sublist sub)
          (fun x f h s => op x f (fun h' => h ((iff f (s.subset (by simp))).mpr h')) (s.trans sub))
        have filt : ((A ++ B).filter fun f => p f ∉ A ++ B) =
            ((A ++ y :: p y :: B).filter fun f => p f ∉ A ++ y :: p y :: B) := by
          have e₁ : ((A ++ B).filter fun f => p f ∉ A ++ B) =
              ((A ++ B).filter fun f => p f ∉ A ++ y :: p y :: B) :=
            List.filter_congr fun f hf => decide_eq_decide.mpr (not_congr (iff f hf))
          have h₁ : decide (p y ∉ A ++ y :: p y :: B) = false := by simp
          have h₂ : decide (p (p y) ∉ A ++ y :: p y :: B) = false := by rw [hp y]; simp
          rw [e₁]
          simp only [List.filter_append, List.filter_cons, h₁, h₂, Bool.false_eq_true, ↓reduceIte]
        rw [← filt]
        exact .rotate _ (y :: p y :: (B ++ A)) [] _ ⟨A.length, List.rotate_append_length_eq A (y :: p y :: B)⟩
          (.loop y (B ++ A) [] _ (.rotate (B ++ A) (A ++ B) [] _ ⟨B.length, List.rotate_append_length_eq B A⟩ ihAB))
      · have : (r.filter fun f => p f ∉ r) = r :=
          List.filter_eq_self.mpr fun f hf => by simpa using fun h' => hx ⟨f, hf, h'⟩
        rw [this]
        exact .refl _

/-- **A noncrossing row with no pair around a free label loses its pairs** one adjacent pair at a time: label steps
reduce it to its free labels, in order. -/
theorem LabelSteps.free_row (hp : Function.Involutive p) (hfree : ∀ a, p a ≠ a) (r : List α) (nd : r.Nodup)
    (nc : ChordWordNoncrossing p r) (op : ∀ x f, p f ∉ r → ¬ [x, f, p x] <+ r) :
    LabelSteps p [r] [r.filter fun f => p f ∉ r] :=
  LabelSteps.free_row_aux hp hfree r.length r le_rfl nd nc op

/-! ## Contracting rows -/

/-- Two rows joined by a ribbon: a label of the first with its mate in the second. -/
def RowLink (p : α → α) (rows : List (List α)) (r s : List α) : Prop := r ∈ rows ∧ s ∈ rows ∧ ∃ x ∈ r, p x ∈ s

/-- Steps on some rows are steps on these rows after a first row. -/
theorem LabelSteps.cons_row (r : List α) {rows rows' : List (List α)} (h : LabelSteps p rows rows') :
    LabelSteps p (r :: rows) (r :: rows') :=
  .perm _ (rows ++ [r]) _ (List.perm_append_singleton r rows).symm
    ((h.append_rows [r]).trans (.perm _ (r :: rows') _ (List.perm_append_singleton r rows') (.refl _)))

/-- Rows with distinct labels all equal to one row with a label are that row. -/
theorem rows_eq_singleton {rows : List (List α)} (nd : rows.flatten.Nodup) {r : List α} (hr : r ∈ rows) {x : α}
    (hx : x ∈ r) (all : ∀ s ∈ rows, s = r) : rows = [r] := by
  have hp := List.perm_cons_erase hr
  cases h : rows.erase r with
  | nil => rw [h] at hp; exact List.perm_singleton.mp hp
  | cons s rest =>
      rw [h] at hp
      have hs : s = r := all s (hp.symm.subset (by simp))
      subst hs
      have h₂ := hp.flatten.nodup_iff.mp nd
      rw [List.flatten_cons, List.flatten_cons] at h₂
      exact absurd rfl ((List.nodup_append.mp h₂).2.2 x hx x (List.mem_append_left _ hx))

/-- Equal elements are related by the reflexive transitive closure. -/
theorem reflTransGen_of_eq {β : Type} {R : β → β → Prop} {a b : β} (h : a = b) : Relation.ReflTransGen R a b := by
  subst h; exact .refl

/-- A path between two different points has a step between two different points. -/
theorem exists_step_ne {β : Type} {R : β → β → Prop} {a b : β} (h : Relation.ReflTransGen R a b) :
    a ≠ b → ∃ c d, R c d ∧ c ≠ d := by
  induction h with
  | refl => exact fun ne => absurd rfl ne
  | @tail b' c' _ hbc ih =>
      intro ne
      by_cases e : b' = c'
      · subst e; exact ih ne
      · exact ⟨b', c', hbc, e⟩

/-- **Contracting a ribbon between two rows** (Lemma 14.23): the rows are the two rows and the rest,
the two rows rotated
to start at the two ends, and one label step leaves the two rows joined after the two ends. -/
theorem LabelSteps.contract_rows {rows : List (List α)} {r r' : List α} (hr : r ∈ rows) (hr' : r' ∈ rows)
    (ne : r ≠ r') {x : α} (hx : x ∈ r) (hx' : p x ∈ r') :
    ∃ s s' rest, rows.Perm (r :: r' :: rest) ∧ r.Perm (x :: s) ∧ r'.Perm (p x :: s') ∧
      LabelSteps p rows ((s ++ s') :: rest) := by
  obtain ⟨A, B, hA⟩ := List.append_of_mem hx
  obtain ⟨A', B', hA'⟩ := List.append_of_mem hx'
  have hperm : rows.Perm (r :: r' :: (rows.erase r).erase r') :=
    (List.perm_cons_erase hr).trans ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr hr')).cons r)
  refine ⟨B ++ A, B' ++ A', (rows.erase r).erase r', hperm, ?_, ?_, ?_⟩
  · rw [hA]; exact List.perm_middle.trans (List.perm_append_comm.cons x)
  · rw [hA']; exact List.perm_middle.trans (List.perm_append_comm.cons (p x))
  · refine .perm _ _ _ hperm (.rotate r (x :: (B ++ A)) _ _ ⟨A.length, ?_⟩
      (LabelSteps.rotate_second ⟨A'.length, ?_⟩ (.contract x (B ++ A) (B' ++ A') _ _ (.refl _))))
    · rw [hA]; exact List.rotate_append_length_eq A (x :: B)
    · rw [hA']; exact List.rotate_append_length_eq A' (p x :: B')

omit [DecidableEq α] in
/-- The labels after a contraction: the labels before are the two ends and the labels after. -/
theorem contract_flatten {rows : List (List α)} {r r' s s' : List α} {rest : List (List α)} {x y : α}
    (h : rows.Perm (r :: r' :: rest)) (hr : r.Perm (x :: s)) (hr' : r'.Perm (y :: s')) :
    rows.flatten.Perm (x :: y :: ((s ++ s') :: rest).flatten) := by
  refine h.flatten.trans ?_
  simp only [List.flatten_cons]
  refine (hr.append (hr'.append (List.Perm.refl _))).trans ?_
  simp only [List.cons_append, List.append_assoc]
  exact List.Perm.cons x List.perm_middle

/-- **Rows contract until every ribbon is a loop** (Lemma 14.23): label steps reach rows whose labels are labels before,
distinct, with the mates present before present after, and every mate in the row of its label. -/
theorem LabelSteps.exists_loopRows (hp : Function.Involutive p) (n : ℕ) :
    ∀ (rows : List (List α)), rows.length ≤ n → rows.flatten.Nodup →
      ∃ rows', LabelSteps p rows rows' ∧ (∀ x ∈ rows'.flatten, x ∈ rows.flatten) ∧ rows'.flatten.Nodup ∧
        (∀ x ∈ rows'.flatten, p x ∈ rows.flatten → p x ∈ rows'.flatten) ∧
        ∀ s ∈ rows', ∀ x ∈ s, p x ∈ rows'.flatten → p x ∈ s := by
  induction n with
  | zero =>
      intro rows hl nd
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]
      exact ⟨[], .refl _, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
      intro rows hl nd
      by_cases h : ∃ r ∈ rows, ∃ r' ∈ rows, r ≠ r' ∧ ∃ x ∈ r, p x ∈ r'
      · obtain ⟨r, hr, r', hr', ne, x, hx, hx'⟩ := h
        obtain ⟨s, s', rest, hperm, hs, hs', steps⟩ := LabelSteps.contract_rows hr hr' ne hx hx'
        have fl := contract_flatten hperm hs hs'
        have nd₀ := fl.nodup_iff.mp nd
        have nd₁ : ((s ++ s') :: rest).flatten.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd₀).2).2
        have xL : x ∉ ((s ++ s') :: rest).flatten := fun h => (List.nodup_cons.mp nd₀).1 (List.mem_cons_of_mem _ h)
        have pxL : p x ∉ ((s ++ s') :: rest).flatten := (List.nodup_cons.mp (List.nodup_cons.mp nd₀).2).1
        have len : ((s ++ s') :: rest).length ≤ n := by
          have := hperm.length_eq; simp at this ⊢; omega
        obtain ⟨rows', st', sub', nd', cl', lp'⟩ := ih _ len nd₁
        refine ⟨rows', steps.trans st', fun y hy => fl.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (sub' y hy))), nd', fun y hy hpy => cl' y hy ?_, lp'⟩
        rcases List.mem_cons.mp (fl.subset hpy) with e | hpy'
        · exact absurd (show y = p x by rw [← e, hp y]) (fun e' => pxL (e' ▸ sub' y hy))
        · rcases List.mem_cons.mp hpy' with e | hpy''
          · exact absurd (hp.injective e) (fun e' => xL (e' ▸ sub' y hy))
          · exact hpy''
      · refine ⟨rows, .refl _, fun y hy => hy, nd, fun y _ hpy => hpy, fun s hs y hy hpy => ?_⟩
        obtain ⟨t, ht, hpt⟩ := List.mem_flatten.mp hpy
        by_contra hns
        exact h ⟨s, hs, t, ht, fun e => hns (e ▸ hpt), y, hy, hpt⟩

/-- **Rows joined to the row of a free label contract to one row** (Lemma 14.23): label steps reach one row of labels
before, distinct, with every free label and with the mates present before present after. -/
theorem LabelSteps.exists_one_row (hp : Function.Involutive p) (n : ℕ) :
    ∀ (rows : List (List α)) (a : α), rows.length ≤ n → rows.flatten.Nodup → a ∈ rows.flatten →
      p a ∉ rows.flatten → (∀ r₀ ∈ rows, a ∈ r₀ → ∀ s ∈ rows, Relation.ReflTransGen (RowLink p rows) r₀ s) →
      ∃ row, LabelSteps p rows [row] ∧ (∀ x ∈ row, x ∈ rows.flatten) ∧ row.Nodup ∧
        (∀ x ∈ rows.flatten, p x ∉ rows.flatten → x ∈ row) ∧ ∀ x ∈ row, p x ∈ rows.flatten → p x ∈ row := by
  induction n with
  | zero =>
      intro rows a hl _ ha
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)] at ha
      simp at ha
  | succ n ih =>
      intro rows a hl nd ha hpa linked
      obtain ⟨r₀, hr₀, har₀⟩ := List.mem_flatten.mp ha
      by_cases h : ∃ s ∈ rows, s ≠ r₀
      · obtain ⟨s, hs, hne⟩ := h
        obtain ⟨t, t', ⟨ht, ht', x, hx, hx'⟩, ne⟩ := exists_step_ne (linked r₀ hr₀ har₀ s hs) (Ne.symm hne)
        obtain ⟨u, u', rest, hperm, hu, hu', steps⟩ := LabelSteps.contract_rows ht ht' ne hx hx'
        have fl := contract_flatten hperm hu hu'
        have nd₀ := fl.nodup_iff.mp nd
        have nd₁ : ((u ++ u') :: rest).flatten.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd₀).2).2
        have xL : x ∉ ((u ++ u') :: rest).flatten := fun h => (List.nodup_cons.mp nd₀).1 (List.mem_cons_of_mem _ h)
        have pxL : p x ∉ ((u ++ u') :: rest).flatten := (List.nodup_cons.mp (List.nodup_cons.mp nd₀).2).1
        have sub₁ : ∀ y ∈ ((u ++ u') :: rest).flatten, y ∈ rows.flatten := fun y hy =>
          fl.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
        have memL : ∀ y ∈ rows.flatten, y ≠ x → y ≠ p x → y ∈ ((u ++ u') :: rest).flatten := by
          intro y hy h₁ h₂
          rcases List.mem_cons.mp (fl.subset hy) with e | hy'
          · exact absurd e h₁
          · rcases List.mem_cons.mp hy' with e | hy''
            · exact absurd e h₂
            · exact hy''
        have xR : x ∈ rows.flatten := List.mem_flatten.mpr ⟨t, ht, hx⟩
        have pxR : p x ∈ rows.flatten := List.mem_flatten.mpr ⟨t', ht', hx'⟩
        have ax : a ≠ x := fun e => hpa (e ▸ pxR)
        have apx : a ≠ p x := fun e => hpa (by rw [e, hp x]; exact xR)
        -- the rows after the contraction
        have hflat := hperm.flatten.nodup_iff.mp nd
        rw [List.flatten_cons, List.flatten_cons] at hflat
        have tRest : t ∉ rest := fun h => (List.nodup_append.mp hflat).2.2 x hx x
          (List.mem_append_right _ (List.mem_flatten.mpr ⟨t, h, hx⟩)) rfl
        have t'Rest : t' ∉ rest := fun h => (List.nodup_append.mp (List.nodup_append.mp hflat).2.1).2.2 (p x) hx'
          (p x) (List.mem_flatten.mpr ⟨t', h, hx'⟩) rfl
        have restRows : ∀ c ∈ rest, c ∈ rows := fun c hc =>
          hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
        let φ : List α → List α := fun c => if c = t ∨ c = t' then u ++ u' else c
        have φt : φ t = u ++ u' := by simp [φ]
        have φt' : φ t' = u ++ u' := by simp [φ]
        have φrest : ∀ c, ¬(c = t ∨ c = t') → φ c = c := fun c e => by simp only [φ]; exact ite_eq_right e
        have φmem : ∀ c ∈ rows, φ c ∈ (u ++ u') :: rest := by
          intro c hc
          by_cases e : c = t ∨ c = t'
          · rcases e with rfl | rfl
            · rw [φt]; exact List.mem_cons_self
            · rw [φt']; exact List.mem_cons_self
          · rw [φrest c e]
            rcases List.mem_cons.mp (hperm.subset hc) with e' | hc'
            · exact absurd (Or.inl e') e
            · rcases List.mem_cons.mp hc' with e' | hc''
              · exact absurd (Or.inr e') e
              · exact List.mem_cons_of_mem _ hc''
        have memφ : ∀ c ∈ rows, ∀ y ∈ c, y ≠ x → y ≠ p x → y ∈ φ c := by
          intro c _ y hy h₁ h₂
          by_cases e₁ : c = t
          · rw [e₁, φt]
            rcases List.mem_cons.mp (hu.subset (e₁ ▸ hy)) with e | h
            · exact absurd e h₁
            · exact List.mem_append_left _ h
          · by_cases e₂ : c = t'
            · rw [e₂, φt']
              rcases List.mem_cons.mp (hu'.subset (e₂ ▸ hy)) with e | h
              · exact absurd e h₂
              · exact List.mem_append_right _ h
            · rw [φrest c (fun e => e.elim e₁ e₂)]; exact hy
        have φonto : ∀ c₁ ∈ (u ++ u') :: rest, ∃ c ∈ rows, φ c = c₁ := by
          intro c₁ hc₁
          rcases List.mem_cons.mp hc₁ with rfl | hc₁
          · exact ⟨t, ht, φt⟩
          · refine ⟨c₁, restRows c₁ hc₁, φrest c₁ ?_⟩
            rintro (rfl | rfl)
            · exact tRest hc₁
            · exact t'Rest hc₁
        have φlink : ∀ c d, RowLink p rows c d → Relation.ReflTransGen (RowLink p ((u ++ u') :: rest)) (φ c) (φ d) := by
          rintro c d ⟨hc, hd, y, hy, hpy⟩
          by_cases e₁ : y = x
          · rw [e₁] at hy hpy
            exact reflTransGen_of_eq (by rw [row_unique nd hc ht hy hx, row_unique nd hd ht' hpy hx', φt, φt'])
          · by_cases e₂ : y = p x
            · rw [e₂] at hy hpy
              rw [hp x] at hpy
              exact reflTransGen_of_eq (by rw [row_unique nd hc ht' hy hx', row_unique nd hd ht hpy hx, φt, φt'])
            · refine .single ⟨φmem c hc, φmem d hd, y, memφ c hc y hy e₁ e₂, memφ d hd (p y) hpy ?_ ?_⟩
              · exact fun e => e₂ (by rw [← e, hp y])
              · exact fun e => e₁ (hp.injective e)
        have transport : ∀ c d, Relation.ReflTransGen (RowLink p rows) c d →
            Relation.ReflTransGen (RowLink p ((u ++ u') :: rest)) (φ c) (φ d) := by
          intro c d h
          induction h with
          | refl => exact .refl
          | @tail b' c' _ hbc ih => exact ih.trans (φlink b' c' hbc)
        have linked₁ : ∀ r₁ ∈ (u ++ u') :: rest, a ∈ r₁ → ∀ s₁ ∈ (u ++ u') :: rest,
            Relation.ReflTransGen (RowLink p ((u ++ u') :: rest)) r₁ s₁ := by
          intro r₁ hr₁ har₁ s₁ hs₁
          obtain ⟨c, hc, rfl⟩ := φonto s₁ hs₁
          have e : r₁ = φ r₀ := row_unique nd₁ hr₁ (φmem r₀ hr₀) har₁ (memφ r₀ hr₀ a har₀ ax apx)
          rw [e]
          exact transport r₀ c (linked r₀ hr₀ har₀ c hc)
        have len : ((u ++ u') :: rest).length ≤ n := by
          have := hperm.length_eq; simp at this ⊢; omega
        obtain ⟨row, st, sub, ndr, fr, cl⟩ := ih ((u ++ u') :: rest) a len nd₁ (memL a ha ax apx)
          (fun h => hpa (sub₁ _ h)) linked₁
        refine ⟨row, steps.trans st, fun y hy => sub₁ y (sub y hy), ndr, fun y hy hpy => ?_, fun y hy hpy => ?_⟩
        · refine fr y (memL y hy (fun e => hpy (e ▸ pxR)) (fun e => hpy (by rw [e, hp x]; exact xR)))
            (fun h => hpy (sub₁ _ h))
        · refine cl y hy (memL (p y) hpy (fun e => pxL ?_) (fun e => xL ?_))
          · have : y = p x := by rw [← e, hp y]
            exact this ▸ sub y hy
          · have : y = x := hp.injective e
            exact this ▸ sub y hy
      · have all : ∀ s ∈ rows, s = r₀ := fun s hs => by
          by_contra e
          exact h ⟨s, hs, e⟩
        obtain rfl := rows_eq_singleton nd hr₀ har₀ all
        refine ⟨r₀, .refl _, fun y hy => by simpa using hy, by simpa using nd, fun y hy _ => by simpa using hy,
          fun y _ hpy => by simpa using hpy⟩

/-! ## Plane rows of loops -/

omit [DecidableEq α] in
/-- Mapping a noncrossing chord word by a label map compatible with the involutions keeps it
noncrossing. -/
theorem noncrossing_map_label {β : Type} {mate : β → β} {f : β → α} (hf : Function.Injective f)
    (hm : ∀ x, f (mate x) = p (f x)) {w : List β} (h : ChordWordNoncrossing mate w) :
    ChordWordNoncrossing p (w.map f) := by
  intro a b hsub
  obtain ⟨l', hl', heq⟩ := List.sublist_map_iff.mp hsub
  rcases l' with _ | ⟨a', _ | ⟨b', _ | ⟨c', _ | ⟨d', _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at heq
  obtain ⟨rfl, rfl, hc, hd⟩ := heq
  have hc' : c' = mate a' := hf (by rw [hm, hc])
  have hd' : d' = mate b' := hf (by rw [hm, hd])
  subst hc' hd'
  exact h a' b' hl'

omit [DecidableEq α] in
/-- **In plane rows whose ribbons are all loops every row is noncrossing** (Lemma 14.23): in the map of the rows every
vertex is a component, and the contour word of the empty forest at a vertex is its row. -/
theorem RowsPlanar.noncrossing {rows : List (List α)} (h : RowsPlanar p rows)
    (loops : ∀ s ∈ rows, ∀ x ∈ s, p x ∈ s) : ∀ s ∈ rows, ChordWordNoncrossing p s := by
  obtain ⟨M, ℓ, crows, planar, inj, pair, hr, rfl⟩ := h
  have hfun : ⇑(M.rotationPermutation planar.1) = M.rotation := funext (M.rotationPermutation_apply planar.1)
  have hr' : VertexRows (M.rotationPermutation planar.1) crows := by rw [hfun]; exact hr
  have hloop : ∀ d, (M.rotationPermutation planar.1).SameCycle d (M.pairing d) := by
    intro d
    obtain ⟨c, hc, hd⟩ := List.mem_flatten.mp (hr.covers d)
    have hm : ℓ (M.pairing d) ∈ c.map ℓ := by
      rw [pair]; exact loops _ (List.mem_map_of_mem hc) _ (List.mem_map_of_mem hd)
    obtain ⟨d', hd', e⟩ := List.mem_map.mp hm
    exact sameCycle_of_mem_vertexRow hr' hc hd (inj e ▸ hd')
  set r := M.rotationPermutation planar.1 with hrdef
  have connM : ∀ a b, (M.componentPermutationSystem planar.1).Connected a b ↔ r.SameCycle a b := by
    intro a b
    refine ⟨fun h => ?_, (M.componentPermutationSystem planar.1).connected_of_left_sameCycle⟩
    induction h with
    | rel x y hstep =>
        rcases hstep with hl | hrt
        · exact hl ▸ (Equiv.Perm.SameCycle.refl r x).apply_right
        · exact hrt ▸ hloop x
    | refl x => exact Equiv.Perm.SameCycle.refl r x
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  have hcounts : M.componentCount = M.vertexCount := by
    rw [← M.componentPermutationSystem_componentCount planar.1, M.vertexCount_eq_orbitCount planar.1,
      ← Permutation.card_orbitQuotient]
    exact Nat.card_congr (Quotient.congrRight connM)
  have hpairT : Function.Involutive (Geometry.treeMap M fun _ => false).pairing := fun d => by
    simp [Geometry.treeMap]; rfl
  have connT : ∀ a b, (eulerComponentSystem (Equiv.ofBijective (Geometry.treeMap M fun _ => false).rotation
      planar.1.1) ⟨(Geometry.treeMap M fun _ => false).pairing, (Geometry.treeMap M fun _ => false).pairing, hpairT,
        hpairT⟩).Connected a b ↔ r.SameCycle a b := by
    intro a b
    refine ⟨fun h => ?_, fun h => PermutationSystem.connected_of_left_sameCycle _ h⟩
    induction h with
    | rel x y hstep =>
        rcases hstep with hl | hrt
        · exact (show r x = y from hl) ▸ (Equiv.Perm.SameCycle.refl r x).apply_right
        · have : y = x := by rw [← hrt]; rfl
          rw [this]
          exact Equiv.Perm.SameCycle.refl r x
    | refl x => exact Equiv.Perm.SameCycle.refl r x
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  have hconnT : (Geometry.treeMap M fun _ => false).componentCount = M.componentCount := by
    have h₁ := Geometry.componentCount_eq_system (Geometry.treeMap M fun _ => false) planar.1.1 hpairT
    have h₂ : Nat.card (Permutation.OrbitQuotient r) = M.vertexCount := by
      rw [Permutation.card_orbitQuotient, ← M.vertexCount_eq_orbitCount planar.1]
    refine h₁.trans (Eq.trans ?_ (h₂.trans hcounts.symm))
    unfold PermutationSystem.componentCount
    exact Nat.card_congr (Quotient.congrRight connT)
  have hacyc : M.vertexCount = Geometry.treeDartCount M (fun _ => false) / 2 + M.componentCount := by
    simp [Geometry.treeDartCount, hcounts]
  intro s hs
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
  rcases c with _ | ⟨a, t⟩
  · intro x y h
    simpa using h.length_le
  · have hnd : (a :: t).Nodup := hr.nodup.sublist (List.sublist_flatten_of_mem hc)
    have hfol : ∀ y ∈ a :: t, M.rotation y = (a :: t).formPerm y := fun y hy => (hr.follows _ hc y hy).symm
    have hwalk := Hardness.Ordinary.Coupon.contourWalk_false M (a :: t).length (a :: t) a t rfl hnd hfol le_rfl
    rw [List.take_length] at hwalk
    have key := Geometry.chordWordNoncrossing_contourWord (M := M) (hM := planar.1) (f := fun _ => false)
      (hf := fun _ => rfl) planar hconnT hacyc a (a :: t).length (by rw [hwalk]; exact hnd)
    have hword : Geometry.contourWord M (fun _ => false) a (a :: t).length = a :: t := by
      rw [Geometry.contourWord, hwalk]; simp
    rw [hword] at key
    exact noncrossing_map_label inj pair key

/-! ## The disk -/

omit [DecidableEq α] in
/-- Two lists with the same members, the second of length at most one, are equal. -/
theorem eq_of_mem_iff_of_length_le_one {l₁ l₂ : List α} (nd₁ : l₁.Nodup) (h₂ : l₂.length ≤ 1)
    (h : ∀ y, y ∈ l₁ ↔ y ∈ l₂) : l₁ = l₂ := by
  match l₂, h₂ with
  | [], _ =>
      cases l₁ with
      | nil => rfl
      | cons a _ => exact absurd ((h a).mp List.mem_cons_self) List.not_mem_nil
  | [b], _ =>
      match l₁, nd₁ with
      | [], _ => exact absurd ((h b).mpr List.mem_cons_self) List.not_mem_nil
      | [a], _ =>
          have : a = b := by simpa using (h a).mp List.mem_cons_self
          rw [this]
      | a :: a' :: _, nd =>
          have ea : a = b := by simpa using (h a).mp List.mem_cons_self
          have ea' : a' = b := by simpa using (h a').mp (by simp)
          exact absurd (ea.trans ea'.symm ▸ List.mem_cons_self) (List.nodup_cons.mp nd).1

/-- **Plane rows of a disk reduce on the disk to the row of its leads** (Theorem 14.10 and
Lemmas 14.11 and 14.23). Rows `labO`
joined to the row of the lead `xa`, whose only labels with mates in the other rows `labC` are `xa` and the labels
`xs` (at most one), with the mates of the leads joined in `labC`: when the rows of `labO` and `labC` are plane, label
steps reduce `labO` to the one row `xa :: xs`. -/
theorem LabelSteps.disk_of_rowsPlanar (hp : Function.Involutive p) (hfree : ∀ a, p a ≠ a)
    {labO labC : List (List α)} (nd : (labO ++ labC).flatten.Nodup)
    (mate : ∀ x ∈ (labO ++ labC).flatten, p x ∈ (labO ++ labC).flatten) (planar : RowsPlanar p (labO ++ labC))
    {xa : α} (ha : xa ∈ labO.flatten) (ha' : p xa ∈ labC.flatten) {xs : List α} (hxs : xs.length ≤ 1)
    (hne : xa ∉ xs) (hx : ∀ x ∈ xs, x ∈ labO.flatten ∧ p x ∈ labC.flatten)
    (leads : ∀ x ∈ labO.flatten, p x ∈ labC.flatten → x = xa ∨ x ∈ xs)
    (linkedO : ∀ r₀ ∈ labO, xa ∈ r₀ → ∀ s ∈ labO, Relation.ReflTransGen (RowLink p labO) r₀ s)
    (linkedC : ∀ x ∈ xs, ∀ r ∈ labC, p xa ∈ r → ∀ s ∈ labC, p x ∈ s →
      Relation.ReflTransGen (RowLink p labC) r s) :
    LabelSteps p labO [xa :: xs] := by
  classical
  rw [List.flatten_append] at nd mate
  have ndO := (List.nodup_append.mp nd).1
  have ndC := (List.nodup_append.mp nd).2.1
  have dis : ∀ x ∈ labO.flatten, x ∉ labC.flatten := fun x hx hx' =>
    (List.nodup_append.mp nd).2.2 x hx x hx' rfl
  have hpaO : p xa ∉ labO.flatten := fun h => dis _ h ha'
  -- the disk to one row
  obtain ⟨rO, sO, inO, ndrO, frO, clO⟩ := LabelSteps.exists_one_row hp _ labO xa le_rfl ndO ha hpaO linkedO
  have xaO : xa ∈ rO := frO xa ha hpaO
  have xsO : ∀ x ∈ xs, x ∈ rO := fun x hx' => frO x (hx x hx').1 (fun h => dis _ h (hx x hx').2)
  -- the rows of `labC` joined to the mate of `xa`, and the rest
  obtain ⟨ra, hra, hpra⟩ := List.mem_flatten.mp ha'
  let P : List α → Prop := fun s => Relation.ReflTransGen (RowLink p labC) ra s
  let KC := labC.filter fun s => decide (P s)
  let rest := labC.filter fun s => !decide (P s)
  have split : (KC ++ rest).Perm labC := List.filter_append_perm _ _
  have memK : ∀ s, s ∈ KC ↔ s ∈ labC ∧ P s := fun s => by simp [KC]
  have mem_r : ∀ s, s ∈ rest ↔ s ∈ labC ∧ ¬ P s := fun s => by simp [rest]
  have ndKR : (KC ++ rest).flatten.Nodup := split.flatten.nodup_iff.mpr ndC
  rw [List.flatten_append] at ndKR
  have ndK : KC.flatten.Nodup := (List.nodup_append.mp ndKR).1
  have ndR : rest.flatten.Nodup := (List.nodup_append.mp ndKR).2.1
  have subK : ∀ y ∈ KC.flatten, y ∈ labC.flatten := fun y hy => by
    obtain ⟨s, hs, hys⟩ := List.mem_flatten.mp hy
    exact List.mem_flatten.mpr ⟨s, ((memK s).mp hs).1, hys⟩
  have pathK : ∀ s, Relation.ReflTransGen (RowLink p labC) ra s → Relation.ReflTransGen (RowLink p KC) ra s := by
    intro s hs
    induction hs with
    | refl => exact .refl
    | @tail b c hab hbc ih =>
        exact ih.tail ⟨(memK b).mpr ⟨hbc.1, hab⟩, (memK c).mpr ⟨hbc.2.1, hab.tail hbc⟩, hbc.2.2⟩
  have linkedK : ∀ r₀ ∈ KC, p xa ∈ r₀ → ∀ s ∈ KC, Relation.ReflTransGen (RowLink p KC) r₀ s := by
    intro r₀ hr₀ hpr₀ s hs
    have e : r₀ = ra := row_unique ndC ((memK r₀).mp hr₀).1 hra hpr₀ hpra
    rw [e]
    exact pathK s ((memK s).mp hs).2
  have paK : p xa ∈ KC.flatten := List.mem_flatten.mpr ⟨ra, (memK ra).mpr ⟨hra, .refl⟩, hpra⟩
  have ppaK : p (p xa) ∉ KC.flatten := by rw [hp xa]; exact fun h => dis xa ha (subK _ h)
  -- the mate of a further lead lies in the joined rows
  have xsK : ∀ x ∈ xs, p x ∈ KC.flatten := by
    intro x hx'
    obtain ⟨s, hs, hpxs⟩ := List.mem_flatten.mp (hx x hx').2
    exact List.mem_flatten.mpr ⟨s, (memK s).mpr ⟨hs, linkedC x hx' ra hra hpra s hs hpxs⟩, hpxs⟩
  obtain ⟨rC, sC, inC, ndrC, frC, clC⟩ := LabelSteps.exists_one_row hp _ KC (p xa) le_rfl ndK paK ppaK linkedK
  have paC : p xa ∈ rC := frC (p xa) paK ppaK
  have xsC : ∀ x ∈ xs, p x ∈ rC := fun x hx' =>
    frC (p x) (xsK x hx') (by rw [hp x]; exact fun h => dis x (hx x hx').1 (subK _ h))
  -- the rest is closed under mates and contracts to loops
  have closedR : ∀ y ∈ rest.flatten, p y ∈ rest.flatten := by
    intro y hy
    obtain ⟨s, hs, hys⟩ := List.mem_flatten.mp hy
    obtain ⟨hsC, hsP⟩ := (mem_r s).mp hs
    have hyC : y ∈ labC.flatten := List.mem_flatten.mpr ⟨s, hsC, hys⟩
    rcases List.mem_append.mp (mate y (List.mem_append_right _ hyC)) with hO | hC
    · exfalso
      rcases leads (p y) hO (by rw [hp y]; exact hyC) with e | hxs'
      · have ey : y = p xa := by rw [← e, hp y]
        exact hsP (reflTransGen_of_eq (row_unique ndC hra hsC hpra (ey ▸ hys)))
      · exact hsP (linkedC (p y) hxs' ra hra hpra s hsC (by rw [hp y]; exact hys))
    · obtain ⟨t, ht, hpyt⟩ := List.mem_flatten.mp hC
      by_cases hPt : P t
      · exact absurd (hPt.tail ⟨ht, hsC, p y, hpyt, by rw [hp y]; exact hys⟩) hsP
      · exact List.mem_flatten.mpr ⟨t, (mem_r t).mpr ⟨ht, hPt⟩, hpyt⟩
  obtain ⟨rest', sR, inR, -, clR, lpR⟩ := LabelSteps.exists_loopRows hp _ rest le_rfl ndR
  -- the steps to the two rows and the loops of the rest, then the contraction of the lead `xa`
  have st₁ : LabelSteps p (labO ++ labC) (rO :: rC :: rest') := by
    refine (sO.append_rows labC).trans ?_
    refine .perm _ (rO :: (KC ++ rest)) _ (List.Perm.cons rO split.symm) ?_
    exact LabelSteps.cons_row rO ((sC.append_rows rest).trans (LabelSteps.cons_row rC sR))
  obtain ⟨A, B, hA⟩ := List.append_of_mem xaO
  obtain ⟨A', B', hA'⟩ := List.append_of_mem paC
  have st₂ : LabelSteps p (rO :: rC :: rest') (((B ++ A) ++ (B' ++ A')) :: rest') :=
    .rotate rO (xa :: (B ++ A)) _ _ ⟨A.length, by rw [hA]; exact List.rotate_append_length_eq A (xa :: B)⟩
      (LabelSteps.rotate_second ⟨A'.length, by rw [hA']; exact List.rotate_append_length_eq A' (p xa :: B')⟩
        (.contract xa (B ++ A) (B' ++ A') rest' _ (.refl _)))
  have pl₂ := planar.steps (st₁.trans st₂)
  -- the labels of the two rows after the contraction
  have ndrO' : (xa :: (B ++ A)).Nodup :=
    (List.perm_middle.trans (List.perm_append_comm.cons xa)).nodup_iff.mp (hA ▸ ndrO)
  have ndrC' : (p xa :: (B' ++ A')).Nodup :=
    (List.perm_middle.trans (List.perm_append_comm.cons (p xa))).nodup_iff.mp (hA' ▸ ndrC)
  have memO : ∀ y, y ∈ B ++ A ↔ y ∈ rO ∧ y ≠ xa := by
    intro y
    constructor
    · intro h
      refine ⟨by rw [hA]; simp only [List.mem_append, List.mem_cons] at h ⊢; tauto, fun e => ?_⟩
      exact (List.nodup_cons.mp ndrO').1 (e ▸ h)
    · rintro ⟨h, e⟩
      rw [hA] at h
      simp only [List.mem_append, List.mem_cons] at h ⊢
      tauto
  have memC : ∀ y, y ∈ B' ++ A' ↔ y ∈ rC ∧ y ≠ p xa := by
    intro y
    constructor
    · intro h
      refine ⟨by rw [hA']; simp only [List.mem_append, List.mem_cons] at h ⊢; tauto, fun e => ?_⟩
      exact (List.nodup_cons.mp ndrC').1 (e ▸ h)
    · rintro ⟨h, e⟩
      rw [hA'] at h
      simp only [List.mem_append, List.mem_cons] at h ⊢
      tauto
  have pxsC : ∀ x ∈ xs, p x ∈ B' ++ A' := fun x hx' =>
    (memC (p x)).mpr ⟨xsC x hx', fun e => hne (hp.injective e ▸ hx')⟩
  have loopW : ∀ x ∈ (B ++ A) ++ (B' ++ A'), p x ∈ (B ++ A) ++ (B' ++ A') := by
    intro x hx'
    rcases List.mem_append.mp hx' with hxO | hxC
    · obtain ⟨hxr, hxa⟩ := (memO x).mp hxO
      have hxL : x ∈ labO.flatten := inO x hxr
      by_cases hpO : p x ∈ labO.flatten
      · refine List.mem_append_left _ ((memO (p x)).mpr ⟨clO x hxr hpO, fun e => ?_⟩)
        exact dis x hxL (by rw [show x = p xa by rw [← e, hp x]]; exact ha')
      · have hpC : p x ∈ labC.flatten := by
          rcases List.mem_append.mp (mate x (List.mem_append_left _ hxL)) with h | h
          · exact absurd h hpO
          · exact h
        rcases leads x hxL hpC with e | hxs'
        · exact absurd e hxa
        · exact List.mem_append_right _ (pxsC x hxs')
    · obtain ⟨hxr, hxa⟩ := (memC x).mp hxC
      have hxK : x ∈ KC.flatten := inC x hxr
      by_cases hpK : p x ∈ KC.flatten
      · refine List.mem_append_right _ ((memC (p x)).mpr ⟨clC x hxr hpK, fun e => ?_⟩)
        exact dis xa ha (by rw [← hp.injective e]; exact subK x hxK)
      · have hpO : p x ∈ labO.flatten := by
          rcases List.mem_append.mp (mate x (List.mem_append_right _ (subK x hxK))) with h | h
          · exact h
          · exfalso
            obtain ⟨s, hs, hxs⟩ := List.mem_flatten.mp hxK
            obtain ⟨t, ht, hpxt⟩ := List.mem_flatten.mp h
            have hPs := ((memK s).mp hs).2
            exact hpK (List.mem_flatten.mpr ⟨t, (memK t).mpr ⟨ht, hPs.tail ⟨((memK s).mp hs).1, ht, x, hxs, hpxt⟩⟩,
              hpxt⟩)
        rcases leads (p x) hpO (by rw [hp x]; exact subK x hxK) with e | hxs'
        · exact absurd (show x = p xa by rw [← e, hp x]) hxa
        · exact List.mem_append_left _ ((memO (p x)).mpr ⟨xsO (p x) hxs', fun e => hne (e ▸ hxs')⟩)
  have loops : ∀ s ∈ ((B ++ A) ++ (B' ++ A')) :: rest', ∀ x ∈ s, p x ∈ s := by
    intro s hs x hx'
    rcases List.mem_cons.mp hs with rfl | hs
    · exact loopW x hx'
    · have hxR : x ∈ rest'.flatten := List.mem_flatten.mpr ⟨s, hs, hx'⟩
      exact lpR s hs x hx' (clR x hxR (closedR x (inR x hxR)))
  have nc := RowsPlanar.noncrossing pl₂ loops _ List.mem_cons_self
  -- the row of the disk: no pair around a lead
  have around : ∀ y, ∀ x ∈ xs, ¬ [y, x, p y] <+ B ++ A := fun y x hx' sub =>
    nc y x (sub.append (List.singleton_sublist.mpr (pxsC x hx')))
  have ncO : ChordWordNoncrossing p (xa :: (B ++ A)) := by
    intro a b sub
    rcases List.sublist_cons_iff.mp sub with sub | ⟨r, e, sub⟩
    · exact nc a b (sub.trans (List.sublist_append_left _ _))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact hpaO (inO _ ((memO _).mp (sub.subset (by simp))).1)
  have leadO : ∀ f ∈ B ++ A, p f ∉ xa :: (B ++ A) → f ∈ xs := by
    intro f hf hpf
    obtain ⟨hfr, hfa⟩ := (memO f).mp hf
    have hfL := inO f hfr
    have hpfO : p f ∉ labO.flatten := fun h => hpf (List.mem_cons_of_mem _ ((memO (p f)).mpr
      ⟨clO f hfr h, fun e => dis f hfL (by rw [show f = p xa by rw [← e, hp f]]; exact ha')⟩))
    have hpfC : p f ∈ labC.flatten := by
      rcases List.mem_append.mp (mate f (List.mem_append_left _ hfL)) with h | h
      · exact absurd h hpfO
      · exact h
    rcases leads f hfL hpfC with e | h
    · exact absurd e hfa
    · exact h
  have opO : ∀ y f, p f ∉ xa :: (B ++ A) → ¬ [y, f, p y] <+ xa :: (B ++ A) := by
    intro y f hf sub
    rcases List.mem_cons.mp (sub.subset (show f ∈ [y, f, p y] by simp)) with rfl | hfBA
    · rcases List.sublist_cons_iff.mp sub with sub | ⟨r, e, sub⟩
      · exact (List.nodup_cons.mp ndrO').1 (sub.subset (by simp))
      · obtain ⟨-, rfl⟩ := List.cons.inj e
        exact (List.nodup_cons.mp ndrO').1 (sub.subset (by simp))
    · have hfx := leadO f hfBA hf
      rcases List.sublist_cons_iff.mp sub with sub | ⟨r, e, sub⟩
      · exact around y f hfx sub
      · obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact hpaO (inO _ ((memO _).mp (sub.subset (by simp))).1)
  have g₃ := LabelSteps.free_row hp hfree (xa :: (B ++ A)) ndrO' ncO opO
  have filt : ((xa :: (B ++ A)).filter fun f => p f ∉ xa :: (B ++ A)) = xa :: xs := by
    have hxa : (fun f => decide (p f ∉ xa :: (B ++ A))) xa = true := by
      show decide (p xa ∉ xa :: (B ++ A)) = true
      simp only [decide_eq_true_eq]
      exact fun h => hpaO (by
        rcases List.mem_cons.mp h with e | h
        · exact absurd e (hfree xa)
        · exact inO _ ((memO _).mp h).1)
    rw [List.filter_cons_of_pos (p := fun f => decide (p f ∉ xa :: (B ++ A))) (a := xa) hxa]
    congr 1
    refine eq_of_mem_iff_of_length_le_one ((List.nodup_cons.mp ndrO').2.filter _) hxs fun y => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hy, hpy⟩
      exact leadO y hy hpy
    · intro hy
      refine ⟨(memO y).mpr ⟨xsO y hy, fun e => hne (e ▸ hy)⟩, fun h => ?_⟩
      have hpyO : p y ∈ rO := by
        rcases List.mem_cons.mp h with e | h
        · rw [e]; exact xaO
        · exact ((memO _).mp h).1
      exact dis _ (inO _ hpyO) (hx y hy).2
  rw [filt] at g₃
  exact sO.trans (.rotate rO (xa :: (B ++ A)) [] _
    ⟨A.length, by rw [hA]; exact List.rotate_append_length_eq A (xa :: B)⟩ g₃)

end SymPlGH.Source.MapCode
