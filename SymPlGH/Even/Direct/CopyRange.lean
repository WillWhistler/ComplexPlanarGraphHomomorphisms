module

public import SymPlGH.Even.Direct.RailCoordsOf

/-!
# COPY of a strand is placed on the ranges

Theorem 14.1 (COPY of a physical strand), Lemma 14.7. In the coordinates of the
table with the strands, the unit state of a strand (`unitRange`) and its duplication (`dupRange`) are placed on the
ranges; so COPY of the strand with any number of legs, read on the dual strand letters, is placed on the ranges
(`copyRange`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  {ι : P.field.K →+* K'} {T : ReplayTable K'} {fine : ℕ → List Bool}
  {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'} {current : ℕ → List R.PortCurrent}

omit [StarRing K'] in
/-- Summing the indicator of strand colours over `a` gives the indicator of the shore of `y`. -/
theorem sum_strandColour_single (s : Bool) (y : Fin q ⊕ Fin q) :
    (∑ a : Fin q, (if y = strandColour s a then (1 : K') else 0)) = if shoreSide y = s then 1 else 0 := by
  by_cases hs : shoreSide y = s
  · obtain ⟨b, rfl⟩ : ∃ b : Fin q, y = strandColour s b := by
      rcases y with a | a <;> cases s <;> simp [shoreSide] at hs <;> exact ⟨a, rfl⟩
    rw [Finset.sum_eq_single b (fun a _ hab => by
      have : ¬ strandColour s b = strandColour s a := fun h => hab (by
        cases s <;> simpa [strandColour] using h.symm)
      simp [this]) (by simp)]
    simp [hs]
  · have hz : ∀ a : Fin q, ¬ y = strandColour s a := fun a h => hs (by subst h; cases s <;> rfl)
    simp [hz, hs]

/-- **The unit state of a strand is placed on the ranges** (Theorem 14.1): its coordinate is `1` at every colour. -/
theorem unitRange (hLR : T.L.strandL ≠ T.L.strandR) (hq : T.q = q) (s : Bool)
    (unit : ∃ (G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => s) 0 0) (c : P.field.K),
      c ≠ 0 ∧ ∀ y x, G.table y x = if shoreSide (y 0) = s then c else 0) :
    RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim
      [] [(T.L.strand s, false)] (fun _ _ => 1) := by
  obtain ⟨G, c, hc, hG⟩ := unit
  have hd : T.alphabet.dim (T.L.strand s) = q := by rw [← hq]; exact T.dim_strand s
  have pm := PlacedMap.of_ofFn (ι := ι) G (ι c) ((map_ne_zero ι).mpr hc)
    (rangeKernel (tableRailFine T.L fine) (tableRailEmbed T.L embed) T.alphabet.dim [] [(T.L.strand s, false)]
      (fun _ _ => 1)) (fun y z => by
    have hz : z = Fin.elim0 := funext fun k => k.elim0
    subst hz
    rw [hG]
    have ey : List.ofFn y = [y 0] := by simp
    unfold rangeKernel
    have sF : orFine (tableRailFine T.L fine) (T.L.strand s, false) = [s] := by
      simp [orFine, tableRailFine_strand T.L fine hLR]
    simp only [ey, List.ofFn_zero, sumOver, wordEmbed, orEmbed, Bool.false_eq_true, ite_false, mul_one, star_one, sF,
      List.length_singleton, List.take_one, List.drop_one, List.head?_cons, List.tail_cons, Option.toList_some]
    have hs : ∑ i : Fin (T.alphabet.dim (T.L.strand s, false).1), tableRailEmbed T.L embed (T.L.strand s) i.val [y 0] =
        ∑ i : Fin q, tableRailEmbed T.L embed (T.L.strand s) i.val [y 0] :=
      Fintype.sum_equiv (finCongr hd) _ _ (fun _ => rfl)
    rw [hs]
    simp only [tableRailEmbed_strand_singleton hLR, Fin.is_lt, dite_true, Fin.eta]
    rw [sum_strandColour_single]
    split_ifs <;> simp)
  have e1 : List.ofFn (Fin.elim0 : Fin 0 → Bool) = wordFine (tableRailFine T.L fine) [] := rfl
  have e2 : List.ofFn (fun _ : Fin 1 => s) = wordFine (tableRailFine T.L fine) [(T.L.strand s, false)] := by
    simp [wordFine, orFine, tableRailFine_strand T.L fine hLR]
  have e3 : List.ofFn (0 : Fin 0 → R.PortCurrent) = wordCurrent R (tableRailCurrent R T.L current) [] := rfl
  have e4 : List.ofFn (0 : Fin 1 → R.PortCurrent) =
      wordCurrent R (tableRailCurrent R T.L current) [(T.L.strand s, false)] := by
    simp [wordCurrent, orCurrent, tableRailCurrent_strand T.L current]
  unfold RangeMap
  rw [← e1, ← e2, ← e3, ← e4]
  exact pm

omit [StarRing K'] in
/-- Summing the triple indicator of strand colours over `a` gives the indicator of three equal
colours on the shore. -/
theorem sum_strandColour_triple (s : Bool) (y y' z : Fin q ⊕ Fin q) :
    (∑ a : Fin q, (if y = strandColour s a then (1 : K') else 0) * (if y' = strandColour s a then 1 else 0) *
      (if z = strandColour s a then 1 else 0)) = if y = z ∧ y' = z ∧ shoreSide z = s then 1 else 0 := by
  by_cases hs : shoreSide z = s
  · obtain ⟨b, rfl⟩ : ∃ b : Fin q, z = strandColour s b := by
      rcases z with a | a <;> cases s <;> simp [shoreSide] at hs <;> exact ⟨a, rfl⟩
    rw [Finset.sum_eq_single b (fun a _ hab => by
      have : ¬ strandColour s b = strandColour s a := fun h => hab (by
        cases s <;> simpa [strandColour] using h.symm)
      simp [this]) (by simp)]
    by_cases hy : y = strandColour s b <;> by_cases hy' : y' = strandColour s b <;> simp [hy, hy', hs]
  · have hz : ∀ a : Fin q, ¬ z = strandColour s a := fun a h => hs (by subst h; cases s <;> rfl)
    simp [hz, hs]

/-- **The duplication of a strand is placed on the ranges** (Theorem 14.1): its coordinate matrix sends a colour to the
pair of that colour. -/
theorem dupRange (hLR : T.L.strandL ≠ T.L.strandR) (hq : T.q = q) (s : Bool)
    (dup : ∃ (G : MarkedRectangularOperator R (fun _ : Fin 1 => s) (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s))
        0 (Fin.append (0 : Fin 1 → R.PortCurrent) 0)) (c : P.field.K), c ≠ 0 ∧
      ∀ y x, G.table y x = if y 0 = x 0 ∧ y 1 = x 0 ∧ shoreSide (x 0) = s then c else 0) :
    RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim
      [(T.L.strand s, false)] [(T.L.strand s, false), (T.L.strand s, false)]
      (fun o i => if o = i ++ i then 1 else 0) := by
  obtain ⟨G, c, hc, hG⟩ := dup
  have hd : T.alphabet.dim (T.L.strand s) = q := by rw [← hq]; exact T.dim_strand s
  have sF : orFine (tableRailFine T.L fine) (T.L.strand s, false) = [s] := by
    simp [orFine, tableRailFine_strand T.L fine hLR]
  have e1 : ∀ (i : ℕ) (c' : Fin q ⊕ Fin q), wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed)
      [(T.L.strand s, false)] [i] [c'] = tableRailEmbed T.L embed (T.L.strand s) i [c'] := by
    intro i c'
    simp [wordEmbed, orEmbed, sF]
  have e2 : ∀ (i j : ℕ) (c' c'' : Fin q ⊕ Fin q), wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed)
      [(T.L.strand s, false), (T.L.strand s, false)] [i, j] [c', c''] =
        tableRailEmbed T.L embed (T.L.strand s) i [c'] * tableRailEmbed T.L embed (T.L.strand s) j [c''] := by
    intro i j c' c''
    simp [wordEmbed, orEmbed, sF]
  have reidx : ∀ f : ℕ → K', ∑ i : Fin (T.alphabet.dim (T.L.strand s, false).1), f i.val = ∑ i : Fin q, f i.val :=
    fun f => Fintype.sum_equiv (finCongr hd) _ _ (fun _ => rfl)
  have pm := PlacedMap.of_ofFn (ι := ι) G (ι c) ((map_ne_zero ι).mpr hc)
    (rangeKernel (tableRailFine T.L fine) (tableRailEmbed T.L embed) T.alphabet.dim [(T.L.strand s, false)]
      [(T.L.strand s, false), (T.L.strand s, false)] (fun o i => if o = i ++ i then 1 else 0)) (fun y z => by
    rw [hG]
    have ey : List.ofFn y = [y 0, y 1] := by simp [List.ofFn_succ]
    have ez : List.ofFn z = [z 0] := by simp
    unfold rangeKernel
    simp only [ey, ez, sumOver, e1, e2]
    have key : ∀ i j k : Fin (T.alphabet.dim (T.L.strand s, false).1),
        (tableRailEmbed T.L embed (T.L.strand s) i.val [y 0] * tableRailEmbed T.L embed (T.L.strand s) j.val [y 1] *
          if [i.val, j.val] = [k.val] ++ [k.val] then (1 : K') else 0) *
            star (tableRailEmbed T.L embed (T.L.strand s) k.val [z 0]) =
          if i = k ∧ j = k then tableRailEmbed T.L embed (T.L.strand s) k.val [y 0] *
            tableRailEmbed T.L embed (T.L.strand s) k.val [y 1] *
              star (tableRailEmbed T.L embed (T.L.strand s) k.val [z 0]) else 0 := by
      intro i j k
      by_cases h : i = k ∧ j = k
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · have h' : ¬ (i.val = k.val ∧ j.val = k.val) := fun e => h ⟨Fin.ext e.1, Fin.ext e.2⟩
        simp [h, h']
    simp only [key]
    have inner : ∀ i j : Fin (T.alphabet.dim (T.L.strand s, false).1),
        (∑ k : Fin (T.alphabet.dim (T.L.strand s, false).1), if i = k ∧ j = k then
          tableRailEmbed T.L embed (T.L.strand s) k.val [y 0] * tableRailEmbed T.L embed (T.L.strand s) k.val [y 1] *
            star (tableRailEmbed T.L embed (T.L.strand s) k.val [z 0]) else 0) =
          if i = j then tableRailEmbed T.L embed (T.L.strand s) i.val [y 0] *
            tableRailEmbed T.L embed (T.L.strand s) i.val [y 1] *
              star (tableRailEmbed T.L embed (T.L.strand s) i.val [z 0]) else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        simp
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
        exact Finset.sum_eq_zero fun k _ => by
          have : ¬ (i = k ∧ j = k) := fun e => hij (e.1.trans e.2.symm)
          rw [ite_eq_right_iff.mpr (fun h => absurd h this)]
    simp only [inner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [reidx (fun k => tableRailEmbed T.L embed (T.L.strand s) k [y 0] *
      tableRailEmbed T.L embed (T.L.strand s) k [y 1] * star (tableRailEmbed T.L embed (T.L.strand s) k [z 0]))]
    simp only [tableRailEmbed_strand_singleton hLR, Fin.is_lt, dite_true, Fin.eta, apply_ite star, star_one, star_zero]
    rw [sum_strandColour_triple]
    split_ifs <;> simp)
  have e1 : List.ofFn (fun _ : Fin 1 => s) = wordFine (tableRailFine T.L fine) [(T.L.strand s, false)] := by
    simp [wordFine, sF]
  have e2 : List.ofFn (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) =
      wordFine (tableRailFine T.L fine) [(T.L.strand s, false), (T.L.strand s, false)] := by
    rw [List.ofFn_fin_append]
    simp [wordFine, sF]
  have e3 : List.ofFn (0 : Fin 1 → R.PortCurrent) =
      wordCurrent R (tableRailCurrent R T.L current) [(T.L.strand s, false)] := by
    simp [wordCurrent, orCurrent, tableRailCurrent_strand T.L current]
  have e4 : List.ofFn (Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent)) =
      wordCurrent R (tableRailCurrent R T.L current) [(T.L.strand s, false), (T.L.strand s, false)] := by
    rw [List.ofFn_fin_append]
    simp [wordCurrent, orCurrent, tableRailCurrent_strand T.L current]
  unfold RangeMap
  rw [← e1, ← e2, ← e3, ← e4]
  exact pm

/-- A list headed by `a, b` is constant exactly when `a = b` and the tail is constant. -/
theorem allEqual_cons_cons_iff (a b : ℕ) (r : List ℕ) : AllEqual (a :: b :: r) ↔ a = b ∧ AllEqual (b :: r) := by
  unfold AllEqual
  constructor
  · intro h
    exact ⟨h a (by simp) b (by simp), fun x hx y hy => h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩
  · rintro ⟨rfl, h⟩ x hx y hy
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · exact h _ (by simp) _ hy
    · exact h _ hx _ (by simp)
    · exact h _ hx _ hy

/-- COPY of a strand with `k + 1` legs on the strand letter is placed on the ranges. -/
theorem copy_range_aux (hLR : T.L.strandL ≠ T.L.strandR) (hq : T.q = q) (s : Bool)
    (unit : ∃ (G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => s) 0 0) (c : P.field.K),
      c ≠ 0 ∧ ∀ y x, G.table y x = if shoreSide (y 0) = s then c else 0)
    (dup : ∃ (G : MarkedRectangularOperator R (fun _ : Fin 1 => s) (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s))
        0 (Fin.append (0 : Fin 1 → R.PortCurrent) 0)) (c : P.field.K), c ≠ 0 ∧
      ∀ y x, G.table y x = if y 0 = x 0 ∧ y 1 = x 0 ∧ shoreSide (x 0) = s then c else 0)
    (letters : List ℕ) (hc : RailCoords R ι T fine embed current letters) :
    ∀ k : ℕ, RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
      T.alphabet.dim [] (List.replicate (k + 1) (T.L.strand s, false)) (fun o _ => if AllEqual o then 1 else 0)
  | 0 => (unitRange hLR hq s unit).congr_valid fun o i vo _ => by
      obtain ⟨a, rfl⟩ : ∃ a, o = [a] := by
        rcases vo with _ | ⟨_, _ | _⟩
        exact ⟨_, rfl⟩
      simp [AllEqual]
  | k + 1 => by
      have hA := hc.strand s
      have lA : ∀ a ∈ [(T.L.strand s, false)], a.1 ∈ letters := by simpa using hA
      have lAA : ∀ a ∈ [(T.L.strand s, false), (T.L.strand s, false)], a.1 ∈ letters := by simp [hA]
      have lR : ∀ a ∈ List.replicate k (T.L.strand s, false), a.1 ∈ letters := by
        intro a ha; rw [List.eq_of_mem_replicate ha]; exact hA
      have Par := RangeMap.parallel hc.currentLength lA lAA lR lR (dupRange hLR hq s dup)
        (RangeMap.projector hc.empty hc.currentLength hc.projection _ lR)
      have S := RangeMap.series hc.iso (V := [(T.L.strand s, false)] ++ List.replicate k (T.L.strand s, false))
        (fun a ha => by
          rcases List.mem_append.mp ha with h | h
          exacts [lA a h, lR a h]) (copy_range_aux hLR hq s unit dup letters hc k) Par
      refine S.congr_valid fun o i vo vi => ?_
      have hi : i = [] := by cases vi; rfl
      subst hi
      obtain ⟨a, b, r, rfl, ha, hb, vr⟩ : ∃ a b r, o = a :: b :: r ∧ a < T.alphabet.dim (T.L.strand s) ∧
          b < T.alphabet.dim (T.L.strand s) ∧ Valid T.alphabet.dim (List.replicate k (T.L.strand s, false)) r := by
        rcases vo with _ | ⟨h1, _ | ⟨h2, h3⟩⟩
        exact ⟨_, _, _, rfl, h1, h2, h3⟩
      simp only [List.singleton_append, sumOver, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero, List.length_cons, List.length_nil]
      have step : ∀ x : Fin (T.alphabet.dim (T.L.strand s, false).1),
          (sumOver T.alphabet.dim (List.replicate k (T.L.strand s, false)) fun l =>
            ((if [a, b] = [x.val, x.val] then (1 : K') else 0) * if r = l then 1 else 0) *
              if AllEqual (x.val :: l) then 1 else 0) =
            (if [a, b] = [x.val, x.val] then 1 else 0) * if AllEqual (x.val :: r) then 1 else 0 := fun x => by
        rw [← MagicBlocks.sumOver_delta _ _ r vr (fun l => (if [a, b] = [x.val, x.val] then (1 : K') else 0) *
          (if AllEqual (x.val :: l) then 1 else 0))]
        exact sumOver_congr _ _ fun l _ => by ring
      refine (Finset.sum_congr rfl fun x _ => step x).trans ?_
      rw [Finset.sum_eq_single ⟨a, ha⟩ (fun x _ hx => by
        have : ¬ [a, b] = [x.val, x.val] := fun e => hx (Fin.ext (by simp at e; exact e.1.symm))
        simp [this]) (by simp)]
      by_cases hab : a = b
      · subst hab; simp [allEqual_cons_cons_iff]
      · have : ¬ [a, b] = [a, a] := fun e => hab (by simp at e; exact e.symm)
        simp [this, allEqual_cons_cons_iff, hab]

/-- Pointwise related entries give pointwise related replicated lists. -/
theorem forall₂_replicate {α β : Type} {r : α → β → Prop} {a : α} {b : β} (h : r a b) :
    ∀ n, List.Forall₂ r (List.replicate n a) (List.replicate n b)
  | 0 => List.Forall₂.nil
  | n + 1 => List.Forall₂.cons h (forall₂_replicate h n)

/-- **COPY of a strand is placed on the ranges** (Section 14): with any number of legs, read on the dual strand
letters. -/
theorem copyRange (hLR : T.L.strandL ≠ T.L.strandR) (hq : T.q = q) (s : Bool)
    (unit : ∃ (G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => s) 0 0) (c : P.field.K),
      c ≠ 0 ∧ ∀ y x, G.table y x = if shoreSide (y 0) = s then c else 0)
    (dup : ∃ (G : MarkedRectangularOperator R (fun _ : Fin 1 => s) (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s))
        0 (Fin.append (0 : Fin 1 → R.PortCurrent) 0)) (c : P.field.K), c ≠ 0 ∧
      ∀ y x, G.table y x = if y 0 = x 0 ∧ y 1 = x 0 ∧ shoreSide (x 0) = s then c else 0)
    (letters : List ℕ) (hc : RailCoords R ι T fine embed current letters) (n : ℕ) :
    RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim
      [] (List.replicate n (T.L.strand s, true))
      (T.alphabet.coupon T.L.copy [] (List.replicate n (T.L.strand s, true))) := by
  cases n with
  | zero =>
      refine (RangeMap.projector hc.empty hc.currentLength hc.projection [] (by simp)).congr_valid
        fun o i vo vi => ?_
      cases vo; cases vi
      simp [ReplayTable.alphabet_coupon_copy, AllEqual]
  | succ k =>
      have flip := strand_samePhysical (fine := fine) (embed := embed) (current := current) hLR s
      have flip' : SamePhysical R (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
          (T.L.strand s, false) (T.L.strand s, true) :=
        ⟨flip.1.symm, flip.2.1.symm, flip.2.2.1.symm, fun j c => (flip.2.2.2 j c).symm⟩
      refine (RangeMap.congr_same List.Forall₂.nil (forall₂_replicate flip' (k + 1))
        (copy_range_aux hLR hq s unit dup letters hc k)).congr_valid fun o i _ vi => ?_
      cases vi
      simp [ReplayTable.alphabet_coupon_copy]

end SymPlGH.Record.Direct
