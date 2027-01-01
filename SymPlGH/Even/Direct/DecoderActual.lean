module

public import SymPlGH.Even.Direct.ChartActual
public import SymPlGH.Even.Direct.Route.RouteCopyWire
public import SymPlGH.Even.Direct.ShoreUnitState

/-!
# The decoder of a current is the bent duplication of the strand

Lemma 14.20 (`d_M = diag j_M`, the genuine adjoint of the COPY diagonal read on
the current), Theorem 14.1 ( COPY of a strand), Theorem 14.1. The duplication of the strand of the
shore `s` (one input, two outputs, a nonzero scalar when the three legs carry one colour of the shore), with its
input bent to the right of its outputs, is a placed state on three ports of the shore. Read on the word
`[(n, true), (A_s, false)]` of the decoder of an old letter `n` on two ports of the shore, its entry at `[a, i]` is a
nonzero multiple of the coordinate `a` of the letter at the diagonal colouring `(i, i)`
(`decoder_actual_of_dup`). Read on `[A_s]`, the placed unit state of the shore has the entry `1`
(`unitDecoder_actual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)
  {K' : Type} [Field K'] [StarRing K'] (ι : P.field.K →+* K')

local notation "Colour" => Fin q ⊕ Fin q

/-- The word embedding of a decoder label with doubled fine word is the bent duplication of the
strand. -/
theorem wordEmbed_decoder (Lb : PhysicalLabels) (fine : ℕ → List Bool) (embed : ℕ → ℕ → List Colour → K') (n : ℕ)
    (s : Bool) (hfine : fine n = [s, s]) (hn : n ≠ Lb.strandL ∧ n ≠ Lb.strandR) (hLR : Lb.strandL ≠ Lb.strandR)
    (a i : ℕ) (c0 c1 c2 : Colour) :
    wordEmbed (tableRailFine Lb fine) (tableRailEmbed Lb embed) [(n, true), (Lb.strand s, false)] [a, i]
        [c0, c1, c2] =
      star (embed n a [c1, c0]) * ((if ∃ h : i < q, [c2] = [strandColour s ⟨i, h⟩] then (1 : K') else 0) * 1) := by
  have hs : tableRailFine Lb fine (Lb.strand s) = [s] := by
    cases s <;> simp [tableRailFine, PhysicalLabels.strand, Ne.symm hLR]
  have hnf : tableRailFine Lb fine n = [s, s] := by simp [tableRailFine, hn.1, hn.2, hfine]
  have he : ∀ j w, tableRailEmbed Lb embed (Lb.strand s) j w =
      if ∃ h : j < q, w = [strandColour s ⟨j, h⟩] then 1 else 0 := by
    intro j w
    cases s <;> simp [tableRailEmbed, PhysicalLabels.strand, Ne.symm hLR]
  have hne : tableRailEmbed Lb embed n = embed n := by
    funext j w; simp [tableRailEmbed, hn.1, hn.2]
  simp only [wordEmbed, orFine, orEmbed, ite_true, Bool.false_eq_true, ite_false, hnf, hs, he, hne,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  rfl

/-- **The decoder of an old letter is the bent duplication** (Theorem 14.1 and Lemma 14.20): from a
duplication of the strand of
the shore `s`, a placed state on the decoder word `[(n, true), (A_s, false)]` whose compression at `[a, i]` is a
nonzero multiple of `n_a(i, i)`. -/
theorem decoder_actual_of_dup (T : ReplayTable K') (fine : ℕ → List Bool) (embed : ℕ → ℕ → List Colour → K')
    (current : ℕ → List R.PortCurrent) (n : ℕ) (s : Bool)
    (hfine : fine n = [s, s]) (hcur : current n = [0, 0]) (hn : n ≠ T.L.strandL ∧ n ≠ T.L.strandR)
    (hLR : T.L.strandL ≠ T.L.strandR)
    (dup : ∃ (G : MarkedRectangularOperator R (fun _ : Fin 1 => s)
        (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) 0 (Fin.append (0 : Fin 1 → R.PortCurrent) 0))
      (c0 : P.field.K), c0 ≠ 0 ∧ ∀ y x, G.table y x = if y 0 = x 0 ∧ y 1 = x 0 ∧ shoreSide (x 0) = s then c0 else 0) :
    ∃ (G : MarkedRectangularOperator R (wordFine (tableRailFine T.L fine) []).get
        (wordFine (tableRailFine T.L fine) [(n, true), (T.L.strand s, false)]).get
        (currentAt R (wordCurrent R (tableRailCurrent R T.L current) []))
        (currentAt R (wordCurrent R (tableRailCurrent R T.L current) [(n, true), (T.L.strand s, false)])))
      (c : K'), c ≠ 0 ∧ ∀ (a : ℕ) (i : Fin q),
        embed n a [strandColour s i, strandColour s i] =
          c * compress ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) []
            [(n, true), (T.L.strand s, false)] G.table [a, i.val] [] := by
  obtain ⟨D0, c0, hc0, hD0⟩ := dup
  let B := D0.bendInput
  have hs : tableRailFine T.L fine (T.L.strand s) = [s] := by
    cases s <;> simp [tableRailFine, PhysicalLabels.strand, Ne.symm hLR]
  have hnf : tableRailFine T.L fine n = [s, s] := by simp [tableRailFine, hn.1, hn.2, hfine]
  have hw : wordFine (tableRailFine T.L fine) [(n, true), (T.L.strand s, false)] = [s, s, s] := by
    simp only [wordFine, List.flatMap_cons, List.flatMap_nil, orFine, ite_true, Bool.false_eq_true, ite_false, hnf,
      hs, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.append_nil]
    rfl
  have hcs : tableRailCurrent R T.L current (T.L.strand s) = [0] := by
    cases s <;> simp [tableRailCurrent, PhysicalLabels.strand]
  have hnc : tableRailCurrent R T.L current n = [0, 0] := by simp [tableRailCurrent, hn.1, hn.2, hcur]
  have hcw : wordCurrent R (tableRailCurrent R T.L current) [(n, true), (T.L.strand s, false)] = [0, 0, 0] := by
    simp only [wordCurrent, List.flatMap_cons, List.flatMap_nil, orCurrent, ite_true, Bool.false_eq_true, ite_false,
      hnc, hcs, List.map_cons, List.map_nil, neg_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.append_nil]
    rfl
  have k : (wordFine (tableRailFine T.L fine) [(n, true), (T.L.strand s, false)]).length = (1 + 1) + 1 := by
    rw [hw]; rfl
  have m : (wordFine (tableRailFine T.L fine) []).length = 0 := rfl
  have constApp : Fin.append (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) ((fun _ : Fin 1 => s) ∘ Fin.rev)
      = fun _ => s := by
    funext j; fin_cases j <;> rfl
  have zeroApp : Fin.append (Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent))
      (fun i : Fin 1 => -(0 : Fin 1 → R.PortCurrent) i.rev) = (0 : Fin ((1 + 1) + 1) → R.PortCurrent) := by
    have hg : (fun i : Fin 1 => -(0 : Fin 1 → R.PortCurrent) i.rev) = 0 := funext fun i => by simp
    rw [hg]; funext j; fin_cases j <;> rfl
  have hwget : ∀ i, (wordFine (tableRailFine T.L fine) [(n, true), (T.L.strand s, false)]).get i = s := fun i => by
    have hall : ∀ b ∈ wordFine (tableRailFine T.L fine) [(n, true), (T.L.strand s, false)], b = s := by
      rw [hw]; simp
    exact hall _ (List.get_mem _ i)
  have hcget : ∀ i : Fin (wordFine (tableRailFine T.L fine) [(n, true), (T.L.strand s, false)]).length,
      currentAt R (wordCurrent R (tableRailCurrent R T.L current) [(n, true), (T.L.strand s, false)]) i = 0 :=
    fun i => by
      have h3 : i.val < 3 := lt_of_lt_of_eq i.isLt k
      simp only [currentAt, hcw]
      interval_cases (i.val) <;> rfl
  let G3 : MarkedRectangularOperator R (wordFine (tableRailFine T.L fine) []).get
      (wordFine (tableRailFine T.L fine) [(n, true), (T.L.strand s, false)]).get
      (currentAt R (wordCurrent R (tableRailCurrent R T.L current) []))
      (currentAt R (wordCurrent R (tableRailCurrent R T.L current) [(n, true), (T.L.strand s, false)])) :=
    recastOperator B m k (funext fun i => i.elim0) (by rw [constApp]; exact funext fun i => (hwget i).symm)
      (funext fun i => i.elim0) (by rw [zeroApp]; exact funext fun i => (hcget i).symm)
  have hι : ι c0 ≠ 0 := (map_ne_zero ι).mpr hc0
  refine ⟨G3, (ι c0)⁻¹, inv_ne_zero hι, fun a i => ?_⟩
  have hB : ∀ (a2 : Fin (1 + 1) → Colour) (b : Fin 1 → Colour), B.table (Fin.append a2 b) Fin.elim0 =
      if a2 0 = b 0 ∧ a2 1 = b 0 ∧ shoreSide (b 0) = s then c0 else 0 := by
    intro a2 b
    have e : Fin.append a2 b = Fin.append a2 ((b ∘ Fin.rev) ∘ Fin.rev) := by
      congr 1; funext j; simp [Fin.rev_rev]
    rw [e, MarkedRectangularOperator.table_bendInput, hD0]
    rfl
  have key : compress ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) []
      [(n, true), (T.L.strand s, false)] G3.table [a, i.val] [] =
      ι c0 * embed n a [strandColour s i, strandColour s i] := by
    unfold compress
    have hx0 : ∀ y, ∑ x0 : Fin (wordFine (tableRailFine T.L fine) []).length → Colour,
        star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed)
          [(n, true), (T.L.strand s, false)] [a, i.val] (List.ofFn y)) *
          ι (G3.table y x0) * wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [] [] (List.ofFn x0) =
        star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed)
          [(n, true), (T.L.strand s, false)] [a, i.val] (List.ofFn y)) *
          ι (B.table (y ∘ Fin.cast k.symm) Fin.elim0) := by
      intro y
      let x0 : Fin (wordFine (tableRailFine T.L fine) []).length → Colour := fun i => (Fin.cast m i).elim0
      have : Subsingleton (Fin (wordFine (tableRailFine T.L fine) []).length → Colour) :=
        ⟨fun a b => funext fun i => (Fin.cast m i).elim0⟩
      rw [Fintype.sum_subsingleton _ x0]
      rw [show G3.table y x0 = B.table (y ∘ Fin.cast k.symm) (x0 ∘ Fin.cast m.symm) from
        recastOperator_table B m k _ _ _ _ y x0]
      rw [show x0 ∘ Fin.cast m.symm = Fin.elim0 from funext fun i => i.elim0]
      have e0 : List.ofFn x0 = [] := List.ofFn_eq_nil_iff.mpr rfl
      rw [e0]
      simp [wordEmbed]
    rw [Finset.sum_congr rfl fun y _ => hx0 y]
    rw [Fintype.sum_equiv (Equiv.arrowCongr (finCongr k) (Equiv.refl Colour)) _
      (fun y' : Fin ((1 + 1) + 1) → Colour => star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed)
          [(n, true), (T.L.strand s, false)] [a, i.val] (List.ofFn y')) *
          ι (B.table y' Fin.elim0)) (fun y => by
        rw [List.ofFn_congr k y]
        rfl)]
    rw [← (Fin.appendEquiv (1 + 1) 1).sum_comp, Fintype.sum_prod_type]
    have hof : ∀ (a2 : Fin (1 + 1) → Colour) (b : Fin 1 → Colour),
        List.ofFn (Fin.append a2 b) = [a2 0, a2 1, b 0] := by
      intro a2 b; rw [List.ofFn_fin_append]; simp [List.ofFn_succ]
    have hterm : ∀ (a2 : Fin (1 + 1) → Colour) (b : Fin 1 → Colour),
        star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed)
          [(n, true), (T.L.strand s, false)] [a, i.val] (List.ofFn ((Fin.appendEquiv (1 + 1) 1) (a2, b)))) *
          ι (B.table ((Fin.appendEquiv (1 + 1) 1) (a2, b)) Fin.elim0) =
        embed n a [a2 1, a2 0] * (if b 0 = strandColour s i then 1 else 0) *
          (if a2 0 = b 0 ∧ a2 1 = b 0 ∧ shoreSide (b 0) = s then ι c0 else 0) := by
      intro a2 b
      rw [show (Fin.appendEquiv (1 + 1) 1) (a2, b) = Fin.append a2 b from rfl, hof, hB,
        wordEmbed_decoder T.L fine embed n s hfine hn hLR]
      have hr : (if ∃ h : i.val < q, [b 0] = [strandColour s ⟨i.val, h⟩] then (1 : K') else 0) =
          if b 0 = strandColour s i then 1 else 0 := by
        by_cases e : b 0 = strandColour s i <;> simp [e]
      rw [hr]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b _ => hterm a2 b]
    rw [Finset.sum_eq_single (fun _ : Fin (1 + 1) => strandColour s i)]
    · rw [Finset.sum_eq_single (fun _ : Fin 1 => strandColour s i)]
      · simp [shoreSide_strandColour]
        ring
      · intro b _ hb
        have : ¬ b 0 = strandColour s i := fun e => hb (funext fun j => by rw [Subsingleton.elim j 0, e])
        simp [this]
      · simp
    · intro a2 _ ha2
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases e : b 0 = strandColour s i
      · have : ¬ (a2 0 = b 0 ∧ a2 1 = b 0 ∧ shoreSide (b 0) = s) := by
          rintro ⟨h0, h1, -⟩
          apply ha2
          funext j; fin_cases j
          · simpa [e] using h0
          · simpa [e] using h1
        simp [this]
      · simp [e]
    · simp
  rw [key, ← mul_assoc, inv_mul_cancel₀ hι, one_mul]

/-- **The constant decoder is the unit state of the strand** (Section 14): a placed state on the word
`[A_s]` whose compression at `[i]` is the same nonzero scalar at every colour. -/
theorem unitDecoder_actual (T : ReplayTable K') (fine : ℕ → List Bool) (embed : ℕ → ℕ → List Colour → K')
    (current : ℕ → List R.PortCurrent) (s : Bool) (hLR : T.L.strandL ≠ T.L.strandR) :
    ∃ (G : MarkedRectangularOperator R (wordFine (tableRailFine T.L fine) []).get
        (wordFine (tableRailFine T.L fine) [(T.L.strand s, false)]).get
        (currentAt R (wordCurrent R (tableRailCurrent R T.L current) []))
        (currentAt R (wordCurrent R (tableRailCurrent R T.L current) [(T.L.strand s, false)])))
      (c : K'), c ≠ 0 ∧ ∀ i : Fin q,
        (1 : K') = c * compress ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) []
            [(T.L.strand s, false)] G.table [i.val] [] := by
  obtain ⟨U, c0, hc0, hU⟩ := shoreUnitGadget R s
  have hs : tableRailFine T.L fine (T.L.strand s) = [s] := by
    cases s <;> simp [tableRailFine, PhysicalLabels.strand, Ne.symm hLR]
  have hw : wordFine (tableRailFine T.L fine) [(T.L.strand s, false)] = [s] := by
    simp only [wordFine, List.flatMap_cons, List.flatMap_nil, orFine, Bool.false_eq_true, ite_false, hs,
      List.append_nil]
  have hcs : tableRailCurrent R T.L current (T.L.strand s) = [0] := by
    cases s <;> simp [tableRailCurrent, PhysicalLabels.strand]
  have hcw : wordCurrent R (tableRailCurrent R T.L current) [(T.L.strand s, false)] = [0] := by
    simp only [wordCurrent, List.flatMap_cons, List.flatMap_nil, orCurrent, Bool.false_eq_true, ite_false, hcs,
      List.append_nil]
  have k : (wordFine (tableRailFine T.L fine) [(T.L.strand s, false)]).length = 1 := by rw [hw]; rfl
  have m : (wordFine (tableRailFine T.L fine) []).length = 0 := rfl
  have hwget : ∀ i, (wordFine (tableRailFine T.L fine) [(T.L.strand s, false)]).get i = s := fun i => by
    have hall : ∀ b ∈ wordFine (tableRailFine T.L fine) [(T.L.strand s, false)], b = s := by rw [hw]; simp
    exact hall _ (List.get_mem _ i)
  have hcget : ∀ i : Fin (wordFine (tableRailFine T.L fine) [(T.L.strand s, false)]).length,
      currentAt R (wordCurrent R (tableRailCurrent R T.L current) [(T.L.strand s, false)]) i = 0 := fun i => by
    have h1 : i.val < 1 := lt_of_lt_of_eq i.isLt k
    simp only [currentAt, hcw]
    interval_cases (i.val); rfl
  let G : MarkedRectangularOperator R (wordFine (tableRailFine T.L fine) []).get
      (wordFine (tableRailFine T.L fine) [(T.L.strand s, false)]).get
      (currentAt R (wordCurrent R (tableRailCurrent R T.L current) []))
      (currentAt R (wordCurrent R (tableRailCurrent R T.L current) [(T.L.strand s, false)])) :=
    recastOperator U m k (funext fun i => i.elim0) (funext fun i => (hwget i).symm)
      (funext fun i => i.elim0) (funext fun i => (hcget i).symm)
  have hι : ι c0 ≠ 0 := (map_ne_zero ι).mpr hc0
  refine ⟨G, (ι c0)⁻¹, inv_ne_zero hι, fun i => ?_⟩
  have he : ∀ j w, tableRailEmbed T.L embed (T.L.strand s) j w =
      if ∃ h : j < q, w = [strandColour s ⟨j, h⟩] then 1 else 0 := by
    intro j w
    cases s <;> simp [tableRailEmbed, PhysicalLabels.strand, Ne.symm hLR]
  have key : compress ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) [] [(T.L.strand s, false)] G.table
      [i.val] [] = ι c0 := by
    unfold compress
    have hx0 : ∀ y, ∑ x0 : Fin (wordFine (tableRailFine T.L fine) []).length → Colour,
        star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(T.L.strand s, false)] [i.val]
          (List.ofFn y)) * ι (G.table y x0) *
          wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [] [] (List.ofFn x0) =
        star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(T.L.strand s, false)] [i.val]
          (List.ofFn y)) * ι (U.table (y ∘ Fin.cast k.symm) Fin.elim0) := by
      intro y
      let x0 : Fin (wordFine (tableRailFine T.L fine) []).length → Colour := fun i => (Fin.cast m i).elim0
      have : Subsingleton (Fin (wordFine (tableRailFine T.L fine) []).length → Colour) :=
        ⟨fun a b => funext fun i => (Fin.cast m i).elim0⟩
      rw [Fintype.sum_subsingleton _ x0]
      rw [show G.table y x0 = U.table (y ∘ Fin.cast k.symm) (x0 ∘ Fin.cast m.symm) from
        recastOperator_table U m k _ _ _ _ y x0]
      rw [show x0 ∘ Fin.cast m.symm = Fin.elim0 from funext fun i => i.elim0]
      have e0 : List.ofFn x0 = [] := List.ofFn_eq_nil_iff.mpr rfl
      rw [e0]
      simp [wordEmbed]
    rw [Finset.sum_congr rfl fun y _ => hx0 y]
    rw [Fintype.sum_equiv (Equiv.arrowCongr (finCongr k) (Equiv.refl Colour)) _
      (fun y' : Fin 1 → Colour => star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed)
          [(T.L.strand s, false)] [i.val] (List.ofFn y')) * ι (U.table y' Fin.elim0)) (fun y => by
        rw [List.ofFn_congr k y]
        rfl)]
    have hterm : ∀ y' : Fin 1 → Colour, star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed)
          [(T.L.strand s, false)] [i.val] (List.ofFn y')) * ι (U.table y' Fin.elim0) =
        if y' 0 = strandColour s i then ι c0 else 0 := by
      intro y'
      have hof : List.ofFn y' = [y' 0] := by simp [List.ofFn_succ]
      rw [hof, hU]
      simp only [wordEmbed, orFine, orEmbed, Bool.false_eq_true, ite_false, hs, he, List.length_singleton,
        List.take_one, List.drop_one, List.head?_cons, List.tail_cons]
      by_cases e : y' 0 = strandColour s i
      · simp [e, shoreSide_strandColour]
      · simp [e]
    rw [Finset.sum_congr rfl fun y' _ => hterm y']
    rw [Finset.sum_eq_single (fun _ : Fin 1 => strandColour s i)]
    · simp
    · intro b _ hb
      have : ¬ b 0 = strandColour s i := fun e => hb (funext fun j => by rw [Subsingleton.elim j 0, e])
      simp [this]
    · simp
  rw [key, inv_mul_cancel₀ hι]

end SymPlGH.Record.Direct
