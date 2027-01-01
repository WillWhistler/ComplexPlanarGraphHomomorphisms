module

public import SymPlGH.Even.Direct.ActualMaps
public import SymPlGH.Even.Direct.EntranceLetter
public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Even.Direct.Regions

/-!
# The chart of a current is the bent range projection of its letter

Lemma 14.22 (`J_ψ` is the genuine bend of the reader by the cup
and the trace pairing), Theorem 14.1 (every old letter is realised with its range projection),
Lemma 14.22 (Section 42). For an actual old letter `n` on two ports of the shore `s`, the range
projection of the letter, with its input bent to the right of its output, is a placed state on the word
`[(n, false), (A_s, true), (A_s, false)]`; read through the coordinates of the letter and the colour coordinates of
the strand, its entry at `[t, z, x]` is a nonzero multiple of `conj n_t(x, z)`, the conjugate coordinate `t` of the
letter at the colouring `(x, z)` (`chart_actual_of_projection`).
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
/-- The physical word of the chart of an old letter on two ports of the shore `s`. -/
theorem wordFine_chart (Lb : PhysicalLabels) (fine : ℕ → List Bool) (n : ℕ) (s : Bool) (hfine : fine n = [s, s])
    (hn : n ≠ Lb.strandL ∧ n ≠ Lb.strandR) (hLR : Lb.strandL ≠ Lb.strandR) :
    wordFine (tableRailFine Lb fine) [(n, false), (Lb.strand s, true), (Lb.strand s, false)] = [s, s, s, s] := by
  have hs : tableRailFine Lb fine (Lb.strand s) = [s] := by
    cases s <;> simp [tableRailFine, PhysicalLabels.strand, Ne.symm hLR]
  have hnf : tableRailFine Lb fine n = [s, s] := by simp [tableRailFine, hn.1, hn.2, hfine]
  simp only [wordFine, List.flatMap_cons, List.flatMap_nil, orFine, Bool.false_eq_true, ite_false, ite_true, hnf, hs,
    List.reverse_singleton, List.append_nil]
  rfl

/-- The current word of the chart of an old letter on two ports carrying the current `0`. -/
theorem wordCurrent_chart (Lb : PhysicalLabels) (current : ℕ → List R.PortCurrent) (n : ℕ) (s : Bool)
    (hcur : current n = [0, 0]) (hn : n ≠ Lb.strandL ∧ n ≠ Lb.strandR) :
    wordCurrent R (tableRailCurrent R Lb current) [(n, false), (Lb.strand s, true), (Lb.strand s, false)] =
      [0, 0, 0, 0] := by
  have hs : tableRailCurrent R Lb current (Lb.strand s) = [0] := by
    cases s <;> simp [tableRailCurrent, PhysicalLabels.strand]
  have hnc : tableRailCurrent R Lb current n = [0, 0] := by simp [tableRailCurrent, hn.1, hn.2, hcur]
  simp only [wordCurrent, List.flatMap_cons, List.flatMap_nil, orCurrent, Bool.false_eq_true, ite_false, ite_true,
    hnc, hs, List.map_cons, List.map_nil, neg_zero, List.reverse_singleton, List.append_nil]
  rfl

/-- The coordinates of the chart word: the coordinate `t` of the letter on the first two ports, the colours of the
strand on the last two. -/
theorem wordEmbed_chart (Lb : PhysicalLabels) (fine : ℕ → List Bool) (embed : ℕ → ℕ → List Colour → K') (n : ℕ)
    (s : Bool) (hfine : fine n = [s, s]) (hn : n ≠ Lb.strandL ∧ n ≠ Lb.strandR) (hLR : Lb.strandL ≠ Lb.strandR)
    (t z x : ℕ) (c0 c1 c2 c3 : Colour) :
    wordEmbed (tableRailFine Lb fine) (tableRailEmbed Lb embed) [(n, false), (Lb.strand s, true), (Lb.strand s, false)]
        [t, z, x] [c0, c1, c2, c3] =
      embed n t [c0, c1] * (star (if ∃ h : z < q, [c2] = [strandColour s ⟨z, h⟩] then (1 : K') else 0) *
        ((if ∃ h : x < q, [c3] = [strandColour s ⟨x, h⟩] then (1 : K') else 0) * 1)) := by
  have hs : tableRailFine Lb fine (Lb.strand s) = [s] := by
    cases s <;> simp [tableRailFine, PhysicalLabels.strand, Ne.symm hLR]
  have hnf : tableRailFine Lb fine n = [s, s] := by simp [tableRailFine, hn.1, hn.2, hfine]
  have he : ∀ j w, tableRailEmbed Lb embed (Lb.strand s) j w =
      if ∃ h : j < q, w = [strandColour s ⟨j, h⟩] then 1 else 0 := by
    intro j w
    cases s <;> simp [tableRailEmbed, PhysicalLabels.strand, Ne.symm hLR]
  have hne : tableRailEmbed Lb embed n = embed n := by
    funext j w; simp [tableRailEmbed, hn.1, hn.2]
  simp only [wordEmbed, orFine, orEmbed, Bool.false_eq_true, ite_false, ite_true, hnf, hs, he, hne,
    List.reverse_singleton]
  rfl


/-- **The chart of an actual letter is the bent range projection** (Theorem 14.1 and Lemma 14.22): for an actual
old letter `n` on two ports of the shore `s` carrying the current `0`, a placed state on the chart word whose
compression at `[t, z, x]` is a nonzero multiple of the conjugate coordinate `conj n_t(x, z)`. -/
theorem chart_actual_of_projection (T : ReplayTable K') (fine : ℕ → List Bool) (embed : ℕ → ℕ → List Colour → K')
    (current : ℕ → List R.PortCurrent) (n : ℕ) (s : Bool) (A : ActualLetter R ι T fine embed current n)
    (hfine : fine n = [s, s]) (hcur : current n = [0, 0]) (hn : n ≠ T.L.strandL ∧ n ≠ T.L.strandR)
    (hLR : T.L.strandL ≠ T.L.strandR) :
    ∃ (G : MarkedRectangularOperator R (wordFine (tableRailFine T.L fine) []).get
        (wordFine (tableRailFine T.L fine) [(n, false), (T.L.strand s, true), (T.L.strand s, false)]).get
        (currentAt R (wordCurrent R (tableRailCurrent R T.L current) []))
        (currentAt R (wordCurrent R (tableRailCurrent R T.L current)
          [(n, false), (T.L.strand s, true), (T.L.strand s, false)])))
      (c : K'), c ≠ 0 ∧ ∀ t, t < T.old.dim n → ∀ z x : Fin q,
        star (embed n t [strandColour s x, strandColour s z]) =
          c * compress ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) []
            [(n, false), (T.L.strand s, true), (T.L.strand s, false)] G.table [t, z.val, x.val] [] := by
  obtain ⟨c, hc, G, hG⟩ := A.projection
  have hl : (fine n).length = 2 := by simp [hfine]
  have hfs : ∀ i, (fine n).get i = s := fun i => by
    have hall : ∀ b ∈ fine n, b = s := by rw [hfine]; simp
    exact hall _ (List.get_mem (fine n) i)
  have hcz : ∀ i : Fin (fine n).length, currentAt R (current n) i = 0 := fun i => by
    have h2 : i.val < 2 := hl ▸ i.isLt
    simp only [currentAt, hcur]
    interval_cases (i.val) <;> rfl
  let G2 : MarkedRectangularOperator R (fun _ : Fin 2 => s) (fun _ : Fin 2 => s) 0 0 :=
    recastOperator G hl.symm hl.symm (funext fun i => hfs _) (funext fun i => hfs _)
      (funext fun i => hcz _) (funext fun i => hcz _)
  have hG2 : ∀ a b : Fin 2 → Colour, ι (G2.table a b) =
      c * ∑ a' : Fin (T.old.dim n), embed n a' [a 0, a 1] * star (embed n a' [b 0, b 1]) := by
    intro a b
    rw [show G2.table a b = G.table (a ∘ Fin.cast hl) (b ∘ Fin.cast hl) from
      recastOperator_table G hl.symm hl.symm _ _ _ _ a b, hG]
    have ea : List.ofFn (a ∘ Fin.cast hl) = [a 0, a 1] := by
      rw [List.ofFn_congr hl]; simp [List.ofFn_succ]
    have eb : List.ofFn (b ∘ Fin.cast hl) = [b 0, b 1] := by
      rw [List.ofFn_congr hl]; simp [List.ofFn_succ]
    rw [ea, eb]
  let B := G2.bendInput
  have hw := wordFine_chart T.L fine n s hfine hn hLR
  have hcw := wordCurrent_chart R T.L current n s hcur hn
  have k : (wordFine (tableRailFine T.L fine) [(n, false), (T.L.strand s, true), (T.L.strand s, false)]).length =
      2 + 2 := by rw [hw]; rfl
  have m : (wordFine (tableRailFine T.L fine) []).length = 0 := rfl
  have constApp : Fin.append (fun _ : Fin 2 => s) ((fun _ : Fin 2 => s) ∘ Fin.rev) = fun _ => s := by
    funext j; fin_cases j <;> rfl
  have zeroApp : Fin.append (0 : Fin 2 → R.PortCurrent) (fun i => -(0 : Fin 2 → R.PortCurrent) i.rev) = 0 := by
    have hg : (fun i : Fin 2 => -(0 : Fin 2 → R.PortCurrent) i.rev) = 0 := funext fun i => by simp
    rw [hg]; funext j; fin_cases j <;> rfl
  have hwget : ∀ i, (wordFine (tableRailFine T.L fine) [(n, false), (T.L.strand s, true), (T.L.strand s, false)]).get i
      = s := fun i => by
    have hall : ∀ b ∈ wordFine (tableRailFine T.L fine) [(n, false), (T.L.strand s, true), (T.L.strand s, false)],
        b = s := by rw [hw]; simp
    exact hall _ (List.get_mem _ i)
  have hcget : ∀ i : Fin (wordFine (tableRailFine T.L fine)
      [(n, false), (T.L.strand s, true), (T.L.strand s, false)]).length,
      currentAt R (wordCurrent R (tableRailCurrent R T.L current)
        [(n, false), (T.L.strand s, true), (T.L.strand s, false)]) i = 0 := fun i => by
    have h4 : i.val < 4 := lt_of_lt_of_eq i.isLt k
    simp only [currentAt, hcw]
    interval_cases (i.val) <;> rfl
  let G3 : MarkedRectangularOperator R (wordFine (tableRailFine T.L fine) []).get
      (wordFine (tableRailFine T.L fine) [(n, false), (T.L.strand s, true), (T.L.strand s, false)]).get
      (currentAt R (wordCurrent R (tableRailCurrent R T.L current) []))
      (currentAt R (wordCurrent R (tableRailCurrent R T.L current)
        [(n, false), (T.L.strand s, true), (T.L.strand s, false)])) :=
    recastOperator B m k (funext fun i => i.elim0) (by rw [constApp]; exact funext fun i => (hwget i).symm)
      (funext fun i => i.elim0) (by rw [zeroApp]; exact funext fun i => (hcget i).symm)
  refine ⟨G3, c⁻¹, inv_ne_zero hc, fun t ht z x => ?_⟩
  -- the isometry of the letter on two ports
  have iso2 : ∀ a', a' < T.old.dim n → ∑ a : Fin 2 → Colour, star (embed n t [a 0, a 1]) * embed n a' [a 0, a 1] =
      if t = a' then 1 else 0 := by
    intro a' ha'
    rw [← A.isometry t a' ht ha']
    refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hl.symm) (Equiv.refl _)) _ _ fun a => ?_
    have e : List.ofFn ((Equiv.arrowCongr (finCongr hl.symm) (Equiv.refl Colour)) a) = [a 0, a 1] := by
      rw [List.ofFn_congr hl]; simp [Equiv.arrowCongr_apply, List.ofFn_succ]
    rw [e]
  -- the bent table
  have hB : ∀ a b : Fin 2 → Colour, ι (B.table (Fin.append a b) Fin.elim0) =
      c * ∑ a' : Fin (T.old.dim n), embed n a' [a 0, a 1] * star (embed n a' [b 1, b 0]) := by
    intro a b
    have e : Fin.append a b = Fin.append a ((b ∘ Fin.rev) ∘ Fin.rev) := by
      congr 1; funext i; simp [Fin.rev_rev]
    rw [e, MarkedRectangularOperator.table_bendInput, hG2]
    rfl
  have key : compress ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) []
      [(n, false), (T.L.strand s, true), (T.L.strand s, false)] G3.table [t, z.val, x.val] [] =
      c * star (embed n t [strandColour s x, strandColour s z]) := by
    unfold compress
    have hx0 : ∀ y, ∑ x0 : Fin (wordFine (tableRailFine T.L fine) []).length → Colour,
        star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed)
          [(n, false), (T.L.strand s, true), (T.L.strand s, false)] [t, z.val, x.val] (List.ofFn y)) *
          ι (G3.table y x0) * wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [] [] (List.ofFn x0) =
        star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed)
          [(n, false), (T.L.strand s, true), (T.L.strand s, false)] [t, z.val, x.val] (List.ofFn y)) *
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
      (fun y' : Fin (2 + 2) → Colour => star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed)
          [(n, false), (T.L.strand s, true), (T.L.strand s, false)] [t, z.val, x.val] (List.ofFn y')) *
          ι (B.table y' Fin.elim0)) (fun y => by
        rw [List.ofFn_congr k y]
        rfl)]
    rw [← (Fin.appendEquiv 2 2).sum_comp, Fintype.sum_prod_type]
    have hof : ∀ a b : Fin 2 → Colour, List.ofFn (Fin.append a b) = [a 0, a 1, b 0, b 1] := by
      intro a b; rw [List.ofFn_fin_append]; simp [List.ofFn_succ]
    have hterm : ∀ a b : Fin 2 → Colour,
        star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed)
          [(n, false), (T.L.strand s, true), (T.L.strand s, false)] [t, z.val, x.val]
            (List.ofFn ((Fin.appendEquiv 2 2) (a, b)))) * ι (B.table ((Fin.appendEquiv 2 2) (a, b)) Fin.elim0) =
        star (embed n t [a 0, a 1] *
          (star (if ∃ h : z.val < q, [b 0] = [strandColour s ⟨z.val, h⟩] then (1 : K') else 0) *
            ((if ∃ h : x.val < q, [b 1] = [strandColour s ⟨x.val, h⟩] then (1 : K') else 0) * 1))) *
          (c * ∑ a' : Fin (T.old.dim n), embed n a' [a 0, a 1] * star (embed n a' [b 1, b 0])) := by
      intro a b
      rw [show (Fin.appendEquiv 2 2) (a, b) = Fin.append a b from rfl, hof, hB,
        wordEmbed_chart T.L fine embed n s hfine hn hLR]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b]
    have hr : ∀ (w : Fin q) (cc : Colour),
        (if ∃ h : w.val < q, [cc] = [strandColour s ⟨w.val, h⟩] then (1 : K') else 0) =
          if cc = strandColour s w then 1 else 0 := by
      intro w cc
      by_cases e : cc = strandColour s w <;> simp [e]
    simp only [hr]
    have hb : ∀ a : Fin 2 → Colour, ∑ b : Fin 2 → Colour,
        star (embed n t [a 0, a 1] * (star (if b 0 = strandColour s z then (1 : K') else 0) *
          ((if b 1 = strandColour s x then (1 : K') else 0) * 1))) *
          (c * ∑ a' : Fin (T.old.dim n), embed n a' [a 0, a 1] * star (embed n a' [b 1, b 0])) =
        star (embed n t [a 0, a 1]) *
          (c * ∑ a' : Fin (T.old.dim n), embed n a' [a 0, a 1] * star (embed n a' [strandColour s x, strandColour s z])) := by
      intro a
      rw [Finset.sum_eq_single (![strandColour s z, strandColour s x] : Fin 2 → Colour)]
      · simp
      · intro b _ hb
        have : ¬ (b 0 = strandColour s z ∧ b 1 = strandColour s x) := by
          rintro ⟨h0, h1⟩
          apply hb
          funext i; fin_cases i <;> simp [h0, h1]
        by_cases h0 : b 0 = strandColour s z
        · have h1 : ¬ b 1 = strandColour s x := fun h1 => this ⟨h0, h1⟩
          simp [h1]
        · simp [h0]
      · simp
    rw [Finset.sum_congr rfl fun a _ => hb a]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∀ a' : Fin (T.old.dim n), ∑ a : Fin 2 → Colour, star (embed n t [a 0, a 1]) *
        (c * (embed n a' [a 0, a 1] * star (embed n a' [strandColour s x, strandColour s z]))) =
        c * ((if t = a'.val then 1 else 0) * star (embed n a' [strandColour s x, strandColour s z])) := by
      intro a'
      rw [← iso2 a'.val a'.isLt, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl fun a' _ => hsum a', ← Finset.mul_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [Finset.sum_eq_single ⟨t, ht⟩]
    · simp
    · intro b _ hb
      have : ¬ t = b.val := fun e => hb (Fin.ext e.symm)
      simp [this]
    · simp
  rw [key, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end SymPlGH.Record.Direct
