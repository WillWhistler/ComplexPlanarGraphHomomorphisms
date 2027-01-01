module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowOverlap
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowFibre
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCups

/-!
# The count of the window witness

Lemma 15.23: the window operator closes the outer words by the positive partial trace,
and the closure reads the reduced density on the window.

The reduced density on the window `E` of the partial overlap after caps (`windowDensityC`) sums, at fixed letters on
the window, over the pairs of assignments agreeing off the window. Such a pair is one assignment `x` together with `x`
with its letters on the window replaced (`updateAt`, `map_letterAt_updateAt`, `eq_updateAt`), and the assignments with
given letters on the remaining positions are as many as the assignments agreeing with any fixed one off the closed
positions (`sum_map_letterAt`). So the reduced density is that count `N` times `Σ_{l,r} G(l s r) conj G(l s' r)`, `G`
the partial overlap read on the remaining positions (`windowDensityC_eq_count`): one filling of the closed positions is
shared by the two assignments, so the count is neither squared nor a factor on the remaining right word. The outer
closure of the density of `G` is the same sum (`lptr_rptr_vecMulVec`): the signs of the graded left trace vanish on an
even density.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ### Assignments with letters replaced at positions -/

section Count

variable {S : SiteAlphabet} {m : ℕ}

/-- **An assignment with the letters `l` put at the positions `E`**, the letter at a position of `E` being the entry of
`l` at its index in `E`. -/
def updateAt {u : List (Fin S.types)} (x : Overlap.Assignment u) (E : List ℕ) (l : List ℕ)
    (hl : ∀ q (hq : q < u.length), q ∈ E → l.getD (E.idxOf q) 0 < S.spin u[q]) : Overlap.Assignment u :=
  fun i => if h : i.val ∈ E then ⟨l.getD (E.idxOf i.val) 0, hl i.val i.isLt h⟩ else x i

/-- An assignment updated at positions in `E` agrees with the original off `E`. -/
theorem agreeOff_updateAt {u : List (Fin S.types)} (x : Overlap.Assignment u) (E : List ℕ) (l : List ℕ)
    (hl : ∀ q (hq : q < u.length), q ∈ E → l.getD (E.idxOf q) 0 < S.spin u[q]) :
    Overlap.AgreeOff E x (updateAt x E l hl) := fun i hi => by
  simp only [updateAt, hi, ↓reduceDIte]

/-- Updating an assignment keeps the letters at positions not updated. -/
theorem letterAt_updateAt_of_not_mem {u : List (Fin S.types)} (x : Overlap.Assignment u) (E : List ℕ) (l : List ℕ)
    (hl : ∀ q (hq : q < u.length), q ∈ E → l.getD (E.idxOf q) 0 < S.spin u[q]) {q : ℕ} (hq : q ∉ E) :
    Overlap.letterAt (updateAt x E l hl) q = Overlap.letterAt x q := by
  unfold Overlap.letterAt
  by_cases h : q < u.length
  · simp only [h, ↓reduceDIte, updateAt, hq]
  · simp only [h, ↓reduceDIte]

/-- **The letters at the positions of `E` after putting `l` there are `l`.** -/
theorem map_letterAt_updateAt {u : List (Fin S.types)} (x : Overlap.Assignment u) (E : List ℕ) (l : List ℕ)
    (hl : ∀ q (hq : q < u.length), q ∈ E → l.getD (E.idxOf q) 0 < S.spin u[q]) (hE : E.Nodup)
    (hEu : ∀ q ∈ E, q < u.length) (hlen : l.length = E.length) :
    E.map (Overlap.letterAt (updateAt x E l hl)) = l := by
  apply List.ext_getElem (by rw [List.length_map, hlen])
  intro r h1 h2
  rw [List.getElem_map]
  have hr : r < E.length := by rwa [List.length_map] at h1
  have hq : E[r] < u.length := hEu _ (List.getElem_mem hr)
  simp only [Overlap.letterAt, hq, ↓reduceDIte, updateAt, List.getElem_mem hr]
  rw [hE.idxOf_getElem r hr, List.getD_eq_getElem _ _ h2]

/-- **An assignment agreeing with `x` off `E` is determined by its letters on `E`.** -/
theorem eq_updateAt {u : List (Fin S.types)} (x : Overlap.Assignment u) (E : List ℕ) {x' x'' : Overlap.Assignment u}
    (h' : Overlap.AgreeOff E x x') (h'' : Overlap.AgreeOff E x x'')
    (he : E.map (Overlap.letterAt x') = E.map (Overlap.letterAt x'')) : x' = x'' := by
  funext i
  by_cases hi : i.val ∈ E
  · have := List.map_inj_left.mp he i.val hi
    simp only [Overlap.letterAt, i.isLt, ↓reduceDIte] at this
    exact Fin.ext this
  · exact (h' i hi).symm.trans (h'' i hi)

/-- The letters of a basis tuple of the pieces at the positions `E`, at the index of a position in `E`, are below the
spin dimension of the piece there. -/
theorem getD_wordIdxNats_idxOf {u : List (Fin S.types)} {E : List ℕ} {Um : List (Fin S.types)}
    (hE : E.map (fun q => u[q]?) = Um.map some) (t : WordIdx S.spin Um) :
    ∀ q (hq : q < u.length), q ∈ E → (wordIdxNats t).getD (E.idxOf q) 0 < S.spin u[q] := by
  intro q hq hqE
  have hr : E.idxOf q < E.length := List.idxOf_lt_length_of_mem hqE
  have hlen : E.length = Um.length := by simpa using congrArg List.length hE
  have hrU : E.idxOf q < Um.length := hlen ▸ hr
  have h1 := congrArg (fun l => l[E.idxOf q]?) hE
  simp only [List.getElem?_map, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hrU, Option.map_some,
    Option.some.injEq] at h1
  rw [List.getElem_idxOf hr, List.getElem?_eq_getElem hq, Option.some.injEq] at h1
  rw [h1]
  exact getD_wordIdxNats_lt t _ hrU

/-- **A sum over the assignments of a function of the letters at the remaining positions** (Lemma 15.23: the
fillings of the closed positions): it is the number of assignments agreeing with a fixed one off the closed positions
`C` times the sum over the basis tuples of the pieces at the remaining positions `P`. -/
theorem sum_map_letterAt {u : List (Fin S.types)} (P C : List ℕ) (Up : List (Fin S.types))
    (hP : P.map (fun q => u[q]?) = Up.map some) (hPn : P.Nodup) (hCP : ∀ q < u.length, q ∉ C ↔ q ∈ P)
    (x₀ : Overlap.Assignment u) (Φ : List ℕ → ℂ) :
    ∑ x : Overlap.Assignment u, Φ (P.map (Overlap.letterAt x)) =
      agreeCount C x₀ * ∑ t : WordIdx S.spin Up, Φ (wordIdxNats t) := by
  classical
  have hlenP : P.length = Up.length := by simpa using congrArg List.length hP
  have hPu : ∀ q ∈ P, q < u.length := by
    intro q hq
    by_contra hge
    have hmem : u[q]? ∈ P.map (fun q => u[q]?) := List.mem_map_of_mem hq
    rw [hP, List.getElem?_eq_none (by omega)] at hmem
    simp at hmem
  have key : ∀ x : Overlap.Assignment u, Φ (P.map (Overlap.letterAt x)) =
      ∑ t : WordIdx S.spin Up, if wordIdxNats t = P.map (Overlap.letterAt x) then Φ (wordIdxNats t) else 0 := by
    intro x
    obtain ⟨t₀, ht₀⟩ := exists_wordIdx_letters x hP
    rw [Finset.sum_eq_single t₀ (fun t _ ht => ite_eq_right_iff.mpr fun h' =>
      absurd (wordIdxNats_injective (h'.trans ht₀.symm)) ht) (by simp), ite_eq_left ht₀, ht₀]
  simp only [key]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hxt := map_letterAt_updateAt x₀ P (wordIdxNats t) (getD_wordIdxNats_idxOf hP t) hPn hPu
    (by rw [length_wordIdxNats, hlenP])
  have hiff : ∀ w : Overlap.Assignment u, Overlap.AgreeOff C (updateAt x₀ P (wordIdxNats t)
      (getD_wordIdxNats_idxOf hP t)) w ↔ wordIdxNats t = P.map (Overlap.letterAt w) := by
    intro w
    constructor
    · intro hag
      refine hxt.symm.trans (List.map_congr_left fun q hq => ?_)
      have hqn := hPu q hq
      have := hag ⟨q, hqn⟩ ((hCP q hqn).mpr hq)
      simp only [Overlap.letterAt, hqn, ↓reduceDIte, this]
    · intro heq i hi
      have hiP := (hCP i.val i.isLt).mp hi
      have := List.map_inj_left.mp (hxt.trans heq) i.val hiP
      simp only [Overlap.letterAt, i.isLt, ↓reduceDIte] at this
      exact Fin.ext this
  rw [← agreeCount_eq C (updateAt x₀ P (wordIdxNats t) (getD_wordIdxNats_idxOf hP t)) x₀]
  unfold agreeCount
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : wordIdxNats t = P.map (Overlap.letterAt w)
  · rw [ite_eq_left ((hiff w).mpr hw), ite_eq_left hw, one_mul]
  · rw [ite_eq_right (fun h' => hw ((hiff w).mp h')), ite_eq_right hw, zero_mul]

/-- The pieces at the three parts of a list of positions carrying a word `Wl Um Wr`. -/
theorem map_getElem?_split3 {α : Type} (U₀ : List α) (orig : List ℕ) (Wl Um Wr : List α)
    (h : orig.map (fun q => U₀[q]?) = (Wl ++ Um ++ Wr).map some) :
    (orig.take Wl.length).map (fun q => U₀[q]?) = Wl.map some ∧
      ((orig.drop Wl.length).take Um.length).map (fun q => U₀[q]?) = Um.map some ∧
      (orig.drop (Wl.length + Um.length)).map (fun q => U₀[q]?) = Wr.map some := by
  have hlen : orig.length = Wl.length + Um.length + Wr.length := by
    have := congrArg List.length h
    simp only [List.length_map, List.length_append] at this
    omega
  rw [take_append_take_drop orig Wl.length Um.length, List.map_append, List.map_append, List.map_append,
    List.map_append, List.append_assoc, List.append_assoc] at h
  have h1 := List.append_inj h (by simp; omega)
  have h2 := List.append_inj h1.2 (by simp; omega)
  exact ⟨h1.1, h2.1, h2.2⟩

/-- A sum over the basis tuples of a word of three parts is the triple sum over the parts. -/
theorem sum_wordIdx_append3 (Wl Um Wr : List (Fin S.types)) (f : WordIdx S.spin (Wl ++ Um ++ Wr) → ℂ) :
    ∑ t, f t = ∑ l : WordIdx S.spin Wl, ∑ a : WordIdx S.spin Um, ∑ r : WordIdx S.spin Wr,
      f ((appendEquiv S.spin (Wl ++ Um) Wr).symm ((appendEquiv S.spin Wl Um).symm (l, a), r)) := by
  rw [← (appendEquiv S.spin (Wl ++ Um) Wr).symm.sum_comp, Fintype.sum_prod_type,
    ← (appendEquiv S.spin Wl Um).symm.sum_comp, Fintype.sum_prod_type]

/-- The index list of a point of a three-part word is the concatenation of the index lists. -/
theorem wordIdxNats_append3 (Wl Um Wr : List (Fin S.types)) (l : WordIdx S.spin Wl) (a : WordIdx S.spin Um)
    (r : WordIdx S.spin Wr) :
    wordIdxNats ((appendEquiv S.spin (Wl ++ Um) Wr).symm ((appendEquiv S.spin Wl Um).symm (l, a), r)) =
      wordIdxNats l ++ wordIdxNats a ++ wordIdxNats r := by
  rw [wordIdxNats_append (Wl ++ Um) Wr, Equiv.apply_symm_apply]
  dsimp only
  rw [wordIdxNats_append Wl Um, Equiv.apply_symm_apply]

/-- The three parts of a concatenation recovered by lengths. -/
alias take_drop_append3 := SymPlGH.Evaluation.Odd.Record.take_drop_split3

/-- **The reduced density on the window of the partial overlap after caps** (Lemma 15.23): for
the remaining positions `PL E PR` of a nest carrying `Wl Um Wr` and the window `E`, the reduced density at the basis
tuples `s`, `s'` of `Um` is the number of assignments agreeing with a fixed one off the closed positions times
`Σ_{l,r} G(l s r) conj G(l s' r)`, `G` the partial overlap read on the remaining positions. -/
theorem windowDensityC_eq_count (coeff : Fin m → List ℕ → ℂ) (u : List (Fin S.types))
    (tree bl : List (Fin m × List ℕ)) (PL E PR : List ℕ) (Wl Um Wr : List (Fin S.types))
    (h : CapNest u.length (bl.map Prod.snd) (PL ++ E ++ PR))
    (hL : PL.map (fun q => u[q]?) = Wl.map some) (hE : E.map (fun q => u[q]?) = Um.map some)
    (hR : PR.map (fun q => u[q]?) = Wr.map some) (x₀ : Overlap.Assignment u) (s s' : WordIdx S.spin Um) :
    windowDensityC coeff ((u, (tree, bl)) : Overlap.RawProductPair S m) E Um s s' =
      agreeCount (bl.map Prod.snd).flatten x₀ * ∑ l : WordIdx S.spin Wl, ∑ r : WordIdx S.spin Wr,
        gvecP coeff u (productValueC coeff tree) bl (PL ++ E ++ PR) (wordIdxNats l ++ wordIdxNats s ++ wordIdxNats r) *
          star (gvecP coeff u (productValueC coeff tree) bl (PL ++ E ++ PR)
            (wordIdxNats l ++ wordIdxNats s' ++ wordIdxNats r)) := by
  classical
  have hlenL : PL.length = Wl.length := by simpa using congrArg List.length hL
  have hlenE : E.length = Um.length := by simpa using congrArg List.length hE
  have hP : (PL ++ E ++ PR).map (fun q => u[q]?) = (Wl ++ Um ++ Wr).map some := by
    simp only [List.map_append, hL, hE, hR]
  have hnd : (PL ++ E ++ PR).Nodup := h.sorted.imp ne_of_lt
  have hPu : ∀ q ∈ PL ++ E ++ PR, q < u.length := h.lt
  have hEn : E.Nodup := hnd.sublist ((List.sublist_append_right PL E).trans (List.sublist_append_left _ PR))
  have hEu : ∀ q ∈ E, q < u.length := fun q hq => hPu q (by simp [hq])
  have hdisjL : ∀ q ∈ PL, q ∉ E := fun q hq hqE =>
    List.disjoint_of_nodup_append (hnd.sublist (List.sublist_append_left _ PR)) hq hqE
  have hdisjR : ∀ q ∈ PR, q ∉ E := fun q hq hqE =>
    List.disjoint_of_nodup_append hnd (List.mem_append_right PL hqE) hq
  have hbpo : ∀ x, blockPartialOverlapC coeff ((u, (tree, bl)) : Overlap.RawProductPair S m) x =
      gvecP coeff u (productValueC coeff tree) bl (PL ++ E ++ PR) ((PL ++ E ++ PR).map (Overlap.letterAt x)) :=
    blockPartialOverlapC_eq_gvecP coeff u tree bl (PL ++ E ++ PR) h
  unfold windowDensityC
  simp only [Matrix.of_apply, hbpo]
  -- the second assignment is the first with the letters of `s'` on the window
  have hin : ∀ x : Overlap.Assignment u, (∑ x' : Overlap.Assignment u,
      if E.map (Overlap.letterAt x) = wordIdxNats s ∧ E.map (Overlap.letterAt x') = wordIdxNats s' ∧
          Overlap.AgreeOff E x x' then
        gvecP coeff u (productValueC coeff tree) bl (PL ++ E ++ PR) ((PL ++ E ++ PR).map (Overlap.letterAt x)) *
          star (gvecP coeff u (productValueC coeff tree) bl (PL ++ E ++ PR)
            ((PL ++ E ++ PR).map (Overlap.letterAt x')))
      else 0) =
      if E.map (Overlap.letterAt x) = wordIdxNats s then
        gvecP coeff u (productValueC coeff tree) bl (PL ++ E ++ PR)
            (PL.map (Overlap.letterAt x) ++ wordIdxNats s ++ PR.map (Overlap.letterAt x)) *
          star (gvecP coeff u (productValueC coeff tree) bl (PL ++ E ++ PR)
            (PL.map (Overlap.letterAt x) ++ wordIdxNats s' ++ PR.map (Overlap.letterAt x)))
      else 0 := by
    intro x
    by_cases hxs : E.map (Overlap.letterAt x) = wordIdxNats s
    · rw [ite_eq_left hxs]
      have hyE := map_letterAt_updateAt x E (wordIdxNats s') (getD_wordIdxNats_idxOf hE s') hEn hEu
        (by rw [length_wordIdxNats, hlenE])
      have hyx := agreeOff_updateAt x E (wordIdxNats s') (getD_wordIdxNats_idxOf hE s')
      rw [Finset.sum_eq_single (updateAt x E (wordIdxNats s') (getD_wordIdxNats_idxOf hE s'))
        (fun x' _ hne => ite_eq_right_iff.mpr fun h' =>
          absurd (eq_updateAt x E h'.2.2 hyx (h'.2.1.trans hyE.symm)) hne) (by simp),
        ite_eq_left ⟨hxs, hyE, hyx⟩]
      have hPL : PL.map (Overlap.letterAt (updateAt x E (wordIdxNats s') (getD_wordIdxNats_idxOf hE s'))) =
          PL.map (Overlap.letterAt x) :=
        List.map_congr_left fun q hq => letterAt_updateAt_of_not_mem x E _ _ (hdisjL q hq)
      have hPR : PR.map (Overlap.letterAt (updateAt x E (wordIdxNats s') (getD_wordIdxNats_idxOf hE s'))) =
          PR.map (Overlap.letterAt x) :=
        List.map_congr_left fun q hq => letterAt_updateAt_of_not_mem x E _ _ (hdisjR q hq)
      rw [List.map_append, List.map_append, List.map_append, List.map_append, hxs, hyE, hPL, hPR]
    · rw [ite_eq_right hxs]
      exact Finset.sum_eq_zero fun x' _ => ite_eq_right_iff.mpr fun h' => absurd h'.1 hxs
  simp only [hin]
  -- the fillings of the closed positions
  set Φ : List ℕ → ℂ := fun τ => if (τ.drop PL.length).take E.length = wordIdxNats s then
      gvecP coeff u (productValueC coeff tree) bl (PL ++ E ++ PR)
          (τ.take PL.length ++ wordIdxNats s ++ τ.drop (PL.length + E.length)) *
        star (gvecP coeff u (productValueC coeff tree) bl (PL ++ E ++ PR)
          (τ.take PL.length ++ wordIdxNats s' ++ τ.drop (PL.length + E.length)))
    else 0 with hΦdef
  have hΦ : ∀ x : Overlap.Assignment u,
      (if E.map (Overlap.letterAt x) = wordIdxNats s then
        gvecP coeff u (productValueC coeff tree) bl (PL ++ E ++ PR)
            (PL.map (Overlap.letterAt x) ++ wordIdxNats s ++ PR.map (Overlap.letterAt x)) *
          star (gvecP coeff u (productValueC coeff tree) bl (PL ++ E ++ PR)
            (PL.map (Overlap.letterAt x) ++ wordIdxNats s' ++ PR.map (Overlap.letterAt x)))
      else 0) = Φ ((PL ++ E ++ PR).map (Overlap.letterAt x)) := by
    intro x
    have h3 := take_drop_append3 (PL.map (Overlap.letterAt x)) (E.map (Overlap.letterAt x))
      (PR.map (Overlap.letterAt x))
    simp only [List.length_map] at h3
    rw [hΦdef]
    dsimp only
    simp only [List.map_append]
    rw [h3.1, h3.2.1, h3.2.2]
  have hΦt : ∀ (l : WordIdx S.spin Wl) (a : WordIdx S.spin Um) (r : WordIdx S.spin Wr),
      Φ (wordIdxNats ((appendEquiv S.spin (Wl ++ Um) Wr).symm ((appendEquiv S.spin Wl Um).symm (l, a), r))) =
        if wordIdxNats a = wordIdxNats s then
          gvecP coeff u (productValueC coeff tree) bl (PL ++ E ++ PR)
              (wordIdxNats l ++ wordIdxNats s ++ wordIdxNats r) *
            star (gvecP coeff u (productValueC coeff tree) bl (PL ++ E ++ PR)
              (wordIdxNats l ++ wordIdxNats s' ++ wordIdxNats r))
        else 0 := by
    intro l a r
    rw [wordIdxNats_append3, hΦdef]
    have h3 := take_drop_append3 (wordIdxNats l) (wordIdxNats a) (wordIdxNats r)
    rw [length_wordIdxNats, length_wordIdxNats, ← hlenL, ← hlenE] at h3
    dsimp only
    rw [h3.1, h3.2.1, h3.2.2]
  rw [Finset.sum_congr rfl fun x _ => hΦ x,
    sum_map_letterAt (PL ++ E ++ PR) _ (Wl ++ Um ++ Wr) hP hnd (fun q hq => h.not_mem_flatten_iff hq) x₀ Φ,
    sum_wordIdx_append3]
  refine congrArg (agreeCount (bl.map Prod.snd).flatten x₀ * ·) (Finset.sum_congr rfl fun l _ => ?_)
  simp only [hΦt]
  rw [Finset.sum_eq_single s (fun a _ ha => Finset.sum_eq_zero fun r _ =>
      ite_eq_right fun h' => ha (wordIdxNats_injective h')) (by simp)]
  exact Finset.sum_congr rfl fun r _ => ite_eq_left rfl

end Count

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The outer closure of an even pure density** (Section 15): the graded partial trace over `Wl` of the
partial trace over `Wr` of `G G^*` is `Σ_{l,r} G(l s r) conj G(l s' r)`, the sign `(-1)^{|l| (|s| + |s'|)}` of a
nonzero summand being `1` since `|s| = |s'|` there. -/
theorem lptr_rptr_vecMulVec (Wl Um Wr : List (Fin V.pieces)) (G : WordIdx V.spin (Wl ++ Um ++ Wr) → ℂ)
    (hG : ∀ r c, Matrix.vecMulVec G (star G) r c ≠ 0 → idxParity r = idxParity c) (s s' : WordIdx V.spin Um) :
    V.lptr Wl Um (V.rptr (Wl ++ Um) Wr (Matrix.vecMulVec G (star G))) s s' =
      ∑ l : WordIdx V.spin Wl, ∑ r : WordIdx V.spin Wr,
        G ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (l, s), r)) *
          star (G ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (l, s'), r))) := by
  have hpar : ∀ a b c d : ZMod 2, a + b + c = a + d + c → b + d = 0 := by decide
  unfold lptr rptr
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  by_cases hz : G ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (l, s), r)) *
      star (G ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (l, s'), r))) = 0
  · rw [hz, mul_zero]
  · have h := hG _ _ (by rw [Matrix.vecMulVec_apply]; exact hz)
    rw [V.idxParity_append, V.idxParity_append, V.idxParity_append, V.idxParity_append] at h
    rw [hpar _ _ _ _ h, mul_zero]
    simp [sgn]

end VerShared

end SymPlGH.Evaluation.Odd.Record
