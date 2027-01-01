module

public import SymPlGH.Paper.Section14CompositeDetachedValue

/-!
# A crossing string split into blocks (Section 14.10, Lemma 14.43, 'A cup in a front')

Where a cup is to be placed inside the string `X = U V` of a crossing of a detached tree, the wrap by `X` is replaced
by the wrap by `U` round the wrap by `V`. The tree with the crossing by `U` round the crossing by `V` has the value of
the tree with the crossing by `U V` (`crossSplit_eqOn`): the colour passing `U V` from its left is the colour passing
`U`, then `V`, because the crossings of the colour from the right depend only on the string (`PassAppendLaw`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open scoped BigOperators

section Split

variable (d : ℕ → ℕ)

/-- The tree with a crossing by the string `X`: the cup of `X` beside the branch, the branch passing `X` from its left
(`R`), and the subtree `c` between `X` and `X^∨`. -/
def crossTm (A : Letter) (X : Word) (R c : NVal) : NVal :=
  NVal.comp d (NVal.tensor (NVal.idOn [A]) (NVal.cupOf X))
    (NVal.comp d (NVal.tensor R (NVal.idOn (WordNode.dualWord X)))
      (NVal.tensor (NVal.idOn X) (NVal.tensor c (NVal.idOn (WordNode.dualWord X)))))

/-- **A crossing by `U V` is the crossing by `U` round the crossing by `V`**, for crossings from the left given by
their entries, the entries of the crossing by `U V` factoring through those of `U` and `V`. -/
theorem crossSplit_eqOn (A : Letter) (U V : Word) (RU RV RUV c : NVal) (QU QV QUV : List ℕ → List ℕ → ℂ)
    (hUs : RU.src = A :: U) (hUt : RU.tgt = U ++ [A]) (hVs : RV.src = A :: V) (hVt : RV.tgt = V ++ [A])
    (hUVs : RUV.src = A :: (U ++ V)) (hUVt : RUV.tgt = (U ++ V) ++ [A]) (hcs : c.src = [A])
    (hRU : ∀ y z v x, Valid d U y → Valid d U z → v < d A.1 → x < d A.1 →
      RU.f (y ++ [v]) ([x] ++ z) = QU ([v] ++ z.reverse) (y.reverse ++ [x]))
    (hRV : ∀ y z v x, Valid d V y → Valid d V z → v < d A.1 → x < d A.1 →
      RV.f (y ++ [v]) ([x] ++ z) = QV ([v] ++ z.reverse) (y.reverse ++ [x]))
    (hRUV : ∀ y z v x, Valid d (U ++ V) y → Valid d (U ++ V) z → v < d A.1 → x < d A.1 →
      RUV.f (y ++ [v]) ([x] ++ z) = QUV ([v] ++ z.reverse) (y.reverse ++ [x]))
    (hQ : ∀ yU yV zU zV v x, Valid d U yU → Valid d V yV → Valid d U zU → Valid d V zV → v < d A.1 → x < d A.1 →
      QUV ([v] ++ (zU ++ zV).reverse) ((yU ++ yV).reverse ++ [x]) =
        ∑ k : Fin (d A.1), QV ([v] ++ zV.reverse) (yV.reverse ++ [(k : ℕ)]) *
          QU ([(k : ℕ)] ++ zU.reverse) (yU.reverse ++ [x])) :
    NVal.EqOn d (crossTm d A U RU (crossTm d A V RV c)) (crossTm d A (U ++ V) RUV c) := by
  have hdV : WordNode.dualWord (U ++ V) = WordNode.dualWord V ++ WordNode.dualWord U := WordNode.dualWord_append U V
  refine ⟨by simp [crossTm, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf],
    by simp [crossTm, NVal.comp, NVal.tensor, NVal.idOn, hdV], fun o i ho hi => ?_⟩
  have ho' : Valid d (U ++ ((V ++ (c.tgt ++ WordNode.dualWord V)) ++ WordNode.dualWord U)) o := by
    simpa [crossTm, NVal.comp, NVal.tensor, NVal.idOn] using ho
  have hi' : Valid d [A] i := by simpa [crossTm, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf] using hi
  obtain ⟨x, rfl, hx⟩ := valid_one' d hi'
  obtain ⟨uU, o1, rfl, vuU, vo1⟩ := valid_split d ho'
  obtain ⟨o2, rU, rfl, vo2, vrU⟩ := valid_split d vo1
  obtain ⟨uV, o3, rfl, vuV, vo3⟩ := valid_split d vo2
  obtain ⟨w, rV, rfl, vw, vrV⟩ := valid_split d vo3
  have hrU : Valid d U rU.reverse := by
    have := valid_dualWord_reverse vrU; rwa [dualWord_dualWord_x] at this
  have hrV : Valid d V rV.reverse := by
    have := valid_dualWord_reverse vrV; rwa [dualWord_dualWord_x] at this
  -- the nested side
  have e1 : (crossTm d A U RU (crossTm d A V RV c)).f (uU ++ ((uV ++ (w ++ rV)) ++ rU)) [x] =
      ∑ k : Fin (d A.1), QU ([(k : ℕ)] ++ rU) (uU.reverse ++ [x]) *
        ∑ a : Fin (d A.1), QV ([(a : ℕ)] ++ rV) (uV.reverse ++ [(k : ℕ)]) * c.f w [(a : ℕ)] := by
    unfold crossTm
    rw [stripShape_f' d U (WordNode.dualWord U) rfl A RU _ (by rw [hUs]; rfl) hUt
      (by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf]) vuU
      (by simpa [NVal.comp, NVal.tensor, NVal.idOn] using valid_append_iff.mpr ⟨_, _, rfl, vuV,
        valid_append_iff.mpr ⟨_, _, rfl, vw, vrV⟩⟩) vrU hx, sumOver_one_letter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hRU uU rU.reverse k x vuU hrU k.isLt hx, List.reverse_reverse,
      stripShape_f' d V (WordNode.dualWord V) rfl A RV c (by rw [hVs]; rfl) hVt hcs vuV vw vrV k.isLt,
      sumOver_one_letter]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hRV uV rV.reverse a k vuV hrV a.isLt k.isLt, List.reverse_reverse]
  -- the single side
  have e2 : (crossTm d A (U ++ V) RUV c).f ((uU ++ uV) ++ (w ++ (rV ++ rU))) [x] =
      ∑ a : Fin (d A.1), (∑ k : Fin (d A.1), QV ([(a : ℕ)] ++ rV) (uV.reverse ++ [(k : ℕ)]) *
        QU ([(k : ℕ)] ++ rU) (uU.reverse ++ [x])) * c.f w [(a : ℕ)] := by
    unfold crossTm
    rw [stripShape_f' d (U ++ V) (WordNode.dualWord (U ++ V)) rfl A RUV c (by rw [hUVs]; rfl) hUVt hcs
      (valid_append_iff.mpr ⟨_, _, rfl, vuU, vuV⟩) vw (by rw [hdV]; exact valid_append_iff.mpr ⟨_, _, rfl, vrV, vrU⟩) hx,
      sumOver_one_letter]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hQ uU uV rU.reverse rV.reverse a x vuU vuV hrU hrV a.isLt hx
    simp only [List.reverse_reverse] at this
    simp only [List.reverse_append]
    rw [hRUV _ _ a x (valid_append_iff.mpr ⟨_, _, rfl, vuU, vuV⟩)
      (valid_append_iff.mpr ⟨_, _, rfl, hrU, hrV⟩) a.isLt hx]
    simp only [List.reverse_append, List.reverse_reverse] at this ⊢
    rw [this]
  rw [e1, show uU ++ (uV ++ (w ++ rV) ++ rU) = (uU ++ uV) ++ (w ++ (rV ++ rU)) by simp, e2]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

end Split

/-! ## The references of the blocks of a string -/

section Refs

open SymPlGH.Decision.Even.Exist

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

variable {Cat ws}

theorem word_cat_of_split {q x y : ℕ} (hB : Backward ws) (hq : q < ws.length) (h : ws.getD q .empty = .cat x y) :
    ws.word q = ws.word x ++ ws.word y ∧ x < q ∧ y < q := by
  have hn : ws[q]? = some (.cat x y) := by
    rw [List.getD_eq_getElem _ _ hq] at h; rw [List.getElem?_eq_getElem hq, h]
  have hb := hB q hq
  rw [List.getD_eq_getElem _ _ hq] at h
  rw [h] at hb
  refine ⟨?_, hb⟩
  rw [WordProgram.word_of_getElem? ws hn]
  simp only [WordNode.read]
  rw [WordProgram.word_take ws hb.1 hq.le, WordProgram.word_take ws hb.2 hq.le]

theorem word_dual_of_split {q x : ℕ} (hB : Backward ws) (hq : q < ws.length) (h : ws.getD q .empty = .dual x) :
    ws.word q = WordNode.dualWord (ws.word x) ∧ x < q := by
  have hn : ws[q]? = some (.dual x) := by
    rw [List.getD_eq_getElem _ _ hq] at h; rw [List.getElem?_eq_getElem hq, h]
  have hb := hB q hq
  rw [List.getD_eq_getElem _ _ hq] at h
  rw [h] at hb
  refine ⟨?_, hb⟩
  rw [WordProgram.word_of_getElem? ws hn]
  simp only [WordNode.read]
  rw [WordProgram.word_take ws hb hq.le]

/-- **The blocks spell the string of the node.** -/
theorem refsCut_spell {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = wholeWord wk a) (hB : Backward ws) :
    ∀ (f q : ℕ) (b : Bool) (cuts : List ℕ), q < ws.length →
      (refsCut Cat ws f q b cuts).flatMap (fun r => oflat Cat ws r.1 r.2) = oflat Cat ws q b ∧
        ∀ r ∈ refsCut Cat ws f q b cuts, r.1 < ws.length
  | 0, q, b, cuts, hq => by simp [refsCut, hq]
  | f + 1, q, b, cuts, hq => by
      have whole : (List.flatMap (fun r => oflat Cat ws r.1 r.2) [(q, b)] = oflat Cat ws q b ∧
          ∀ r ∈ [(q, b)], r.1 < ws.length) := ⟨by simp, by simp [hq]⟩
      by_cases hc : (cuts.any fun c => decide (0 < c ∧ c < (oflat Cat ws q b).length)) = true
      · rw [refsCut, if_pos hc]
        rcases hnode : ws.getD q .empty with _ | ⟨a, o⟩ | ⟨x, y⟩ | x
        · exact whole
        · exact whole
        · obtain ⟨hw, hx, hy⟩ := word_cat_of_split hB hq hnode
          cases b
          · obtain ⟨e1, l1⟩ := refsCut_spell hwl hB f x false
              (cuts.filter fun c => decide (c < (oflat Cat ws x false).length)) (by omega)
            obtain ⟨e2, l2⟩ := refsCut_spell hwl hB f y false
              ((cuts.filter fun c => decide ((oflat Cat ws x false).length < c)).map
                (· - (oflat Cat ws x false).length)) (by omega)
            refine ⟨?_, fun r hr => ?_⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [List.flatMap_append, e1, e2]
              simp [oflat, hw, flatW_append]
            · simp only [Bool.false_eq_true, ↓reduceIte] at hr
              rcases List.mem_append.mp hr with hr | hr
              · exact l1 r hr
              · exact l2 r hr
          · obtain ⟨e1, l1⟩ := refsCut_spell hwl hB f y true
              (cuts.filter fun c => decide (c < (oflat Cat ws y true).length)) (by omega)
            obtain ⟨e2, l2⟩ := refsCut_spell hwl hB f x true
              ((cuts.filter fun c => decide ((oflat Cat ws y true).length < c)).map
                (· - (oflat Cat ws y true).length)) (by omega)
            refine ⟨?_, fun r hr => ?_⟩
            · simp only [↓reduceIte]
              rw [List.flatMap_append, e1, e2]
              simp [oflat, hw, flatW_append]
            · simp only [↓reduceIte] at hr
              rcases List.mem_append.mp hr with hr | hr
              · exact l1 r hr
              · exact l2 r hr
        · obtain ⟨hw, hx⟩ := word_dual_of_split hB hq hnode
          obtain ⟨e, l⟩ := refsCut_spell hwl hB f x (!b) cuts (by omega)
          refine ⟨?_, l⟩
          rw [e]
          cases b <;> simp [oflat, hw, flatW_dual hwl, dualWord_dualWord_x]
      · rw [refsCut, if_neg hc]
        exact whole

theorem refsCut_ne_nil : ∀ (f q : ℕ) (b : Bool) (cuts : List ℕ), refsCut Cat ws f q b cuts ≠ []
  | 0, q, b, cuts => by simp [refsCut]
  | f + 1, q, b, cuts => by
      by_cases hc : (cuts.any fun c => decide (0 < c ∧ c < (oflat Cat ws q b).length)) = true
      · rw [refsCut, if_pos hc]
        rcases ws.getD q .empty with _ | ⟨a, o⟩ | ⟨x, y⟩ | x
        · simp
        · simp
        · cases b <;> simp [refsCut_ne_nil f]
        · exact refsCut_ne_nil f _ _ _
      · rw [refsCut, if_neg hc]; simp

end Refs

/-! ## The wraps by the blocks -/

section Blocks

open SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ} {vl : Piece P → NVal}

/-- The tree with the crossings by the blocks, the first outermost. -/
def nestTm (Cat : PlusCatalogue P) (ws : WordProgram) (dimE : ℕ → ℕ) (s : Bool) (rs : List (ℕ × Bool)) (tm : NVal) :
    NVal :=
  rs.foldr (fun r c => crossTm dimE (Cat.colourLetter s false) (oflat Cat ws r.1 r.2)
    (Cat.crossRightV dimE s false [oflat Cat ws r.1 r.2]) c) tm

theorem crossTm_congr (A : Letter) (X : Word) (R : NVal) {c c' : NVal} (h : NVal.EqOn dimE c c') (hR : R.tgt = X ++ [A])
    (hRs : R.src = A :: X) (hc : c.src = [A]) :
    NVal.EqOn dimE (crossTm dimE A X R c) (crossTm dimE A X R c') := by
  unfold crossTm
  refine NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.comp (NVal.EqOn.refl _)
    (NVal.EqOn.tensor (NVal.EqOn.refl _) (NVal.EqOn.tensor h (NVal.EqOn.refl _))) ?_) ?_
  · simp [NVal.tensor, NVal.idOn, hR, hc]
  · simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, hRs]

theorem front_crossWraps (s : Bool) (hB : Backward ws) :
    ∀ (rs : List (ℕ × Bool)) (D : Disc Letter (Piece P)), (∀ r ∈ rs, r.1 < ws.length) →
      Disc.front (plusKinds Cat ws) (crossWraps Cat ws s rs D) =
        rs.flatMap (fun r => oflat Cat ws r.1 r.2) ++ (Disc.front (plusKinds Cat ws) D ++
          WordNode.dualWord (rs.flatMap (fun r => oflat Cat ws r.1 r.2)))
  | [], D, _ => by simp [crossWraps, WordNode.dualWord]
  | r :: rs, D, hr => by
      have ih := front_crossWraps s hB rs D (fun r' h => hr r' (List.mem_cons_of_mem _ h))
      have hX : Cat.pws ws [(Cat.flatAddr ws r.1, r.2)] = oflat Cat ws r.1 r.2 := by
        rw [pws_single, port_flat (hr r (List.mem_cons_self))]; cases r.2 <;> rfl
      have e : crossWraps Cat ws s (r :: rs) D =
          crossWrap Cat ws s [(Cat.flatAddr ws r.1, r.2)] (crossWraps Cat ws s rs D) := rfl
      rw [e]
      simp only [crossWrap, Disc.front, dualStr_eq, hX, ih, List.flatMap_cons, WordNode.dualWord_append,
        List.append_assoc]

theorem subOK_congr {s : Bool} {D : Disc Letter (Piece P)} {tm tm' : NVal}
    (h : SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s D tm) (e : NVal.EqOn dimE tm tm') :
    SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s D tm' := by
  obtain ⟨v, p, sr, tg, d, o, ev⟩ := h
  refine ⟨v, p, e.1 ▸ sr, e.2.1 ▸ tg, d, o, ev.trans (bentV_congr dimE _ ?_ (by simp [NVal.comp, crossLeftV_one_tgt]))⟩
  exact NVal.EqOn.comp (NVal.EqOn.tensor e (NVal.EqOn.refl _)) (NVal.EqOn.refl _)
    (by simp [NVal.tensor, NVal.idOn, tg, crossLeftV_one_src])

/-- **The wraps by the blocks** keep the disc of the subtree right. -/
theorem wraps_ok (h : PieceHyps Cat ws dimE) (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (s : Bool) :
    ∀ (rs : List (ℕ × Bool)) {D : Disc Letter (Piece P)} {tm : NVal}, (∀ r ∈ rs, r.1 < ws.length) →
      (∀ r ∈ rs, ∀ a ∈ oflat Cat ws r.1 r.2, a.1 ∈ Cat.oldNames ∧ ¬ (plusKinds Cat ws).colour a) →
      SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s D tm →
      SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s (crossWraps Cat ws s rs D) (nestTm Cat ws dimE s rs tm)
  | [], D, tm, _, _, hD => hD
  | r :: rs, D, tm, hr, ho, hD => by
      have ih := wraps_ok h hv hvl hPA s rs (fun r' h' => hr r' (List.mem_cons_of_mem _ h'))
        (fun r' h' => ho r' (List.mem_cons_of_mem _ h')) hD
      have hX : portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws r.1, r.2) = oflat Cat ws r.1 r.2 := by
        rw [port_flat (hr r (List.mem_cons_self))]; cases r.2 <;> rfl
      exact wrap_ok h hv hvl hPA s (h.portOK_flat (hr r (List.mem_cons_self)) r.2) hX rfl (ho r (List.mem_cons_self)) ih

/-- **The crossings by the blocks are the crossing by the string** of the blocks. -/
theorem nestTm_eqOn (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (s : Bool) :
    ∀ (rs : List (ℕ × Bool)) (tm : NVal), rs ≠ [] → tm.src = [Cat.colourLetter s false] →
      (∀ r ∈ rs, ∀ a ∈ oflat Cat ws r.1 r.2, a.1 ∈ Cat.oldNames) →
      NVal.EqOn dimE (nestTm Cat ws dimE s rs tm)
        (crossTm dimE (Cat.colourLetter s false) (rs.flatMap fun r => oflat Cat ws r.1 r.2)
          (Cat.crossRightV dimE s false [rs.flatMap fun r => oflat Cat ws r.1 r.2]) tm)
  | [], _, h, _, _ => absurd rfl h
  | [r], tm, _, _, _ => by simp [nestTm]; exact NVal.EqOn.refl _
  | r :: r' :: rest, tm, _, hs, ho => by
      have ih := nestTm_eqOn hPA s (r' :: rest) tm (by simp) hs (fun x hx => ho x (List.mem_cons_of_mem _ hx))
      set U := oflat Cat ws r.1 r.2
      set V := (r' :: rest).flatMap fun r => oflat Cat ws r.1 r.2
      have hUo : ∀ a ∈ U, a.1 ∈ Cat.oldNames := ho r List.mem_cons_self
      have hVo : ∀ a ∈ V, a.1 ∈ Cat.oldNames := by
        intro a ha
        obtain ⟨x, hx, hax⟩ := List.mem_flatMap.mp ha
        exact ho x (List.mem_cons_of_mem _ hx) a hax
      have e1 : nestTm Cat ws dimE s (r :: r' :: rest) tm =
          crossTm dimE (Cat.colourLetter s false) U (Cat.crossRightV dimE s false [U])
            (nestTm Cat ws dimE s (r' :: rest) tm) := rfl
      rw [e1]
      refine (crossTm_congr _ U _ ih (by rw [crossRightV_tgt]; simp) (by rw [crossRightV_src]; simp)
        (by simp [nestTm, crossTm, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf])).trans ?_
      have hflat : (r :: r' :: rest).flatMap (fun r => oflat Cat ws r.1 r.2) = U ++ V := by simp [U, V]
      rw [hflat]
      refine crossSplit_eqOn dimE _ U V _ _ _ tm (Cat.crossLeftV dimE s false [WordNode.dualWord U]).f
        (Cat.crossLeftV dimE s false [WordNode.dualWord V]).f
        (Cat.crossLeftV dimE s false [WordNode.dualWord (U ++ V)]).f
        (by rw [crossRightV_src]; simp) (by rw [crossRightV_tgt]; simp) (by rw [crossRightV_src]; simp)
        (by rw [crossRightV_tgt]; simp) (by rw [crossRightV_src]; simp) (by rw [crossRightV_tgt]; simp) hs
        (fun y z v x vy vz hv hx => crossRightV_one_f Cat dimE s U vy vz hv hx)
        (fun y z v x vy vz hv hx => crossRightV_one_f Cat dimE s V vy vz hv hx)
        (fun y z v x vy vz hv hx => crossRightV_one_f Cat dimE s (U ++ V) vy vz hv hx) ?_
      intro yU yV zU zV v x vyU vyV vzU vzV hv hx
      have hold : ∀ a ∈ ([WordNode.dualWord V] ++ [WordNode.dualWord U]).flatten, a.1 ∈ Cat.oldNames := by
        intro a ha
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at ha
        rcases ha with ha | ha
        · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
          obtain ⟨b, hb, rfl⟩ := ha; exact hVo b hb
        · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
          obtain ⟨b, hb, rfl⟩ := ha; exact hUo b hb
      have e := hPA s [WordNode.dualWord (U ++ V)] ([WordNode.dualWord V] ++ [WordNode.dualWord U]) (by simp)
        (by simpa using hold)
      have vzr : Valid dimE (WordNode.dualWord V) zV.reverse := valid_dualWord_reverse vzV
      have vzu : Valid dimE (WordNode.dualWord U) zU.reverse := valid_dualWord_reverse vzU
      have vyr : Valid dimE (WordNode.dualWord V) yV.reverse := valid_dualWord_reverse vyV
      have vyu : Valid dimE (WordNode.dualWord U) yU.reverse := valid_dualWord_reverse vyU
      have vo : Valid dimE (Cat.crossLeftV dimE s false [WordNode.dualWord (U ++ V)]).tgt
          ([v] ++ (zU ++ zV).reverse) := by
        rw [crossLeftV_one_tgt, WordNode.dualWord_append]
        simp only [List.reverse_append]
        exact List.Forall₂.cons hv (valid_append_iff.mpr ⟨zV.reverse, zU.reverse, rfl, vzr, vzu⟩)
      have vi : Valid dimE (Cat.crossLeftV dimE s false [WordNode.dualWord (U ++ V)]).src
          ((yU ++ yV).reverse ++ [x]) := by
        rw [crossLeftV_one_src, WordNode.dualWord_append]
        simp only [List.reverse_append]
        exact valid_append_iff.mpr ⟨_, [x], rfl, valid_append_iff.mpr ⟨yV.reverse, yU.reverse, rfl, vyr, vyu⟩,
          valid_one_of dimE hx⟩
      rw [e.2.2 _ _ vo vi, show [v] ++ (zU ++ zV).reverse = [v] ++ (zV.reverse ++ zU.reverse) by simp,
        show (yU ++ yV).reverse ++ [x] = (yV.reverse ++ yU.reverse) ++ [x] by simp]
      exact crossLeftV_append_f Cat dimE s false [WordNode.dualWord V] [WordNode.dualWord U] (O1 := zV.reverse)
        (O2 := zU.reverse) (u1 := yV.reverse) (u2 := yU.reverse) (by simpa using vzr)
        (by simpa using vyr) (by simpa using vzu) (by simpa using vyu) hx

/-- **A crossing string cut into blocks** keeps the disc of the subtree right: the wraps by the blocks have the
value of the crossing by the whole string. -/
theorem split_ok {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = wholeWord wk a) (h : PieceHyps Cat ws dimE)
    (hB : Backward ws) (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (s : Bool) {q : ℕ} (hq : q < ws.length) (b : Bool)
    (cuts : List ℕ) (ho : ∀ a ∈ oflat Cat ws q b, a.1 ∈ Cat.oldNames ∧ ¬ (plusKinds Cat ws).colour a)
    {D : Disc Letter (Piece P)} {tm : NVal} (hD : SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s D tm) :
    SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s (crossWraps Cat ws s (refsCut Cat ws (q + 1) q b cuts) D)
      (crossTm dimE (Cat.colourLetter s false) (oflat Cat ws q b) (Cat.crossRightV dimE s false [oflat Cat ws q b]) tm) ∧
    Disc.front (plusKinds Cat ws) (crossWraps Cat ws s (refsCut Cat ws (q + 1) q b cuts) D) =
      oflat Cat ws q b ++ (Disc.front (plusKinds Cat ws) D ++ WordNode.dualWord (oflat Cat ws q b)) := by
  obtain ⟨hsp, hlt⟩ := refsCut_spell hwl hB (q + 1) q b cuts hq
  have hbo : ∀ r ∈ refsCut Cat ws (q + 1) q b cuts, ∀ a ∈ oflat Cat ws r.1 r.2,
      a.1 ∈ Cat.oldNames ∧ ¬ (plusKinds Cat ws).colour a := by
    intro r hr a ha
    exact ho a (by rw [← hsp]; exact List.mem_flatMap.mpr ⟨r, hr, ha⟩)
  have hw := wraps_ok h hv hvl hPA s _ hlt hbo hD
  have he := nestTm_eqOn hPA s _ tm (refsCut_ne_nil (q + 1) q b cuts) hD.2.2.1 (fun r hr a ha => (hbo r hr a ha).1)
  rw [hsp] at he
  refine ⟨subOK_congr hw he, ?_⟩
  rw [front_crossWraps s hB _ D hlt, hsp]

/-- **A cup can be placed inside the wraps by the blocks** at the start of the front inside, shifted by the string
of the blocks. -/
theorem placeable_crossWraps (s : Bool) (hB : Backward ws) :
    ∀ (rs : List (ℕ × Bool)) (D : Disc Letter (Piece P)) (k : ℕ), (∀ r ∈ rs, r.1 < ws.length) →
      k ≤ (Disc.front (plusKinds Cat ws) D).length → Disc.Placeable (plusKinds Cat ws) D k →
      Disc.Placeable (plusKinds Cat ws) (crossWraps Cat ws s rs D)
        ((rs.flatMap fun r => oflat Cat ws r.1 r.2).length + k)
  | [], D, k, _, _, hk => by simpa [crossWraps] using hk
  | r :: rs, D, k, hr, hkl, hk => by
      have hr' : ∀ r' ∈ rs, r'.1 < ws.length := fun r' h' => hr r' (List.mem_cons_of_mem _ h')
      have ih := placeable_crossWraps s hB rs D k hr' hkl hk
      have hX : Cat.pws ws [(Cat.flatAddr ws r.1, r.2)] = oflat Cat ws r.1 r.2 := by
        rw [pws_single, port_flat (hr r (List.mem_cons_self))]; cases r.2 <;> rfl
      have e : crossWraps Cat ws s (r :: rs) D =
          crossWrap Cat ws s [(Cat.flatAddr ws r.1, r.2)] (crossWraps Cat ws s rs D) := rfl
      have hf := front_crossWraps (Cat := Cat) s hB rs D hr'
      rw [e]
      right; right
      simp only [hX, List.flatMap_cons, List.length_append]
      refine ⟨by omega, ?_, ?_⟩
      · rw [hf]; simp only [List.length_append]; omega
      · rw [show (oflat Cat ws r.1 r.2).length + (rs.flatMap fun r => oflat Cat ws r.1 r.2).length + k -
          (oflat Cat ws r.1 r.2).length = (rs.flatMap fun r => oflat Cat ws r.1 r.2).length + k by omega]
        exact ih

end Blocks

end SymPlGH.Paper.Section14Composite
