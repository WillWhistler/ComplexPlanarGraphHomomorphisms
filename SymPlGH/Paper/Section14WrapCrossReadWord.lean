module

public import SymPlGH.Paper.Section14WrapCrossGateWord

/-!
# The read cup and the read cap of a whole string at matched slots (Lemma 14.51)

In the proof of Lemma 14.51 the cup of a numbered letter pairs a summand with its image under the matching. At a
crossing wrap by a string `w` of several letters the colour passes the string from its left by the bent crossing of the
read cup and the read cap of `w`. The genuine cup of a string is nested from the cups of its letters, the outer letter
outermost; when the cup of every letter factors at a slot read on both of its legs, the readers of the output of the
cup of the string reading the letter numbered `k` and its dual at `ns k` factor through it (`crossFac_wordCup`).

* `crossFac_castTarget_of`: factoring through a map read on a cast target;
* `crossFac_wordCup`: **the genuine cup of a string factors at matched slots**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct SymPlGH.Paper.Section14Record
open SymPlGH SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section ReadWord

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **Factoring through a map with its target cast**, at heterogeneously equal labels. -/
theorem crossFac_castTarget_of {u v v' : List (Fin R.letters)} (h : v = v') (e : OExpr R.signature u v)
    (p : ℕ → Option ℕ) (ℓ : Expr.Labels R.Perms R.readerCount (castTarget h e))
    (hc : R.ConsistentNode laws (castTarget h e) ℓ)
    (he : ∀ ℓe : Expr.Labels R.Perms R.readerCount e, HEq ℓe ℓ → R.ConsistentNode laws e ℓe →
      CrossFac (R.selAtO laws v p) (R.unitOf laws e ℓe)) :
    CrossFac (R.selAtO laws v' p) (R.unitOf laws (castTarget h e) ℓ) := by
  subst h
  exact he ℓ HEq.rfl hc

variable (lo : Letter → Fin R.letters) (cupL : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)])

set_option maxHeartbeats 4000000 in
/-- **The genuine cup of a string factors at matched slots** (Lemma 14.51): when the cups of the strings are forced and
the cup of every letter factors at every slot read on both of its legs, at consistent labels the readers of the output
of the cup of a string `w` reading its letter numbered `k` (from the outside in) and the dual of that letter at `ns k`
factor through it. -/
theorem crossFac_wordCup (hF : ∀ w : Word, Forced R laws (wordCup lo cupL w)) :
    ∀ (w : Word), (∀ a ∈ w, ∀ (n : ℕ) (ℓ : Expr.Labels R.Perms R.readerCount (cupL a)),
      R.ConsistentNode laws (cupL a) ℓ →
      CrossFac (R.selAtO laws [lo a, lo (dualLetter a)] (optPos [some n, some n])) (R.unitOf laws (cupL a) ℓ)) →
    ∀ (ns : ℕ → ℕ) (ν : Expr.Labels R.Perms R.readerCount (wordCup lo cupL w)),
      R.ConsistentNode laws (wordCup lo cupL w) ν →
      CrossFac (R.selAtO laws ((w ++ WordNode.dualWord w).map lo) (bandCupPos w.length ns))
        (R.unitOf laws (wordCup lo cupL w) ν)
  | [], _, _, ν, hc => by
      change CrossFac (R.selAtO laws ([] : List (Fin R.letters)) _)
        (R.unitOf laws (Expr.id ([] : List (Fin R.letters))) ν)
      refine ⟨1, ?_⟩
      rw [R.unitOf_id laws [] ν hc, Matrix.one_mul, Matrix.mul_one]
  | a :: w, hcup, ns, ν, hc => by
      classical
      refine crossFac_castTarget_of laws (wordCup_eq lo a w) _ _ ν hc (fun ν' _ hc => ?_)
      set W := (w ++ WordNode.dualWord w).map lo with hW
      have hWl : W.length = 2 * w.length := by
        rw [hW, List.length_map, List.length_append, Record.Direct.length_dualWord]; omega
      have hc' : R.ConsistentNode laws (Expr.comp (cupL a) (Expr.tensor (Expr.tensor (Expr.id [lo a])
          (wordCup lo cupL w)) (Expr.id [lo (dualLetter a)]))) ν' := hc
      have IH := crossFac_wordCup hF w (fun b hb => hcup b (List.mem_cons_of_mem _ hb)) (fun k => ns (k + 1)) ν'.2.2.2.1.2.2 hc'.2.1.1.2.1
      have htop : R.topLabel (wordCup lo cupL w) ν'.2.2.2.1.2.2 = 1 :=
        forced_topLabel _ (hF w) _ hc'.2.1.1.2.1
      have h0 : LayerOK (R.selAtO laws W (bandCupPos w.length (fun k => ns (k + 1))))
          (R.unitOf laws (wordCup lo cupL w) ν'.2.2.2.1.2.2) (R.selAtO laws [] (fun _ => none)) :=
        ⟨by simp [RecordDatum.selAtO], IH.dich⟩
      have hL1 := layerOK_tensor_id_left_reads laws [lo a] (wordCup lo cupL w) ν'.2.2.2.1 hc'.2.1.1 htop
        (optPos [some (ns 0)]) (fun _ => none) _ h0
      have hL2 := layerOK_tensor_id_right_reads laws _ [lo (dualLetter a)] ν'.2.2 hc'.2.1 _ _
        (optPos [some (ns 0)]) hL1
      have hR1 := crossFac_tensor_id_left_reads laws [lo a] (wordCup lo cupL w) ν'.2.2.2.1 hc'.2.1.1
        (optPos [some (ns 0)]) _ IH
      have hR2 := crossFac_tensor_id_right_reads laws _ [lo (dualLetter a)] ν'.2.2 hc'.2.1 _
        (optPos [some (ns 0)]) hR1
      have hposI : R.selAtO laws (([lo a] ++ []) ++ [lo (dualLetter a)])
          (R.appendPosO ([lo a] ++ []) (R.appendPosO [lo a] (optPos [some (ns 0)]) (fun _ => none))
            (optPos [some (ns 0)])) =
          R.selAtO laws [lo a, lo (dualLetter a)] (optPos [some (ns 0), some (ns 0)]) := by
        refine R.selAtO_congr laws _ _ _ fun k hk => ?_
        simp only [List.nil_append, List.cons_append, List.append_nil, List.length_cons, List.length_nil] at hk
        rcases k with _ | _ | k
        · simp [RecordDatum.appendPosO, optPos]
        · simp [RecordDatum.appendPosO, optPos]
        · omega
      have hposO : R.selAtO laws (([lo a] ++ W) ++ [lo (dualLetter a)]) (bandCupPos (a :: w).length ns) =
          R.selAtO laws (([lo a] ++ W) ++ [lo (dualLetter a)]) (R.appendPosO ([lo a] ++ W)
            (R.appendPosO [lo a] (optPos [some (ns 0)]) (bandCupPos w.length (fun k => ns (k + 1))))
            (optPos [some (ns 0)])) := by
        refine R.selAtO_congr laws _ _ _ fun k hk => ?_
        simp only [List.length_append, List.length_singleton, hWl] at hk
        unfold RecordDatum.appendPosO bandCupPos
        simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil, hWl]
        rcases k with _ | k
        · simp [optPos]
        · by_cases h1 : k < 2 * w.length
          · by_cases h2 : k < w.length
            · simp [h1, h2, show k + 1 < w.length + 1 by omega, show k + 1 < 1 + 2 * w.length by omega]
            · simp only [h1, h2, show ¬ (k + 1 < w.length + 1) by omega, show k + 1 < 1 + 2 * w.length by omega,
                show ¬ (k + 1 < 1) by omega, show k + 1 - 1 = k by omega, ite_true, ite_false, Option.some.injEq]
              exact congrArg ns (by omega)
          · have hk2 : k = 2 * w.length := by omega
            subst hk2
            simp only [show ¬ (2 * w.length + 1 < w.length + 1) by omega,
              show ¬ (2 * w.length + 1 < 1 + 2 * w.length) by omega,
              show 2 * w.length + 1 - (1 + 2 * w.length) = 0 by omega, ite_false, optPos,
              List.getD_cons_zero]
            exact congrArg (fun t => some (ns t)) (by omega)
      rw [hposI] at hL2
      change CrossFac (R.selAtO laws (([lo a] ++ W) ++ [lo (dualLetter a)]) (bandCupPos (a :: w).length ns))
        (R.unitOf laws (Expr.comp (cupL a) (Expr.tensor (Expr.tensor (Expr.id [lo a]) (wordCup lo cupL w))
          (Expr.id [lo (dualLetter a)]))) ν')
      rw [hposO, R.unitOf_comp laws _ _ ν' hc']
      exact crossFac_comp hL2.1 hR2 (hcup a List.mem_cons_self (ns 0) ν'.2.1 hc'.1)

/-- A right inverse of a product, the readers `S` passing the second map to readers `S'` of the first. -/
theorem mul_rightInv_chain {K : Type} [CommRing K] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] {A : Matrix α β K} {B : Matrix β γ K} {S T : Matrix γ γ K} {S' : Matrix β β K}
    {W₂ : Matrix γ β K} {W₁ : Matrix β α K} (hsq : B * S = S' * B) (h2 : B * T * W₂ = 1) (h1 : A * S' * W₁ = 1) :
    A * B * (S * T) * (W₂ * W₁) = 1 := by
  calc A * B * (S * T) * (W₂ * W₁) = A * (B * S) * T * W₂ * W₁ := by simp only [Matrix.mul_assoc]
    _ = A * S' * (B * T * W₂) * W₁ := by rw [hsq]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h2, Matrix.mul_one, h1]

/-- **A right inverse after the readers passes an identity first map read nowhere.** -/
theorem rightInv_tensor_id_left_reads (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id w) g))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id w) g) ℓ) (p : ℕ → Option ℕ)
    (h : ∃ Wg : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim v') L.K,
      R.unitOf laws g ℓ.2.2 * R.selAtO laws u' p * Wg = 1) :
    ∃ W : Matrix (R.Reg × WordIdx R.letterDim (w ++ u')) (R.Reg × WordIdx R.letterDim (w ++ v')) L.K,
      R.unitOf laws (Expr.tensor (Expr.id w) g) ℓ * R.selAtO laws (w ++ u') (R.appendPosO w (fun _ => none) p) *
        W = 1 := by
  obtain ⟨Wg, hWg⟩ := h
  refine ⟨(passOnR (wordPassage (R.refPassage laws) w) Wg).submatrix (catEquiv w u') (catEquiv w v'), ?_⟩
  rw [R.unitOf_tensor_id_left laws w g ℓ hc, R.selAtO_append_cat laws, R.selAtO_none laws, firstOn_one,
    Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← passOnR_eq_passOn, passOnR_mul,
    passOnR_mul, hWg, passOnR_one, Matrix.submatrix_one_equiv]

/-- **A right inverse after the readers passes an identity second map read nowhere.** -/
theorem rightInv_tensor_id_right_reads {u v : List (Fin R.letters)} (f : Expr R.signature u v)
    (w : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f (Expr.id w)))
    (hc : R.ConsistentNode laws (Expr.tensor f (Expr.id w)) ℓ) (p : ℕ → Option ℕ)
    (h : ∃ Wf : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim v) L.K,
      R.unitOf laws f ℓ.2.1 * R.selAtO laws u p * Wf = 1) :
    ∃ W : Matrix (R.Reg × WordIdx R.letterDim (u ++ w)) (R.Reg × WordIdx R.letterDim (v ++ w)) L.K,
      R.unitOf laws (Expr.tensor f (Expr.id w)) ℓ * R.selAtO laws (u ++ w) (R.appendPosO u p (fun _ => none)) *
        W = 1 := by
  obtain ⟨Wf, hWf⟩ := h
  refine ⟨(firstOnR Wf (WordIdx R.letterDim w)).submatrix (catEquiv u w) (catEquiv v w), ?_⟩
  rw [R.unitOf_tensor_id_right laws f w ℓ hc, R.selAtO_append_cat laws, R.selAtO_none laws, passOn_one,
    Matrix.mul_one, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← firstOnR_eq_firstOn, firstOnR_mul,
    firstOnR_mul, hWf, firstOnR_one, Matrix.submatrix_one_equiv]

/-- **A right inverse after the readers passes a cast of the source**, at heterogeneously equal labels. -/
theorem rightInv_castSource_of {u u' v : List (Fin R.letters)} (h : u = u') (e : OExpr R.signature u v)
    (p : ℕ → Option ℕ) (ℓ : Expr.Labels R.Perms R.readerCount (castSource h e))
    (hc : R.ConsistentNode laws (castSource h e) ℓ)
    (he : ∀ ℓe : Expr.Labels R.Perms R.readerCount e, HEq ℓe ℓ → R.ConsistentNode laws e ℓe →
      ∃ W : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim v) L.K,
        R.unitOf laws e ℓe * R.selAtO laws u p * W = 1) :
    ∃ W : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim v) L.K,
      R.unitOf laws (castSource h e) ℓ * R.selAtO laws u' p * W = 1 := by
  subst h
  exact he ℓ HEq.rfl hc

/-- **Readers at disjoint positions multiply**: the readers at the positions of `p` and of `p'`, nowhere both, are the
readers at their union. -/
theorem selAtO_mul_disjoint : ∀ (u : List (Fin R.letters)) (p p' q : ℕ → Option ℕ),
    (∀ k < u.length, (p k = none ∧ p' k = q k) ∨ (p' k = none ∧ p k = q k)) →
    R.selAtO laws u p * R.selAtO laws u p' = R.selAtO laws u q
  | [], _, _, _, _ => by simp [RecordDatum.selAtO]
  | a :: u, p, p', q, h => by
      rw [R.selAtO_mul_selAtO_split laws a u p p',
        selAtO_mul_disjoint u _ _ (fun k => q (k + 1)) (fun k hk => h (k + 1) (by simp; omega))]
      have h0 : R.readerAtO a (p 0) * R.readerAtO a (p' 0) = R.readerAtO a (q 0) := by
        rcases h 0 (by simp) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; simp [RecordDatum.readerAtO]
        · rw [h1, h2]; simp [RecordDatum.readerAtO]
      rw [h0]
      rfl

/-- **The slots of the input of the cap of a string of `m` letters**: the dual letters (the dual of the letter numbered
`m - 1 - k` at position `k`) and then the letters, each read at the number of its letter. -/
def capPos (m : ℕ) (ns : ℕ → ℕ) (k : ℕ) : Option ℕ := if k < m then some (ns (m - 1 - k)) else some (ns (k - m))

variable (capL : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] [])

set_option maxHeartbeats 4000000 in
/-- **The genuine cap of a string has a right inverse after the readers of its input at matched slots** (Lemma
14.51): when the caps of the letters are forced and have a right inverse after the readers of their two legs at a common
slot of both letters, at consistent labels the cap of a string `w`, after the readers of its letters and their duals at
the numbers `ns` of the letters, has a right inverse. -/
theorem rightInv_wordCap (hF : ∀ a : Letter, Forced R laws (capL a)) :
    ∀ (w : Word), (∀ a ∈ w, ∀ (n : ℕ), n < R.readerCount (lo (dualLetter a)) → n < R.readerCount (lo a) →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (capL a)), R.ConsistentNode laws (capL a) ℓ →
      ∃ W : Matrix (R.Reg × WordIdx R.letterDim [lo (dualLetter a), lo a]) (R.Reg × WordIdx R.letterDim []) L.K,
        R.unitOf laws (capL a) ℓ * R.selAtO laws [lo (dualLetter a), lo a] (optPos [some n, some n]) * W = 1) →
    ∀ (ns : ℕ → ℕ), (∀ k (hk : k < w.length), ns k < R.readerCount (lo (dualLetter w[k])) ∧
        ns k < R.readerCount (lo w[k])) →
      ∀ (ν : Expr.Labels R.Perms R.readerCount (wordCap lo capL w)), R.ConsistentNode laws (wordCap lo capL w) ν →
      ∃ W : Matrix (R.Reg × WordIdx R.letterDim ((WordNode.dualWord w ++ w).map lo))
          (R.Reg × WordIdx R.letterDim []) L.K,
        R.unitOf laws (wordCap lo capL w) ν * R.selAtO laws ((WordNode.dualWord w ++ w).map lo)
          (capPos w.length ns) * W = 1
  | [], _, _, _, ν, hc => by
      change ∃ W : Matrix (R.Reg × WordIdx R.letterDim ([] : List (Fin R.letters)))
          (R.Reg × WordIdx R.letterDim []) L.K,
        R.unitOf laws (Expr.id ([] : List (Fin R.letters))) ν * R.selAtO laws [] _ * W = 1
      refine ⟨1, ?_⟩
      rw [R.unitOf_id laws [] ν hc]
      simp [RecordDatum.selAtO]
  | a :: w, hcap, ns, hb, ν, hc => by
      classical
      refine rightInv_castSource_of laws (wordCap_eq lo a w) _ _ ν hc (fun ν' _ hc' => ?_)
      set dW := (WordNode.dualWord w).map lo with hdW
      set Ww := w.map lo with hWw
      have hdl : dW.length = w.length := by rw [hdW, List.length_map, Record.Direct.length_dualWord]
      have hwl : Ww.length = w.length := by rw [hWw, List.length_map]
      have hc2 : R.ConsistentNode laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id dW) (capL a)) (Expr.id Ww))
          (castSource (wordCap_mid lo w) (wordCap lo capL w))) ν' := hc'
      have hcL := hc2.1
      have hcT := hcL.1
      -- the inner cap after its readers
      obtain ⟨W₁, hW₁⟩ : ∃ W₁ : Matrix (R.Reg × WordIdx R.letterDim ((dW ++ []) ++ Ww))
          (R.Reg × WordIdx R.letterDim []) L.K,
          R.unitOf laws (castSource (wordCap_mid lo w) (wordCap lo capL w)) ν'.2.2 *
            R.selAtO laws ((dW ++ []) ++ Ww) (capPos w.length (fun k => ns (k + 1))) * W₁ = 1 :=
        rightInv_castSource_of laws (wordCap_mid lo w) _ _ ν'.2.2 hc2.2.1 (fun νi _ hci =>
          rightInv_wordCap hF w (fun b hb => hcap b (List.mem_cons_of_mem _ hb)) (fun k => ns (k + 1)) (fun k hk => hb (k + 1) (by simp; omega)) νi hci)
      -- the layer of the cap of the outer letter, after its readers
      have hA := hb 0 (by simp)
      obtain ⟨W₂, hW₂⟩ := rightInv_tensor_id_right_reads laws _ Ww ν'.2.1 hcL
        (R.appendPosO dW (fun _ => none) (optPos [some (ns 0), some (ns 0)]))
        (rightInv_tensor_id_left_reads laws dW (capL a) ν'.2.1.2.1 hcT _
          (hcap a List.mem_cons_self (ns 0) hA.1 hA.2 _ hcT.2.1))
      -- the readers of the outer positions pass the layer
      have htopA : R.topLabel (capL a) ν'.2.1.2.1.2.2 = 1 := forced_topLabel _ (hF a) _ hcT.2.1
      have sqT := R.unitOf_tensor_square laws (Expr.id dW) (capL a) ν'.2.1.2.1 hcT htopA
        (R.unitOf_id_square laws dW _ hcT.1 (capPos w.length (fun k => ns (k + 1))))
        (R.unitOf_none_square laws (capL a) ν'.2.1.2.1.2.2)
      have sqL := R.unitOf_tensor_square laws _ (Expr.id Ww) ν'.2.1 hcL hcL.2.1 sqT
        (R.unitOf_id_square laws Ww _ hcL.2.1 (fun k => some (ns (k + 1))))
      -- the readers of the input split into the outer positions and the outer letter
      have hsplit : R.selAtO laws ((dW ++ [lo (dualLetter a), lo a]) ++ Ww)
          (R.appendPosO (dW ++ [lo (dualLetter a), lo a])
            (R.appendPosO dW (capPos w.length (fun k => ns (k + 1))) (fun _ => none))
            (fun k => some (ns (k + 1)))) *
          R.selAtO laws ((dW ++ [lo (dualLetter a), lo a]) ++ Ww)
            (R.appendPosO (dW ++ [lo (dualLetter a), lo a])
              (R.appendPosO dW (fun _ => none) (optPos [some (ns 0), some (ns 0)])) (fun _ => none)) =
          R.selAtO laws ((dW ++ [lo (dualLetter a), lo a]) ++ Ww) (capPos (a :: w).length ns) := by
        refine selAtO_mul_disjoint laws _ _ _ _ fun k hk => ?_
        simp only [List.length_append, List.length_cons, List.length_nil, hdl, hwl] at hk
        unfold RecordDatum.appendPosO capPos
        simp only [List.length_append, List.length_cons, List.length_nil, hdl, hwl]
        by_cases h1 : k < w.length
        · right
          refine ⟨by simp [h1, show k < w.length + 2 by omega], ?_⟩
          simp only [h1, show k < w.length + 2 by omega, show k < w.length + 1 by omega, ite_true]
          exact congrArg (fun t => some (ns t)) (by omega)
        · by_cases h2 : k < w.length + 2
          · left
            refine ⟨by simp [h1, h2], ?_⟩
            simp only [h1, h2, ite_true, ite_false]
            rcases Nat.lt_or_ge k (w.length + 1) with h3 | h3
            · have : k = w.length := by omega
              subst this
              simp [optPos]
            · have : k = w.length + 1 := by omega
              subst this
              simp [optPos]
          · right
            refine ⟨by simp [h2], ?_⟩
            simp only [h1, h2, ite_false, show ¬ k < w.length + 1 by omega]
            exact congrArg (fun t => some (ns t)) (by omega)
      have hout : R.selAtO laws ((dW ++ []) ++ Ww) (R.appendPosO (dW ++ [])
          (R.appendPosO dW (capPos w.length (fun k => ns (k + 1))) (fun _ => none)) (fun k => some (ns (k + 1)))) =
          R.selAtO laws ((dW ++ []) ++ Ww) (capPos w.length (fun k => ns (k + 1))) := by
        refine R.selAtO_congr laws _ _ _ fun k hk => ?_
        simp only [List.length_append, List.length_nil, hdl, hwl] at hk
        unfold RecordDatum.appendPosO capPos
        simp only [List.length_append, List.length_nil, hdl, Nat.add_zero]
        by_cases h1 : k < w.length <;> simp [h1]
      rw [hout] at sqL
      refine ⟨W₂ * W₁, ?_⟩
      rw [R.unitOf_comp laws _ _ ν' hc2, ← hsplit]
      exact mul_rightInv_chain sqL hW₂ hW₁

end ReadWord

end SymPlGH.Paper.StepsDiscs
