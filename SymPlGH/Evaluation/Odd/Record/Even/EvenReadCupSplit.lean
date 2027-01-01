module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalForced
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalFallback
public import SymPlGH.Even.Direct.RecordSelectLayers
public import SymPlGH.Even.Direct.WordCupAppend

/-!
# Terms at consistent labels in the opened calculus, and the split of a read cup

Lemma 14.23 (Lemma 14.37: the genuine cup of a word, read at its output),
Lemmas 13.25 and 14.37 (the
composition and tensor rules of opened maps).

At consistent labels the term of a composite is the opened composite of the terms of its arms and the
term of a tensor product is the opened tensor product (`termOf_comp_of`, `termOf_tensor_of`): all terms
are left-linear, so they are determined by their values at the unit. A layer of readers is the opened
map of the transported readers at its slots (`oreadsAt`, `termOf_readsOn_of`), a bimodule map
(`obimod_oreadsAt`); on a concatenation it is the tensor product of the layers of the two parts
(`oreadsAt_append`). The term of a forced expression commutes with left multiplication on `R`
(`leftComm_termOf_forced`), so it is a bimodule map.

The split of a read cup (`readSplit_core`): a reader layer on `x · y yᵛ · xᵛ` after the cup of `y`
inserted between `x` and `xᵛ` is the read cup of `y` inserted after the reader layer on `x · xᵛ`. Both
sides are the tensor product of the readers of `x`, the read cup of `y` and the readers of `xᵛ` by the
interchange law, the cup of `y` passing the readers of `xᵛ` because it is natural. No relation between
the slots of the two legs of a letter is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (Forced OExpr readsOn readsPos castSource castTarget)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

namespace RecordDatum

/-! ## Terms at consistent labels -/

/-- Left-linear opened maps with the same value at the unit are equal. -/
theorem eq_of_atUnit {u v : List (Fin R.letters)} {F G : R.OMap u v} (hF : R.LeftLinear F) (hG : R.LeftLinear G)
    (h : atUnit (R.regAlgebra laws) F = atUnit (R.regAlgebra laws) G) : F = G := by
  rw [R.eq_leftExtend_atUnit laws hF, R.eq_leftExtend_atUnit laws hG, h]

/-- **The term of a consistent composite is the opened composite of the terms of its arms.** -/
theorem termOf_comp_of {u v w : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g)) (hc : R.ConsistentNode laws (Expr.comp f g) ℓ) :
    R.termOf laws (Expr.comp f g) ℓ = ocomp laws (R.termOf laws g ℓ.2.2) (R.termOf laws f ℓ.2.1) := by
  refine eq_of_atUnit laws (R.term_leftLinear laws _ ℓ)
    (R.leftLinear_compNode laws (R.term_leftLinear laws g ℓ.2.2) _) ?_
  rw [ocomp, atUnit_compNode]
  exact R.unitOf_comp laws f g ℓ hc

/-- **The term of a consistent tensor product is the opened tensor product of the terms.** -/
theorem termOf_tensor_of {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature u' v')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)) (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ) :
    R.termOf laws (Expr.tensor f g) ℓ = otensor laws (R.termOf laws f ℓ.2.1) (R.termOf laws g ℓ.2.2) := by
  refine eq_of_atUnit laws (R.term_leftLinear laws _ ℓ) (leftLinear_otensor laws _ _) ?_
  rw [atUnit_otensor]
  exact R.unitOf_tensor laws f g ℓ hc

/-- The term of a consistent identity is the opened identity. -/
theorem termOf_id_of (w : List (Fin R.letters)) (g : Expr.Labels R.Perms R.readerCount (Expr.id (S := R.signature) w))
    (hc : R.ConsistentNode laws (Expr.id w) g) : R.termOf laws (Expr.id w) g = oid laws w := by
  refine eq_of_atUnit laws (R.term_leftLinear laws _ g) (leftLinear_oid laws w) ?_
  rw [oid_eq_leftExtend, atUnit_leftExtend]
  exact R.unitOf_id laws w g hc

/-- Terms are bimodule maps as soon as they commute with left multiplication. -/
theorem obimod_termOf {u v : List (Fin R.letters)} {e : Expr R.signature u v}
    {ℓ : Expr.Labels R.Perms R.readerCount e} (h : R.LeftComm laws (R.termOf laws e ℓ)) :
    R.OBimod laws (R.termOf laws e ℓ) :=
  ⟨R.term_leftLinear laws e ℓ, h, R.term_rightLin laws e ℓ⟩

/-- Every term is right-linear at the unit. -/
theorem olin_termOf {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : R.OLin laws (R.termOf laws e ℓ) :=
  R.term_rightLin laws e ℓ

/-- **The term of a forced expression commutes with left multiplication** (its coupons are natural). -/
theorem leftComm_termOf_forced : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e), Forced R laws e → R.ConsistentNode laws e ℓ →
      R.LeftComm laws (R.termOf laws e ℓ)
  | _, _, .coupon k, g, hF, hc => by
      intro x
      change _ * R.unitOf laws (Expr.coupon k) g = R.unitOf laws (Expr.coupon k) g * _
      rw [unitOf_forced (Expr.coupon k) g hF hc]
      exact (hF x).symm
  | _, _, .id w, g, _, hc => by
      rw [termOf_id_of laws w g hc]
      exact leftComm_oid laws w
  | _, _, .read _, _, hF, _ => hF.elim
  | _, _, .comp f g, ℓ, hF, hc => by
      rw [termOf_comp_of laws f g ℓ hc]
      exact (obimod_ocomp (obimod_termOf laws (leftComm_termOf_forced g ℓ.2.2 hF.2 hc.2.1))
        (obimod_termOf laws (leftComm_termOf_forced f ℓ.2.1 hF.1 hc.1))).2.1
  | _, _, .tensor f g, ℓ, hF, hc => by
      rw [termOf_tensor_of laws f g ℓ hc]
      exact (obimod_otensor (obimod_termOf laws (leftComm_termOf_forced f ℓ.2.1 hF.1 hc.1))
        (obimod_termOf laws (leftComm_termOf_forced g ℓ.2.2 hF.2 hc.2.1))).2.1

/-- The term of an expression with its source word cast along `u = u'`, at the corresponding labels, is the cast of
the term of the expression. -/
theorem termOf_castSource {u u' v : List (Fin R.letters)} (h : u = u') (e : OExpr R.signature u v)
    (ℓ' : Expr.Labels R.Perms R.readerCount (castSource h e)) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (hq : HEq ℓ' ℓ) : R.termOf laws (castSource h e) ℓ' = ocast R h rfl (R.termOf laws e ℓ) := by
  subst h
  cases hq
  rfl

/-! ## Reader layers -/

/-- **The opened reader layer** of a word at the positions `p`: the transported readers, extended on
the left. -/
def oreadsAt (u : List (Fin R.letters)) (p : ℕ → ℕ) : R.OMap u u :=
  leftExtend (R.regAlgebra laws) (R.selAt laws u p)

/-- The opened reads of the word `u` at the positions `p`, evaluated at the unit, are the selection of `u` at `p`. -/
theorem atUnit_oreadsAt (u : List (Fin R.letters)) (p : ℕ → ℕ) :
    atUnit (R.regAlgebra laws) (oreadsAt laws u p) = R.selAt laws u p :=
  atUnit_leftExtend _ _

/-- **A reader layer is a bimodule map.** -/
theorem obimod_oreadsAt (u : List (Fin R.letters)) (p : ℕ → ℕ) : R.OBimod laws (oreadsAt laws u p) := by
  refine ⟨R.leftLinear_leftExtend laws _, fun x => ?_, ?_⟩
  · rw [atUnit_oreadsAt]
    exact R.selAt_leftLinear laws u p x
  · unfold OLin
    rw [atUnit_oreadsAt]
    exact R.selAt_rightLin laws u p

/-- **The term of a consistent layer of readers** is the opened reader layer at its slots. -/
theorem termOf_readsOn_of (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls))
    (hc : R.ConsistentNode laws (readsOn ls) ℓ) :
    R.termOf laws (readsOn ls) ℓ = oreadsAt laws ls (readsPos ls ℓ) := by
  refine eq_of_atUnit laws (R.term_leftLinear laws _ ℓ) (obimod_oreadsAt laws _ _).1 ?_
  rw [atUnit_oreadsAt]
  exact SymPlGH.Record.Direct.unitOf_readsOn laws ls ℓ hc

/-- Acting on the first factor by `S` times the inverse passage of `P` is the first-factor action of `S` followed by
the inverse passage of `P` on the first factor. -/
theorem onFirst_cinv_eq {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (P : RefPassage R.Reg Y L.K) (S : Matrix (R.Reg × Y) (R.Reg × Y) L.K) :
    onFirst (S * P.cinv) Y' = firstOn S Y' * passFirstInv P Y' := by
  ext ⟨i, y, y'⟩ ⟨z, a, x'⟩
  simp only [onFirst, firstOn, passFirstInv, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The reader layer of a concatenation is the tensor product of the reader layers of the parts.** -/
theorem oreadsAt_append (u u' : List (Fin R.letters)) (p p' : ℕ → ℕ) :
    oreadsAt laws (u ++ u') (R.appendPos u p p') = otensor laws (oreadsAt laws u p) (oreadsAt laws u' p') := by
  refine eq_of_atUnit laws (obimod_oreadsAt laws _ _).1 (leftLinear_otensor laws _ _) ?_
  rw [atUnit_otensor, atUnit_oreadsAt, R.selAt_append laws, tensorConj_eq, atUnit_oreadsAt, atUnit_oreadsAt,
    onFirst_cinv_eq]
  simp only [passOn, Matrix.mul_assoc]

/-- Positions that agree on a word give the same transported readers. -/
theorem selAt_congr : ∀ (u : List (Fin R.letters)) {p q : ℕ → ℕ}, R.Agree u p q → R.selAt laws u p = R.selAt laws u q
  | [], _, _, _ => rfl
  | a :: u, p, q, h => by
      simp only [RecordDatum.selAt]
      rw [h 0 (by simp), selAt_congr u (fun k hk => h (k + 1) (by simp; omega))]

/-- The opened reads of `u` depend only on the positions at the letters of `u`: positions that agree on `u` give the
same reads. -/
theorem oreadsAt_congr (u : List (Fin R.letters)) {p q : ℕ → ℕ} (h : R.Agree u p q) :
    oreadsAt laws u p = oreadsAt laws u q := by
  rw [oreadsAt, oreadsAt, selAt_congr laws u h]

/-- The opened reads of the empty word are the identity. -/
theorem oreadsAt_nil (p : ℕ → ℕ) : oreadsAt laws [] p = oid laws [] := by
  rw [oreadsAt, oid_eq_leftExtend]
  rfl

/-- **The split of a read cup in the opened calculus**: the reader layer on `x · y yᵛ · xᵛ` after the cup
`C` of `y` inserted between `x` and `xᵛ` is the read cup of `y` inserted after the reader layer on
`x · xᵛ`, at the same slots. -/
theorem readSplit_core (lx Ly lxv : List (Fin R.letters)) (C : R.OMap [] Ly) (hC : R.OBimod laws C)
    (P Px py : ℕ → ℕ)
    (hP : R.Agree ((lx ++ Ly) ++ lxv) P (R.appendPos (lx ++ Ly) (R.appendPos lx Px py)
      (fun k => Px (k + lx.length)))) :
    ocomp laws (oreadsAt laws ((lx ++ Ly) ++ lxv) P)
        (otensor laws (otensor laws (oid laws lx) C) (oid laws lxv)) =
      ocomp laws (otensor laws (otensor laws (oid laws lx) (ocomp laws (oreadsAt laws Ly py) C)) (oid laws lxv))
        (oreadsAt laws ((lx ++ []) ++ lxv) Px) := by
  have hPx : R.Agree ((lx ++ []) ++ lxv) Px (R.appendPos (lx ++ []) (R.appendPos lx Px (fun _ => 0))
      (fun k => Px (k + (lx ++ []).length))) := by
    intro k _
    simp only [RecordDatum.appendPos, List.append_nil]
    by_cases h : k < lx.length
    · simp [h]
    · simp only [h, ↓reduceIte]
      congr 1
      omega
  rw [oreadsAt_congr laws _ hP, oreadsAt_congr laws _ hPx, oreadsAt_append, oreadsAt_append, oreadsAt_append,
    oreadsAt_append, oreadsAt_nil]
  have bRx := obimod_oreadsAt laws lx Px
  have bRy := obimod_oreadsAt laws Ly py
  have bRxv := obimod_oreadsAt laws lxv (fun k => Px (k + lx.length))
  have bRxv' := obimod_oreadsAt laws lxv (fun k => Px (k + (lx ++ []).length))
  have e1 : (fun k => Px (k + (lx ++ []).length)) = fun k => Px (k + lx.length) := by
    simp only [List.append_nil]
  rw [e1]
  -- the left side
  rw [otensor_ocomp laws _ _ _ _ (olin_otensor (olin_oid (laws := laws) lx) hC.2.2) bRxv.2.1,
    otensor_ocomp laws _ _ _ _ (olin_oid (laws := laws) lx) bRy.2.1, ocomp_oid_right, ocomp_oid_right]
  -- the right side
  have bRC := obimod_ocomp bRy hC
  rw [otensor_ocomp laws _ _ _ _ (olin_otensor bRx.2.2 (olin_oid (laws := laws) [])) (leftComm_oid laws lxv),
    otensor_ocomp laws _ _ _ _ bRx.2.2 bRC.2.1, ocomp_oid_left laws _ bRx.1, ocomp_oid_right,
    ocomp_oid_left laws _ bRxv.1]

/-- **The split of a read cup at a concatenation, at the unit** (Section 14): the cup `C` of
`x y`, read on `x · y yᵛ · xᵛ`, has the value at the unit of the read cup of `x` followed by the read cup
of `y` inserted between `x` and `xᵛ`, when `C` has the value of the cup of `x` followed by the cup of `y`
so inserted and the slots agree. -/
theorem unitOf_readSplit {lx Ly lxv L Lx : List (Fin R.letters)} (hL : (lx ++ Ly) ++ lxv = L)
    (hs : (lx ++ []) ++ lxv = Lx) (C : OExpr R.signature [] L) (Cx : OExpr R.signature [] Lx)
    (Cy : OExpr R.signature [] Ly) (hFC : Forced R laws C) (hFx : Forced R laws Cx) (hFy : Forced R laws Cy)
    (hv : Expr.value R.letterDim R.signatureMat C = Expr.value R.letterDim R.signatureMat
      (castTarget hL (Expr.comp Cx (castSource hs (Expr.tensor (Expr.tensor (Expr.id lx) Cy) (Expr.id lxv))))))
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp C (readsOn (S := R.signature) L)))
    (hc : R.ConsistentNode laws (Expr.comp C (readsOn L)) ℓ)
    (ℓS : Expr.Labels R.Perms R.readerCount (castTarget hL (Expr.comp (Expr.comp Cx (readsOn (S := R.signature) Lx))
      (castSource hs (Expr.tensor (Expr.tensor (Expr.id lx) (Expr.comp Cy (readsOn (S := R.signature) Ly)))
        (Expr.id lxv))))))
    (hcS : R.ConsistentNode laws (castTarget hL (Expr.comp (Expr.comp Cx (readsOn (S := R.signature) Lx))
      (castSource hs (Expr.tensor (Expr.tensor (Expr.id lx) (Expr.comp Cy (readsOn (S := R.signature) Ly)))
        (Expr.id lxv))))) ℓS)
    (py : ℕ → ℕ)
    (hpos : ∀ (ℓB : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.comp Cx (readsOn (S := R.signature) Lx))
        (castSource hs (Expr.tensor (Expr.tensor (Expr.id lx) (Expr.comp Cy (readsOn (S := R.signature) Ly)))
          (Expr.id lxv))))), HEq ℓS ℓB →
      (∀ ℓG : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id lx)
          (Expr.comp Cy (readsOn (S := R.signature) Ly))) (Expr.id lxv)), HEq ℓB.2.2 ℓG →
        readsPos Ly ℓG.2.1.2.2.2.2 = py) ∧
      R.Agree L (readsPos L ℓ.2.2) (R.appendPos (lx ++ Ly) (R.appendPos lx (readsPos Lx ℓB.2.1.2.2) py)
        (fun k => readsPos Lx ℓB.2.1.2.2 (k + lx.length)))) :
    R.unitOf laws (Expr.comp C (readsOn L)) ℓ = R.unitOf laws (castTarget hL (Expr.comp (Expr.comp Cx
      (readsOn (S := R.signature) Lx)) (castSource hs (Expr.tensor (Expr.tensor (Expr.id lx)
        (Expr.comp Cy (readsOn (S := R.signature) Ly))) (Expr.id lxv))))) ℓS := by
  subst hL hs
  obtain ⟨hpy, hP⟩ := hpos ℓS HEq.rfl
  have hpy' := hpy ℓS.2.2 HEq.rfl
  subst hpy'
  have hcB : R.ConsistentNode laws (Expr.comp (Expr.comp Cx (readsOn (S := R.signature) ((lx ++ []) ++ lxv)))
      (Expr.tensor (Expr.tensor (Expr.id lx) (Expr.comp Cy (readsOn (S := R.signature) Ly))) (Expr.id lxv))) ℓS := hcS
  -- the plain cup of the concatenation
  have hF0 : Forced R laws (Expr.comp Cx (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) lx) Cy)
      (Expr.id lxv))) := ⟨hFx, ⟨trivial, hFy⟩, trivial⟩
  obtain ⟨ℓ0, hc0⟩ := exists_consistent_forced (laws := laws) _ hF0
  have eC : R.termOf laws C ℓ.2.1 = R.termOf laws (Expr.comp Cx (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) lx) Cy) (Expr.id lxv))) ℓ0 :=
    eq_of_atUnit laws (R.term_leftLinear laws _ _) (R.term_leftLinear laws _ _)
      (unitOf_eq_of_value hFC hF0 hc.1 hc0 hv)
  have ex : ℓ0.2.1 = ℓS.2.1.2.1 := SymPlGH.Record.Direct.forced_unique _ hFx _ _ hc0.1 hcB.1.1
  have ey : ℓ0.2.2.2.1.2.2 = ℓS.2.2.2.1.2.2.2.1 := SymPlGH.Record.Direct.forced_unique _ hFy _ _ hc0.2.1.1.2.1 hcB.2.1.1.2.1.1
  change atUnit _ (R.termOf laws (Expr.comp C (readsOn _)) ℓ) = atUnit _ (R.termOf laws (Expr.comp (Expr.comp Cx
    (readsOn (S := R.signature) _)) (Expr.tensor (Expr.tensor (Expr.id lx) (Expr.comp Cy (readsOn (S := R.signature) Ly)))
      (Expr.id lxv))) ℓS)
  congr 1
  rw [termOf_comp_of laws _ _ ℓ hc, termOf_readsOn_of laws _ _ hc.2.1, eC, termOf_comp_of laws _ _ ℓ0 hc0,
    termOf_tensor_of laws _ _ _ hc0.2.1, termOf_tensor_of laws _ _ _ hc0.2.1.1, termOf_id_of laws _ _ hc0.2.1.1.1,
    termOf_id_of laws _ _ hc0.2.1.2.1, termOf_comp_of laws (Expr.comp Cx (readsOn (S := R.signature) ((lx ++ []) ++ lxv)))
      (Expr.tensor (Expr.tensor (Expr.id lx) (Expr.comp Cy (readsOn (S := R.signature) Ly))) (Expr.id lxv)) ℓS hcB, termOf_comp_of laws _ _ _ hcB.1,
    termOf_readsOn_of laws _ _ hcB.1.2.1, termOf_tensor_of laws _ _ _ hcB.2.1, termOf_tensor_of laws _ _ _ hcB.2.1.1,
    termOf_id_of laws _ _ hcB.2.1.1.1, termOf_id_of laws _ _ hcB.2.1.2.1, termOf_comp_of laws _ _ _ hcB.2.1.1.2.1,
    termOf_readsOn_of laws _ _ hcB.2.1.1.2.1.2.1, ex, ey, ocomp_assoc, ocomp_assoc,
    readSplit_core laws lx Ly lxv _ (obimod_termOf laws (leftComm_termOf_forced laws Cy _ hFy hcB.2.1.1.2.1.1))
      _ _ _ hP]

/-! ## Labels of a reader layer from a selected word -/

/-- **The labels of a layer of readers at the slots of a selected word** with its letters. -/
def readsLabelsOf : (ls : List (Fin R.letters)) → (s : SelWord R) → SelWord.letters s = ls →
    Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)
  | [], _, _ => (1 : R.Perms)
  | a :: ls, t :: s, h =>
      have h' : t.1 :: SelWord.letters s = a :: ls := h
      (show Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) (a :: ls)) from
        ((1 : R.Perms), ((1 : R.Perms), ⟨t.2.val, (List.cons.inj h').1 ▸ t.2.isLt⟩),
          readsLabelsOf ls s (List.cons.inj h').2))
  | _ :: _, [], h => absurd h (by simp)

/-- The labels of the reads of a word read from a selected word with these letters are consistent. -/
theorem consistent_readsLabelsOf : ∀ (ls : List (Fin R.letters)) (s : SelWord R) (h : SelWord.letters s = ls),
    R.ConsistentNode laws (readsOn ls) (readsLabelsOf ls s h)
  | [], _, _ => rfl
  | a :: ls, t :: s, h => by
      have h' : t.1 :: SelWord.letters s = a :: ls := h
      have hc := consistent_readsLabelsOf ls s (List.cons.inj h').2
      refine ⟨rfl, hc, ?_⟩
      change (1 : R.Perms) = (1 : R.Perms) * R.topLabel (readsOn ls) (readsLabelsOf ls s (List.cons.inj h').2)
      rw [SymPlGH.Record.Direct.readsOn_topLabel ls _ hc, one_mul]
  | _ :: _, [], h => absurd h (by simp)

/-- The output selected word of the reads of a word, at the labels read from `s`, is `s` for every input selected word
with the same letters. -/
theorem outSel_readsLabelsOf (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) :
    ∀ (ls : List (Fin R.letters)) (s : SelWord R) (h : SelWord.letters s = ls) (su : SelWord R),
    SelWord.letters su = ls → outSel couponOut (readsOn ls) (readsLabelsOf ls s h) su = s
  | [], [], _, su, hsu => List.map_eq_nil_iff.mp hsu
  | [], _ :: _, h, _, _ => absurd h (by simp)
  | a :: ls, t :: s, h, su, hsu => by
      have h' : t.1 :: SelWord.letters s = a :: ls := h
      have hd : SelWord.letters (su.drop [a].length) = ls := by
        rw [SelWord.letters_drop, hsu]; rfl
      have IH := outSel_readsLabelsOf couponOut ls s (List.cons.inj h').2 (su.drop [a].length) hd
      obtain ⟨t1, t2⟩ := t
      have ha : t1 = a := (List.cons.inj h').1
      subst ha
      change [⟨t1, ⟨t2.val, _⟩⟩] ++ outSel couponOut (readsOn ls) (readsLabelsOf ls s (List.cons.inj h').2)
        (su.drop [t1].length) = _
      rw [IH]
      rfl
  | _ :: _, [], h, _, _ => absurd h (by simp)

/-- **The slots of a reader layer are the positions of its output selected word.** -/
theorem readsPos_eq_posOf (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) :
    ∀ (ls : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls))
      (su : SelWord R), SelWord.letters su = ls → readsPos ls ℓ = R.posOf (outSel couponOut (readsOn ls) ℓ su)
  | [], _, su, hsu => by
      have : su = [] := List.map_eq_nil_iff.mp hsu
      subst this
      funext k
      change 0 = (Option.map (fun s => (s.2 : ℕ)) (([] : SelWord R)[k]?)).getD 0
      simp
  | a :: ls, ℓ, su, hsu => by
      have hd : SelWord.letters (su.drop [a].length) = ls := by
        rw [SelWord.letters_drop, hsu]; rfl
      have IH := readsPos_eq_posOf couponOut ls ℓ.2.2 (su.drop [a].length) hd
      change readsPos (a :: ls) ℓ = R.posOf ([⟨a, ℓ.2.1.2⟩] ++ outSel couponOut (readsOn ls) ℓ.2.2 (su.drop [a].length))
      funext k
      cases k with
      | zero => simp [readsPos, RecordDatum.posOf]
      | succ k =>
          change readsPos ls ℓ.2.2 k = _
          rw [IH]
          simp [RecordDatum.posOf]

/-- **A forced map read at its output has the value at the unit of any forced map of the same value so
read**, across an equality of the words, at the same slots. -/
theorem unitOf_reads_cast {u' V1 V2 : List (Fin R.letters)} (hi : u' = []) (ho : V2 = V1)
    (C : OExpr R.signature [] V1) (C' : OExpr R.signature u' V2) (hFC : Forced R laws C) (hFC' : Forced R laws C')
    (hv : Expr.value R.letterDim R.signatureMat C =
      Expr.value R.letterDim R.signatureMat (castTarget ho (castSource hi C')))
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp C (readsOn (S := R.signature) V1)))
    (hc : R.ConsistentNode laws (Expr.comp C (readsOn V1)) ℓ)
    (ℓ' : Expr.Labels R.Perms R.readerCount (castTarget ho (castSource hi (Expr.comp C' (readsOn (S := R.signature) V2)))))
    (hc' : R.ConsistentNode laws (castTarget ho (castSource hi (Expr.comp C' (readsOn (S := R.signature) V2)))) ℓ')
    (hpos : ∀ ℓB : Expr.Labels R.Perms R.readerCount (Expr.comp C' (readsOn (S := R.signature) V2)), HEq ℓ' ℓB →
      readsPos V1 ℓ.2.2 = readsPos V2 ℓB.2.2) :
    R.unitOf laws (Expr.comp C (readsOn V1)) ℓ =
      R.unitOf laws (castTarget ho (castSource hi (Expr.comp C' (readsOn (S := R.signature) V2)))) ℓ' := by
  subst hi ho
  have hcB : R.ConsistentNode laws (Expr.comp C' (readsOn (S := R.signature) V2)) ℓ' := hc'
  have eC : R.termOf laws C ℓ.2.1 = R.termOf laws C' ℓ'.2.1 :=
    eq_of_atUnit laws (R.term_leftLinear laws _ _) (R.term_leftLinear laws _ _)
      (unitOf_eq_of_value hFC hFC' hc.1 hcB.1 hv)
  change atUnit _ (R.termOf laws (Expr.comp C (readsOn _)) ℓ) =
    atUnit _ (R.termOf laws (Expr.comp C' (readsOn (S := R.signature) V2)) ℓ')
  congr 1
  rw [termOf_comp_of laws _ _ ℓ hc, termOf_comp_of laws C' (readsOn (S := R.signature) V2) ℓ' hcB,
    termOf_readsOn_of laws _ _ hc.2.1, termOf_readsOn_of laws _ _ hcB.2.1, hpos ℓ' HEq.rfl, eC]

end RecordDatum

/-! ## The output of a reader layer -/

section Out

variable (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- **The output of a reader layer is its slots followed by the rest of its input.** -/
theorem EvenProg.outSel_readsOn : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)) (su : SelWord R),
    outSel couponOut (readsOn ls) ℓ su = outSel couponOut (readsOn ls) ℓ [] ++ su.drop ls.length
  | [], _, su => rfl
  | a :: w, ℓ, su => by
      change [⟨a, ℓ.2.1.2⟩] ++ outSel couponOut (readsOn w) ℓ.2.2 (su.drop [a].length) =
        ([⟨a, ℓ.2.1.2⟩] ++ outSel couponOut (readsOn w) ℓ.2.2 (([] : SelWord R).drop [a].length)) ++
          su.drop (w.length + 1)
      rw [EvenProg.outSel_readsOn w ℓ.2.2 (su.drop [a].length),
        EvenProg.outSel_readsOn w ℓ.2.2 (([] : SelWord R).drop [a].length)]
      simp

end Out

end SymPlGH.Evaluation.Odd.Record
