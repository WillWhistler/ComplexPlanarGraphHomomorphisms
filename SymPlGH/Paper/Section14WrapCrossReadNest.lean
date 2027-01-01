module

public import SymPlGH.Paper.Section14PlusKeyGateEval
public import SymPlGH.Paper.Section14PlusKeyGateInter
public import SymPlGH.Even.Direct.RailCap

/-!
# The genuine cup and the readers of a word, letter by letter (Lemma 14.51)

In the proof of Lemma 14.51 a string wrapping a disc is taken letter by letter from the outside in, and the cup of a
numbered letter pairs a summand with its image under the matching. The read cup of a word is its genuine cup, nested
from the cups of its letters, followed by one layer of readers on the word and its dual. At labels with the list `1`
at every node and the readers read in their order (`labF`), a layer of readers on a concatenation is the tensor product
of the layers (`eval_readsOn_append`), readers pass a cup between them (`cup_readers_through`), and the genuine cup of
`a :: w` is the cup of `a` followed by the cup of `w` between the identities of `a` and its dual
(`eval_wordCup_cons`).

* `nReads`, `labF`: the number of readers of an expression and its labels with the readers read in order;
* `eval_readsOn_append`: a layer of readers on a concatenation is the tensor product of the layers;
* `cup_readers_through`: readers through a cup;
* `eval_wordCup_cons`: **the genuine cup of a word, at its outer letter**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue

/-- The number of readers of an expression. -/
def nReads : ∀ {u v : List (Fin n)}, Expr S u v → ℕ
  | _, _, .coupon _ => 0
  | _, _, .id _ => 0
  | _, _, .read _ => 1
  | _, _, .comp f g => nReads f + nReads g
  | _, _, .tensor f g => nReads f + nReads g

variable (C : GateData T S)

/-- **The labels with the list `1` at every node and the readers read in their order**: the `k`-th reader of the
expression, of the letter `b`, at the number `F k b`. -/
def labF : (F : ℕ → ∀ b, Fin (C.readers b)) → ∀ {u v : List (Fin n)} (e : Expr S u v),
    Expr.Labels R.Perms C.readers e
  | _, _, _, .coupon _ => (1 : R.Perms)
  | _, _, _, .id _ => (1 : R.Perms)
  | F, _, _, .read a => ((1 : R.Perms), F 0 a)
  | F, _, _, .comp f g => ((1 : R.Perms), labF F f, labF (fun k => F (k + nReads f)) g)
  | F, _, _, .tensor f g => ((1 : R.Perms), labF F f, labF (fun k => F (k + nReads f)) g)

theorem labOne_labF : ∀ (F : ℕ → ∀ b, Fin (C.readers b)) {u v : List (Fin n)} (e : Expr S u v),
    LabOne e (labF C F e)
  | _, _, _, .coupon _ => rfl
  | _, _, _, .id _ => rfl
  | _, _, _, .read _ => rfl
  | F, _, _, .comp f g => ⟨rfl, labOne_labF F f, labOne_labF _ g⟩
  | F, _, _, .tensor f g => ⟨rfl, labOne_labF F f, labOne_labF _ g⟩

variable {C}

theorem labF_congr {F F' : ℕ → ∀ b, Fin (C.readers b)} (h : ∀ k, F k = F' k) {u v : List (Fin n)}
    (e : Expr S u v) : labF C F e = labF C F' e := by
  rw [funext h]

theorem castSourceLabInv_labF (F : ℕ → ∀ b, Fin (C.readers b)) {u u' v : List (Fin n)} (h : u = u')
    (e : Expr S u v) : castSourceLabInv h e (labF C F (castSource h e)) = labF C F e := by
  subst h
  rfl

theorem castTargetLabInv_labF (F : ℕ → ∀ b, Fin (C.readers b)) {u v v' : List (Fin n)} (h : v = v')
    (e : Expr S u v) :
    castTargetLabInv C h e (labF C F (SymPlGH.Record.Direct.castTarget h e)) = labF C F e := by
  subst h
  rfl

theorem nReads_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    nReads (castSource h e) = nReads e := by
  subst h
  rfl

theorem nReads_castTarget {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    nReads (SymPlGH.Record.Direct.castTarget h e) = nReads e := by
  subst h
  rfl

/-- The evaluation of an expression at its ordered labels, along equal words. -/
theorem eval_labF_congr {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') {e : Expr S u v}
    {e' : Expr S u' v'} (he : HEq e e') (F : ℕ → ∀ b, Fin (C.readers b))
    (hp : wordPerm T.σ u = wordPerm T.σ v) (hp' : wordPerm T.σ u' = wordPerm T.σ v') :
    eval C e (labF C F e) (labOne_labF C F e) hp = eval C e' (labF C F e') (labOne_labF C F e') hp' := by
  subst hu hv
  cases he
  rfl

/-- The evaluation at ordered labels depends on the numbers only through their values. -/
theorem eval_labF_fun {u v : List (Fin n)} (e : Expr S u v) {F F' : ℕ → ∀ b, Fin (C.readers b)}
    (h : ∀ k, F k = F' k) (hp : wordPerm T.σ u = wordPerm T.σ v) :
    eval C e (labF C F e) (labOne_labF C F e) hp = eval C e (labF C F' e) (labOne_labF C F' e) hp := by
  rw [funext h]

theorem eval_labF_of_eq {u v : List (Fin n)} {e e' : Expr S u v} (he : e = e') (F : ℕ → ∀ b, Fin (C.readers b))
    (hp : wordPerm T.σ u = wordPerm T.σ v) :
    eval C e (labF C F e) (labOne_labF C F e) hp = eval C e' (labF C F e') (labOne_labF C F e') hp := by
  subst he
  rfl

theorem eval_castTarget_labF {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) (F : ℕ → ∀ b, Fin (C.readers b))
    (hp : wordPerm T.σ u = wordPerm T.σ v') (hp' : wordPerm T.σ u = wordPerm T.σ v) :
    eval C (SymPlGH.Record.Direct.castTarget h e) (labF C F _) (labOne_labF C F _) hp =
      eval C e (labF C F e) (labOne_labF C F e) hp' := by
  subst h
  rfl

theorem eval_castSource_labF {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (F : ℕ → ∀ b, Fin (C.readers b))
    (hp : wordPerm T.σ u' = wordPerm T.σ v) (hp' : wordPerm T.σ u = wordPerm T.σ v) :
    eval C (castSource h e) (labF C F _) (labOne_labF C F _) hp =
      eval C e (labF C F e) (labOne_labF C F e) hp' := by
  subst h
  rfl

theorem eval_comp_labF {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (F : ℕ → ∀ b, Fin (C.readers b))
    (hf : wordPerm T.σ u = wordPerm T.σ v) (hg : wordPerm T.σ v = wordPerm T.σ w) :
    eval C (.comp f g) (labF C F _) (labOne_labF C F _) (hf.trans hg) =
      eval C f (labF C F f) (labOne_labF C F f) hf ≫ₗ
        eval C g (labF C (fun k => F (k + nReads f)) g) (labOne_labF C _ g) hg :=
  eval_comp C f g _ _ hf hg

theorem eval_tensor_labF {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (F : ℕ → ∀ b, Fin (C.readers b))
    (hf : wordPerm T.σ u = wordPerm T.σ v) (hg : wordPerm T.σ u' = wordPerm T.σ v')
    (hp : wordPerm T.σ (u ++ u') = wordPerm T.σ (v ++ v')) :
    eval C (.tensor f g) (labF C F _) (labOne_labF C F _) hp =
      eval C f (labF C F f) (labOne_labF C F f) hf ⊠ₗ
        eval C g (labF C (fun k => F (k + nReads f)) g) (labOne_labF C _ g) hg :=
  eval_tensor C f g _ _ hf hg

/-! ## Layers of readers -/

theorem nReads_readsOn : ∀ ls : List (Fin n), nReads (readsOn (S := S) ls) = ls.length
  | [] => rfl
  | _ :: w => by
      change 1 + nReads (readsOn (S := S) w) = _
      rw [nReads_readsOn w]
      simp only [List.length_cons]
      omega

/-- A layer of readers on `a :: w` is the reader of `a` beside the layer on `w`. -/
theorem eval_readsOn_cons (F : ℕ → ∀ b, Fin (C.readers b)) (a : Fin n) (w : List (Fin n)) :
    eval C (readsOn (S := S) (a :: w)) (labF C F _) (labOne_labF C F _) rfl =
      eval C (.read a) (labF C F (.read a)) (labOne_labF C F _) rfl ⊠ₗ
        eval C (readsOn (S := S) w) (labF C (fun k => F (k + 1)) _) (labOne_labF C _ _) rfl :=
  eval_tensor C (.read a) (readsOn (S := S) w) (labF C F (.tensor (.read a) (readsOn (S := S) w)))
    (labOne_labF C F _) rfl rfl

set_option maxHeartbeats 800000 in
/-- **A layer of readers on a concatenation is the tensor product of the layers**, the readers of the second word
read from the position after the first. -/
theorem eval_readsOn_append (F : ℕ → ∀ b, Fin (C.readers b)) : ∀ u v : List (Fin n),
    eval C (readsOn (S := S) (u ++ v)) (labF C F _) (labOne_labF C F _) rfl =
      eval C (readsOn (S := S) u) (labF C F _) (labOne_labF C F _) rfl ⊠ₗ
        eval C (readsOn (S := S) v) (labF C (fun k => F (k + u.length)) _) (labOne_labF C _ _) rfl
  | [], v => by
      have h0 : eval C (readsOn (S := S) []) (labF C F _) (labOne_labF C F _) rfl = ids C [] :=
        eval_id C [] _ _
      rw [h0, ids_nil_tensor]
      exact eval_labF_fun _ (fun k => rfl) _
  | a :: u, v => by
      rw [show (a :: u) ++ v = a :: (u ++ v) from rfl, eval_readsOn_cons, eval_readsOn_append _ u v,
        eval_readsOn_cons, ← tensor_assoc]
      congr 1

/-- **Readers through a cup**: a cup `c` of `a d` followed by the readers of `a` and `d` around a map `x` from the empty
word between them is `c` followed by the readers of `a` and `d`, then `x` between the identities. -/
theorem cup_readers_through {a d : Fin n} {M : List (Fin n)} (c x RM Ra Rd : GateValue C)
    (tc : c.tgt = [a] ++ [d]) (sx : x.src = []) (tx : x.tgt = M) (sM : RM.src = M) (_tM : RM.tgt = M)
    (sa : Ra.src = [a]) (ta : Ra.tgt = [a]) (sd : Rd.src = [d]) (td : Rd.tgt = [d]) :
    (c ≫ₗ ((ids C [a] ⊠ₗ x) ⊠ₗ ids C [d])) ≫ₗ (Ra ⊠ₗ (RM ⊠ₗ Rd)) =
      (c ≫ₗ (Ra ⊠ₗ Rd)) ≫ₗ (ids C [a] ⊠ₗ ((x ≫ₗ RM) ⊠ₗ ids C [d])) := by
  have k₁ : c.tgt = ((ids C [a] ⊠ₗ x) ⊠ₗ ids C [d]).src := by simp [tc, sx]
  have k₂ : ((ids C [a] ⊠ₗ x) ⊠ₗ ids C [d]).tgt = (Ra ⊠ₗ (RM ⊠ₗ Rd)).src := by simp [tx, sa, sM, sd]
  have k₃ : c.tgt = (Ra ⊠ₗ Rd).src := by simp [tc, sa, sd]
  have k₄ : (Ra ⊠ₗ Rd).tgt = (ids C [a] ⊠ₗ ((x ≫ₗ RM) ⊠ₗ ids C [d])).src := by
    rw [tensor_tgt, tensor_src, tensor_src, src_comp (by rw [tx, sM])]
    simp [ta, td, sx]
  rw [comp_assoc _ _ _ k₁ k₂, comp_assoc _ _ _ k₃ k₄]
  congr 1
  rw [tensor_assoc, tensor_comp _ _ _ _ (by simp [sa]) (by simp [tx, sM, sd]),
    tensor_comp _ _ _ _ (by rw [tx, sM]) (by simp [sd])]
  conv_rhs => rw [← ids_nil_tensor Rd]
  rw [tensor_comp _ _ _ _ (by simp [ta]) (by rw [tensor_tgt, tensor_src, src_comp (by rw [tx, sM])]; simp [td, sx]),
    tensor_comp _ _ _ _ (by rw [src_comp (by rw [tx, sM])]; simp [sx]) (by simp [td])]
  have e₁ : ids C [a] ≫ₗ Ra = Ra := by rw [← sa]; exact ids_comp Ra
  have e₂ : ids C [d] ≫ₗ Rd = Rd := by rw [← sd]; exact ids_comp Rd
  have e₃ : Ra ≫ₗ ids C [a] = Ra := by rw [← ta]; exact comp_ids Ra
  have e₄ : Rd ≫ₗ ids C [d] = Rd := by rw [← td]; exact comp_ids Rd
  have e₅ : ids C [] ≫ₗ (x ≫ₗ RM) = x ≫ₗ RM := by
    rw [show ([] : List (Fin n)) = (x ≫ₗ RM).src by rw [src_comp (by rw [tx, sM]), sx]]
    exact ids_comp _
  rw [e₁, e₂, e₃, e₄, e₅]

theorem labF_noReads {F F' : ℕ → ∀ b, Fin (C.readers b)} :
    ∀ {u v : List (Fin n)} (e : Expr S u v), nReads e = 0 → labF C F e = labF C F' e
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, h => absurd h (by simp [nReads])
  | _, _, .comp f g, h => by
      have hf : nReads f = 0 := by simp only [nReads] at h; omega
      have hg : nReads g = 0 := by simp only [nReads] at h; omega
      exact Prod.ext rfl (Prod.ext (labF_noReads f hf) (labF_noReads g hg))
  | _, _, .tensor f g, h => by
      have hf : nReads f = 0 := by simp only [nReads] at h; omega
      have hg : nReads g = 0 := by simp only [nReads] at h; omega
      exact Prod.ext rfl (Prod.ext (labF_noReads f hf) (labF_noReads g hg))

theorem eval_labF_noReads {u v : List (Fin n)} (e : Expr S u v) (h : nReads e = 0)
    (F F' : ℕ → ∀ b, Fin (C.readers b)) (hp : wordPerm T.σ u = wordPerm T.σ v) :
    eval C e (labF C F e) (labOne_labF C F e) hp = eval C e (labF C F' e) (labOne_labF C F' e) hp :=
  eval_congr C rfl rfl HEq.rfl (heq_of_eq (labF_noReads e h))

section Cups

variable (lo : Letter → Fin n) (lc : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])

theorem nReads_wordCup (hlc : ∀ a, nReads (lc a) = 0) : ∀ w : Word, nReads (wordCup lo lc w) = 0
  | [] => rfl
  | a :: w => by
      change nReads (SymPlGH.Record.Direct.castTarget _ _) = 0
      rw [nReads_castTarget]
      change nReads (lc a) + ((0 + nReads (wordCup lo lc w)) + 0) = 0
      rw [hlc a, nReads_wordCup hlc w]

variable (C)

set_option maxHeartbeats 1600000 in
/-- **The genuine cup of `a :: w`** is the cup of `a`, then the cup of `w` between the identities of `a` and its dual. -/
theorem eval_wordCup_cons (hlc : ∀ a, nReads (lc a) = 0) (F : ℕ → ∀ b, Fin (C.readers b)) (a : Letter) (w : Word)
    (hp : wordPerm T.σ [] = wordPerm T.σ (((a :: w) ++ WordNode.dualWord (a :: w)).map lo))
    (hpa : wordPerm T.σ [] = wordPerm T.σ [lo a, lo (dualLetter a)])
    (hpw : wordPerm T.σ [] = wordPerm T.σ ((w ++ WordNode.dualWord w).map lo)) :
    eval C (wordCup lo lc (a :: w)) (labF C F _) (labOne_labF C F _) hp =
      eval C (lc a) (labF C F _) (labOne_labF C F _) hpa ≫ₗ
        ((ids C [lo a] ⊠ₗ eval C (wordCup lo lc w) (labF C F _) (labOne_labF C F _) hpw) ⊠ₗ
          ids C [lo (dualLetter a)]) := by
  have hE := wordCup_eq lo a w
  have hp' : wordPerm T.σ [] = wordPerm T.σ (([lo a] ++ (w ++ WordNode.dualWord w).map lo) ++ [lo (dualLetter a)]) :=
    hp.trans (congrArg (wordPerm T.σ) hE.symm)
  have hq : wordPerm T.σ [lo a, lo (dualLetter a)] =
      wordPerm T.σ (([lo a] ++ (w ++ WordNode.dualWord w).map lo) ++ [lo (dualLetter a)]) := hpa.symm.trans hp'
  rw [show wordCup lo lc (a :: w) = SymPlGH.Record.Direct.castTarget hE (Expr.comp (lc a)
      (Expr.tensor (Expr.tensor (Expr.id [lo a]) (wordCup lo lc w)) (Expr.id [lo (dualLetter a)]))) from rfl,
    eval_castTarget_labF hE _ F hp hp']
  rw [show hp' = hpa.trans hq from rfl, eval_comp_labF _ _ F hpa hq]
  refine congrArg (fun z => eval C (lc a) (labF C F (lc a)) (labOne_labF C F _) hpa ≫ₗ z) ?_
  have hq₁ : wordPerm T.σ [lo a] = wordPerm T.σ ([lo a] ++ (w ++ WordNode.dualWord w).map lo) := by
    rw [wordPerm_append, ← hpw]; exact (one_mul _).symm
  rw [eval_tensor_labF _ _ _ hq₁ rfl hq, eval_tensor_labF _ _ _ rfl hpw hq₁, eval_id, eval_id,
    eval_labF_noReads _ (nReads_wordCup lo lc hlc w) _ F]

theorem comp_ids_eq {a : GateValue C} {w : List (Fin n)} (h : a.tgt = w) : a ≫ₗ ids C w = a := by
  subst h; exact comp_ids a

theorem eval_read_labF (b : Fin n) {F F' : ℕ → ∀ b, Fin (C.readers b)} (h : F 0 b = F' 0 b) :
    eval C (Expr.read (S := S) b) (labF C F _) (labOne_labF C F _) rfl =
      eval C (Expr.read (S := S) b) (labF C F' _) (labOne_labF C F' _) rfl :=
  eval_congr C rfl rfl HEq.rfl (heq_of_eq (by simp only [labF, h]))

theorem eval_readsOn_single (b : Fin n) {F F' : ℕ → ∀ b, Fin (C.readers b)} (h : F 0 b = F' 0 b) :
    eval C (readsOn (S := S) [b]) (labF C F _) (labOne_labF C F _) rfl =
      eval C (readsOn (S := S) [b]) (labF C F' _) (labOne_labF C F' _) rfl := by
  rw [eval_readsOn_cons, eval_readsOn_cons, eval_read_labF C b h]
  rfl

end Cups

end GateValue

end SymPlGH.Paper.StepsDiscs
