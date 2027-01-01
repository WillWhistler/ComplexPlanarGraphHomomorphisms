module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3Bend
public import SymPlGH.Paper.Section14CompositeExpansion
public import SymPlGH.Paper.Section14RecordPlusWords

/-!
# The expansion of the disc of a bend is the nested read cups (Lemma 14.52, in the proof of Lemma 14.36)

The disc of the bend of a string `X` of letters has the cup of `X` for its term; written out, it is the cup of the leaf
ports of the letters of `X`, nested from the inside (`PlusCatalogue.cupPorts`), the cup of each port the read cup of its
letter (the cup of a word of the expansion). Read in the signature with mirrors, where the genuine cup of the datum
letter `b` is the cup coupon of the kit of loops at the letter with dual `b`, it is the nested read cups `readCupChain`
of the string of the datum letters of the duals of the letters of `X`.

* `heq_comp`, `heq_tensor`, `heq_id`, `heq_readsOn`, `heq_castTarget`: expressions on equal words;
* `toMirrors_readsOn`: the readers read in the signature with mirrors;
* `toMirrors_cupPorts_heq`: **the expansion of the cup of the leaf ports of a string**, read in the signature with
  mirrors, is the nested read cups of the string of the datum letters of the duals of its letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct (readsOn castTarget castSource readCup wordCup letterCupOf portWordAt dualLetter datumCup
  wordCup_eq dualWord_cons Letter Word WordProgram CExpr)
open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

/-! ## Expressions on equal words -/

section Heq

variable {n : ℕ} {S : CouponSignature n}

theorem heq_comp {u u' v v' w w' : List (Fin n)} (hu : u = u') (hv : v = v') (hw : w = w') {f : Expr S u v}
    {f' : Expr S u' v'} {g : Expr S v w} {g' : Expr S v' w'} (hf : HEq f f') (hg : HEq g g') :
    HEq (Expr.comp f g) (Expr.comp f' g') := by
  subst hu hv hw
  cases hf
  cases hg
  rfl

theorem heq_tensor {u u' v v' a a' b b' : List (Fin n)} (hu : u = u') (hv : v = v') (ha : a = a') (hb : b = b')
    {f : Expr S u v} {f' : Expr S u' v'} {g : Expr S a b} {g' : Expr S a' b'} (hf : HEq f f') (hg : HEq g g') :
    HEq (Expr.tensor f g) (Expr.tensor f' g') := by
  subst hu hv ha hb
  cases hf
  cases hg
  rfl

theorem heq_id {w w' : List (Fin n)} (h : w = w') : HEq (Expr.id (S := S) w) (Expr.id (S := S) w') := by
  subst h
  rfl

theorem heq_readsOn {w w' : List (Fin n)} (h : w = w') : HEq (readsOn (S := S) w) (readsOn (S := S) w') := by
  subst h
  rfl

theorem heq_castTarget {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) : HEq (castTarget h e) e := by
  subst h
  rfl

theorem heq_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) : HEq (castSource h e) e := by
  subst h
  rfl

theorem heq_coupon {k k' : Fin S.coupons} (h : k = k') : HEq (Expr.coupon (S := S) k) (Expr.coupon (S := S) k') := by
  subst h
  rfl

theorem heq_couponCast (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u) (hv : S.output k = v) :
    HEq (Expr.couponCast k hu hv) (Expr.coupon (S := S) k) := by
  subst hu hv
  rfl

end Heq

/-! ## Reading in the signature with mirrors -/

section Mirrors

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L)

theorem toMirrors_castTarget {u v v' : List (Fin R.letters)} (h : v = v') (e : Expr R.signature u v) :
    HEq (R.toMirrors (castTarget h e)) (R.toMirrors e) := by
  subst h
  rfl

theorem toMirrors_castSource {u u' v : List (Fin R.letters)} (h : u = u') (e : Expr R.signature u v) :
    HEq (R.toMirrors (castSource h e)) (R.toMirrors e) := by
  subst h
  rfl

theorem toMirrors_coupon (k : Fin R.signature.coupons) :
    HEq (R.toMirrors (Expr.coupon k)) (Expr.coupon (S := R.withMirrors.signature) (R.embedIdx k)) := by
  unfold RecordDatum.toMirrors
  have key : ∀ {u v : List (Fin R.letters)} (hu : R.withMirrors.signature.input (R.embedIdx k) = u)
      (hv : R.withMirrors.signature.output (R.embedIdx k) = v),
      HEq (hv ▸ hu ▸ Expr.coupon (S := R.withMirrors.signature) (R.embedIdx k)) (Expr.coupon (R.embedIdx k)) := by
    intro u v hu hv
    subst hu hv
    rfl
  exact key _ _

/-- **The readers read in the signature with mirrors are the readers.** -/
theorem toMirrors_readsOn : ∀ w : List (Fin R.letters),
    R.toMirrors (readsOn (S := R.signature) w) = readsOn (S := R.withMirrors.signature) w
  | [] => rfl
  | a :: w => by
      change R.toMirrors (Expr.tensor (Expr.read a) (readsOn w)) = Expr.tensor (Expr.read a) (readsOn w)
      exact congrArg (Expr.tensor (Expr.read a)) (toMirrors_readsOn w)

end Mirrors

/-! ## The nested read cups of the leaf ports of a string -/

section Chain

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (hdual : ∀ a, P.X.letterOf (dualLetter a) = P.R.dual (P.X.letterOf a))
  (hcup : ∀ w, P.X.cup w = some (readCup P.X.letterOf (letterCupOf P.X.letterOf hdual) w))
  {R : RecordDatum P.L} {laws : R.Laws} {H : Type} [Group H] {T : LiftedLetters R P.R.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (P.R.withMirrors.signature.output k))
    (WordIdx T.dim (P.R.withMirrors.signature.input k)) P.L.K}
  {A : H → Matrix R.Reg R.Reg P.L.K} (K : LoopCaps R laws T P.R.withMirrors.signature mat A)
  (hKd : ∀ b, K.dual b = P.R.dual b) (hKc : ∀ b, K.cup b = P.R.embedIdx (datumCup P.R (P.R.dual b)))
  (hdd : ∀ b, P.R.dual (P.R.dual b) = b)

include hdual hKd hdd in
theorem kdual_lo_dual (x : Letter) : K.dual (P.X.letterOf (dualLetter x)) = P.X.letterOf x := by
  rw [hKd, hdual, hdd]

include hdual hKd hdd in
/-- The bend word of the datum letters of the duals of a string is its word followed by its dual word. -/
theorem bendWord_lo_dual : ∀ X : Word,
    bendWord K (X.map fun x => P.X.letterOf (dualLetter x)) = (X ++ WordNode.dualWord X).map P.X.letterOf
  | [] => by simp [bendWord, WordNode.dualWord]
  | x :: X => by
      simp only [List.map_cons, bendWord, bendWord_lo_dual X, kdual_lo_dual hdual K hKd hdd x, dualWord_cons,
        List.cons_append, List.map_append, List.append_assoc, List.map_cons, List.map_nil]

include hKc hdd in
/-- **The genuine cup of a letter read in the signature with mirrors** is the cup of the kit of loops at the datum letter
of the dual of the letter. -/
theorem toMirrors_letterCup_heq (x : Letter) :
    HEq (P.R.toMirrors (letterCupOf P.X.letterOf hdual x)) (K.cupE (P.X.letterOf (dualLetter x))) := by
  unfold letterCupOf LoopCaps.cupE
  refine (toMirrors_castTarget P.R _ _).trans ((toMirrors_castSource P.R _ _).trans
    ((toMirrors_coupon P.R _).trans ((heq_coupon ?_).trans (heq_couponCast _ _ _).symm)))
  rw [hKc, hdual, hdd]

include hKd hKc hdd in
/-- **The read cup of a word of one letter read in the signature with mirrors** is the read cup of the kit of loops at
the datum letter of the dual of the letter. -/
theorem toMirrors_readCup_single_heq (x : Letter) :
    HEq (P.R.toMirrors (readCup P.X.letterOf (letterCupOf P.X.letterOf hdual) [x]))
      (plusCupE K (P.X.letterOf (dualLetter x))) := by
  have h1 : [P.X.letterOf x] = [K.dual (P.X.letterOf (dualLetter x))] := by
    rw [kdual_lo_dual hdual K hKd hdd x]
  have hv : ([x] ++ WordNode.dualWord [x]).map P.X.letterOf =
      [K.dual (P.X.letterOf (dualLetter x)), P.X.letterOf (dualLetter x)] := by
    rw [kdual_lo_dual hdual K hKd hdd x]
    simp [WordNode.dualWord, dualLetter]
  refine heq_comp rfl hv hv ?_ ?_
  · refine (toMirrors_castTarget P.R _ _).trans (heq_comp rfl ?_ ?_ (toMirrors_letterCup_heq hdual K hKc hdd x) ?_)
    · simp [WordNode.dualWord, kdual_lo_dual hdual K hKd hdd x]
    · simp [WordNode.dualWord, kdual_lo_dual hdual K hKd hdd x]
    · refine heq_tensor ?_ ?_ rfl rfl (heq_tensor h1 ?_ rfl rfl (heq_id h1) (heq_id ?_)) (heq_id rfl)
      · simp [WordNode.dualWord, kdual_lo_dual hdual K hKd hdd x]
      · simp [WordNode.dualWord, kdual_lo_dual hdual K hKd hdd x]
      · simp [WordNode.dualWord, kdual_lo_dual hdual K hKd hdd x]
      · simp [WordNode.dualWord]
  · exact (heq_of_eq (toMirrors_readsOn P.R _)).trans (heq_readsOn hv)

include hcup hKd hKc hdd in
/-- The expansion of the cup of the leaf port of one letter, read in the signature with mirrors. -/
theorem toMirrors_cupPorts_single (x : Letter) (hx : x ∈ Cat.letters) (E : Σ u v, Expr P.R.signature u v)
    (ps : List ℕ) (he : CExpr.expandVars P.X (Cat.plusProgram ws) (Cat.cupPorts ws (leafPorts Cat ws [x])) =
      some (E, ps)) :
    E.1 = [] ∧ E.2.1 = ([x] ++ WordNode.dualWord [x]).map P.X.letterOf ∧
      HEq (P.R.toMirrors E.2.2) (readCupChain K ([x].map fun x => P.X.letterOf (dualLetter x))) := by
  have hp : portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws x, false) = [x] := by
    simp [portWordAt, Cat.word_leafAddr ws x hx]
  simp only [leafPorts, List.map_cons, List.map_nil, PlusCatalogue.cupPorts, CExpr.expandVars, hcup,
    Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  dsimp only
  rw [hp]
  exact ⟨rfl, rfl, toMirrors_readCup_single_heq hdual K hKd hKc hdd x⟩

include hcup hKd hKc hdd in
/-- **The expansion of the cup of the leaf ports of a string, read in the signature with mirrors**, is the nested read
cups of the kit of loops at the datum letters of the duals of its letters, on its word followed by its dual word. -/
theorem toMirrors_cupPorts_heq : ∀ (X : Word), Cat.Listed X → X ≠ [] →
    ∀ (E : Σ u v, Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars P.X (Cat.plusProgram ws) (Cat.cupPorts ws (leafPorts Cat ws X)) = some (E, ps) →
      E.1 = [] ∧ E.2.1 = (X ++ WordNode.dualWord X).map P.X.letterOf ∧
        HEq (P.R.toMirrors E.2.2) (readCupChain K (X.map fun x => P.X.letterOf (dualLetter x)))
  | [], _, h, _, _, _ => absurd rfl h
  | [x], hX, _, E, ps, he => toMirrors_cupPorts_single Cat ws hdual hcup K hKd hKc hdd x (hX x (by simp)) E ps he
  | x :: y :: X, hX, _, E, ps, he => by
      have hx : x ∈ Cat.letters := hX x (by simp)
      have hp : portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws x, false) = [x] := by
        simp [portWordAt, Cat.word_leafAddr ws x hx]
      have hp' : portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws x, !false) = [dualLetter x] := by
        simp [portWordAt, Cat.word_leafAddr ws x hx, WordNode.dualWord, dualLetter]
      obtain ⟨u₀, v₀, w₀, e₁, e₂, pf, pg, h₁, h₂, hE, -⟩ := expandVars_comp_inv he
      obtain ⟨ua, va, ub, vb, ei, et, pi, pt, hi, ht, hE₂, -⟩ := expandVars_tensor_inv h₂
      obtain ⟨uc, vc, ud, vd, er, ej, pr, pj, hr, hj, hE₃, -⟩ := expandVars_tensor_inv ht
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hi hj
      rw [hp] at hi
      rw [hp'] at hj
      obtain ⟨hi, -⟩ := hi
      obtain ⟨hj, -⟩ := hj
      cases hi
      cases hj
      cases hE₃
      cases hE₂
      cases hE
      have IH := toMirrors_cupPorts_heq (y :: X) (fun a ha => hX a (List.mem_cons_of_mem _ ha)) (by simp) _ pr hr
      have H1 := toMirrors_cupPorts_single Cat ws hdual hcup K hKd hKc hdd x hx _ pf h₁
      obtain ⟨hu₀, hv₀, H1⟩ := H1
      obtain ⟨huc, hvc, IH⟩ := IH
      dsimp only at hu₀ hv₀ huc hvc H1 IH ⊢
      subst hu₀ huc
      have hk := kdual_lo_dual hdual K hKd hdd x
      have hk' := kdual_lo_dual hdual K hKd hdd y
      have hb := bendWord_lo_dual hdual K hKd hdd (x :: y :: X)
      have hb' := bendWord_lo_dual hdual K hKd hdd (y :: X)
      simp only [List.map_cons] at hb hb'
      refine ⟨rfl, ?_, ?_⟩
      · rw [hvc]
        simp [dualWord_cons, dualLetter]
      · refine heq_comp rfl ?_ ?_ H1 (heq_tensor ?_ ?_ ?_ ?_ (heq_id ?_) (heq_tensor rfl ?_ ?_ ?_ IH (heq_id ?_)))
        all_goals first
          | rfl
          | (simp only [dualLetter] at hk hk' hb hb'
             simp [hvc, hk, hk', hb, hb', dualWord_cons, bendWord_lo_dual hdual K hKd hdd X, dualLetter])

end Chain

end SymPlGH.Paper.Section14Record
