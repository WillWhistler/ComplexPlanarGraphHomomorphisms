module

public import SymPlGH.Paper.Section14PlusDetachedExpand
public import SymPlGH.Paper.Section14PlusPartialSim

/-!
# The lifts of the local tensors of a compressed expression by their right contexts (proof of Lemma 14.36)

In the term with lifts a node sits at the lift of the right end of its tensor arms: in `f ⊗ g` the nodes of `f` sit at
the left lift past the output word of `g`. So the lift of a local tensor of the expansion of a compressed expression at
the right lift `ρ` is the left lift past a word, its **right context**: the output words of the right arms of the tensor
products containing it, innermost first. The right contexts and the output word are read off the compressed
expression and the program alone.

* `CExpr.ctgt`, `CExpr.cctx`, `CExpr.cocc`: the output word, the right contexts of the variables, and which variables
  are local tensors;
* `length_cctx`, `length_cocc`: one right context and one flag per variable;
* `expandVars_ctx`: at an expansion the output word is `ctgt`, and at a coordinate of a variable carrying a coupon the
  variable is a local tensor whose lift is the left lift past its right context.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram)

/-- **The output word of a compressed expression**, as its expansion reads it. -/
def CExpr.ctgt : CExpr S → List (Fin n)
  | .occ k => S.output k
  | .read a => [a]
  | .table _ _ t => (portWordAt ws t).map X.letterOf
  | .identity w => (portWordAt ws w).map X.letterOf
  | .cup w => (portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf
  | .cap _ => []
  | .select ls => ls
  | .comp _ g => CExpr.ctgt g
  | .tensor f g => CExpr.ctgt f ++ CExpr.ctgt g

/-- The right contexts of the readers of a selection: the letters after each. -/
def selCtx : List (Fin n) → List (List (Fin n))
  | [] => []
  | _ :: w => w :: selCtx w

theorem length_selCtx : ∀ ls : List (Fin n), (selCtx ls).length = ls.length
  | [] => rfl
  | _ :: w => by simp [selCtx, length_selCtx w]

/-- **The right contexts of the variables of a compressed expression**, in the order of its variables: the output
words of the right arms of the tensor products containing the variable, innermost first (at a reader of a selection,
the letters after it). -/
def CExpr.cctx : CExpr S → List (List (Fin n))
  | .occ _ => [[]]
  | .read _ => [[]]
  | .table _ _ _ => []
  | .identity _ => []
  | .cup _ => []
  | .cap _ => []
  | .select ls => selCtx ls
  | .comp f g => CExpr.cctx f ++ CExpr.cctx g
  | .tensor f g => (CExpr.cctx f).map (· ++ CExpr.ctgt X ws g) ++ CExpr.cctx g

/-- **Which variables are local tensors**, in the order of the variables. -/
def CExpr.cocc : CExpr S → List Bool
  | .occ _ => [true]
  | .read _ => [false]
  | .table _ _ _ => []
  | .identity _ => []
  | .cup _ => []
  | .cap _ => []
  | .select ls => ls.map fun _ => false
  | .comp f g => CExpr.cocc f ++ CExpr.cocc g
  | .tensor f g => CExpr.cocc f ++ CExpr.cocc g

theorem length_cctx : ∀ c : CExpr S, (CExpr.cctx X ws c).length = plusVarCount c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select ls => by simp [CExpr.cctx, plusVarCount, length_selCtx]
  | .comp f g => by simp [CExpr.cctx, plusVarCount, length_cctx f, length_cctx g]
  | .tensor f g => by simp [CExpr.cctx, plusVarCount, length_cctx f, length_cctx g]

theorem length_cocc : ∀ c : CExpr S, (CExpr.cocc c).length = plusVarCount c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select ls => by simp [CExpr.cocc, plusVarCount]
  | .comp f g => by simp [CExpr.cocc, plusVarCount, length_cocc f, length_cocc g]
  | .tensor f g => by simp [CExpr.cocc, plusVarCount, length_cocc f, length_cocc g]

/-! ## The readers of a selection carry no coupon -/

theorem coordCoupon_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (j : ℕ) :
    Expr.coordCoupon (castSource h e) j = Expr.coordCoupon e j := by
  subst h
  rfl

theorem coordCoupon_readsOn : ∀ (ls : List (Fin n)) (j : ℕ), Expr.coordCoupon (readsOn (S := S) ls) j = none
  | [], j => by
      rcases j with _ | j <;> rfl
  | a :: ls, j => by
      simp only [readsOn]
      rw [coordCoupon_castSource]
      rcases j with _ | j
      · rfl
      · simp only [Expr.coordCoupon]
        split_ifs with h
        · rcases j with _ | j <;> rfl
        · exact coordCoupon_readsOn ls _

/-! ## The lifts at an expansion -/

variable {H : Type} [Group H] (σ : Fin n → H)

theorem getElem_armCoords_left {a : ℕ} {pf pg : List ℕ} {m : ℕ} (hm : m < pf.length)
    (h : m < (armCoords a pf pg).length) : (armCoords a pf pg)[m] = 1 + pf[m] := by
  simp only [armCoords]
  rw [List.getElem_append_left (by simpa using hm)]
  simp only [List.getElem_map]
  omega

theorem getElem_armCoords_right {a : ℕ} {pf pg : List ℕ} {m : ℕ} (hm : pf.length ≤ m)
    (h : m < (armCoords a pf pg).length) :
    (armCoords a pf pg)[m] = 1 + a + pg[m - pf.length]'(by simp [armCoords] at h; omega) := by
  simp only [armCoords]
  rw [List.getElem_append_right (by simpa using hm)]
  simp only [List.getElem_map, List.length_map]
  omega

set_option maxHeartbeats 1000000 in
/-- **The lifts of the local tensors of an expansion by their right contexts**: the output word of the expansion is
`ctgt`, and at the coordinate of a variable carrying a coupon the variable is a local tensor sitting at the left lift
past its right context, at every right lift. -/
theorem expandVars_ctx : ∀ (c : CExpr S) {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps) →
      v = CExpr.ctgt X ws c ∧ ∀ (m : ℕ) (hm : m < ps.length), (Expr.coordCoupon e ps[m]).isSome →
        (CExpr.cocc c)[m]? = some true ∧
          ∀ ρ : H, coordLift σ ρ e ps[m] = leftLift σ ((CExpr.cctx X ws c).getD m []) ρ
  | .occ k, u, v, e, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      refine ⟨rfl, fun m hm _ => ?_⟩
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      exact ⟨rfl, fun ρ => by simp [coordLift, CExpr.cctx]⟩
  | .read a, u, v, e, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      refine ⟨rfl, fun m hm hc => ?_⟩
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      simp [Expr.coordCoupon] at hc
  | .table l s t, u, v, e, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e', -, h1, rfl⟩ := h
      cases h1
      exact ⟨rfl, fun m hm => absurd hm (by simp)⟩
  | .identity w, u, v, e, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      exact ⟨rfl, fun m hm => absurd hm (by simp)⟩
  | .cup w, u, v, e, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e', -, h1, rfl⟩ := h
      cases h1
      exact ⟨rfl, fun m hm => absurd hm (by simp)⟩
  | .cap w, u, v, e, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e', -, h1, rfl⟩ := h
      cases h1
      exact ⟨rfl, fun m hm => absurd hm (by simp)⟩
  | .select ls, u, v, e, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      refine ⟨rfl, fun m hm hc => ?_⟩
      rw [coordCoupon_readsOn] at hc
      cases hc
  | .comp f g, u, w, e, ps, h => by
      obtain ⟨v, ef, eg, pf, pg, hf, hg, rfl, rfl⟩ := cexpand_comp_inv h
      obtain ⟨hvf, ihf⟩ := expandVars_ctx f hf
      obtain ⟨hvg, ihg⟩ := expandVars_ctx g hg
      have hlf : pf.length = (CExpr.cctx X ws f).length := by
        rw [length_cctx, plusVarCount_expandVars X ws f hf]
      have hlf' : pf.length = (CExpr.cocc f).length := by
        rw [length_cocc, plusVarCount_expandVars X ws f hf]
      refine ⟨hvg, fun m hm hc => ?_⟩
      by_cases hmf : m < pf.length
      · have hlt := lt_of_expand hf pf[m] (List.getElem_mem hmf)
        rw [getElem_armCoords_left hmf hm] at hc ⊢
        rw [coordCoupon_comp_left ef eg hlt] at hc
        obtain ⟨h1, h2⟩ := ihf m hmf hc
        refine ⟨?_, fun ρ => ?_⟩
        · simp only [CExpr.cocc]
          rw [List.getElem?_append_left (by omega), h1]
        · rw [coordLift_comp_left σ ρ ef eg hlt, h2 ρ]
          simp only [CExpr.cctx]
          rw [List.getD_append _ _ _ _ (by omega)]
      · push Not at hmf
        have hm' : m - pf.length < pg.length := by simp [armCoords] at hm; omega
        rw [getElem_armCoords_right hmf hm] at hc ⊢
        rw [coordCoupon_comp_right ef eg] at hc
        obtain ⟨h1, h2⟩ := ihg (m - pf.length) hm' hc
        refine ⟨?_, fun ρ => ?_⟩
        · simp only [CExpr.cocc]
          rw [List.getElem?_append_right (by omega), ← hlf', h1]
        · rw [coordLift_comp_right σ ρ ef eg, h2 ρ]
          simp only [CExpr.cctx]
          rw [List.getD_append_right _ _ _ _ (by omega), ← hlf]
  | .tensor f g, u, v, e, ps, h => by
      obtain ⟨u₁, v₁, u₂, v₂, ef, eg, pf, pg, rfl, rfl, hf, hg, he, rfl⟩ := cexpand_tensor_inv h
      cases he
      obtain ⟨hvf, ihf⟩ := expandVars_ctx f hf
      obtain ⟨hvg, ihg⟩ := expandVars_ctx g hg
      have hlf : pf.length = (CExpr.cctx X ws f).length := by
        rw [length_cctx, plusVarCount_expandVars X ws f hf]
      have hlf' : pf.length = (CExpr.cocc f).length := by
        rw [length_cocc, plusVarCount_expandVars X ws f hf]
      refine ⟨by rw [hvf, hvg]; rfl, fun m hm hc => ?_⟩
      by_cases hmf : m < pf.length
      · have hlt := lt_of_expand hf pf[m] (List.getElem_mem hmf)
        rw [getElem_armCoords_left hmf hm] at hc ⊢
        rw [coordCoupon_tensor_left ef eg hlt] at hc
        obtain ⟨h1, h2⟩ := ihf m hmf hc
        refine ⟨?_, fun ρ => ?_⟩
        · simp only [CExpr.cocc]
          rw [List.getElem?_append_left (by omega), h1]
        · have hmc : m < (CExpr.cctx X ws f).length := by omega
          rw [coordLift_tensor_left σ ρ ef eg hlt, h2, ← leftLift_append, hvg]
          simp only [CExpr.cctx]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simpa using hmc), List.getElem?_map, List.getElem?_eq_getElem hmc]
          rfl
      · push Not at hmf
        have hm' : m - pf.length < pg.length := by simp [armCoords] at hm; omega
        rw [getElem_armCoords_right hmf hm] at hc ⊢
        rw [coordCoupon_tensor_right ef eg] at hc
        obtain ⟨h1, h2⟩ := ihg (m - pf.length) hm' hc
        refine ⟨?_, fun ρ => ?_⟩
        · simp only [CExpr.cocc]
          rw [List.getElem?_append_right (by omega), ← hlf', h1]
        · rw [coordLift_tensor_right σ ρ ef eg, h2 ρ]
          simp only [CExpr.cctx]
          rw [List.getD_append_right _ _ _ _ (by simp; omega)]
          simp [← hlf]

theorem coordLift_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (ρ : H) (j : ℕ) :
    coordLift σ ρ (castSource h e) j = coordLift σ ρ e j := by
  subst h
  rfl

/-- **The lifts of the readers of a selection** are the left lifts past the letters after them. -/
theorem coordLift_readsOn (ρ : H) : ∀ (ls : List (Fin n)) (m : ℕ) (hm : m < (readsSlots ls).length),
    coordLift σ ρ (readsOn (S := S) ls) (readsSlots ls)[m] = leftLift σ ((selCtx ls).getD m []) ρ
  | [], m, hm => absurd hm (by simp [readsSlots])
  | a :: w, 0, _ => by
      simp only [readsOn, readsSlots, List.getElem_cons_zero, selCtx]
      rw [coordLift_castSource]
      simp [coordLift, Expr.arity]
  | a :: w, m + 1, hm => by
      simp only [readsSlots, List.length_cons, List.length_map] at hm
      simp only [readsOn, readsSlots, List.getElem_cons_succ, List.getElem_map, selCtx]
      rw [coordLift_castSource]
      have e : (readsSlots w)[m] + 3 = ((readsSlots w)[m] + 2) + 1 := by omega
      rw [e, coordLift, if_neg (by simp [Expr.arity]), show (readsSlots w)[m] + 2 - Expr.arity (Expr.read (S := S) a) =
        (readsSlots w)[m] by simp [Expr.arity]]
      exact coordLift_readsOn ρ w m (by omega)

set_option maxHeartbeats 1000000 in
/-- **The lifts of all variables of an expansion by their right contexts.** -/
theorem expandVars_lift : ∀ (c : CExpr S) {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps) → ∀ (m : ℕ) (hm : m < ps.length) (ρ : H),
      coordLift σ ρ e ps[m] = leftLift σ ((CExpr.cctx X ws c).getD m []) ρ
  | .occ k, u, v, e, ps, h, m, hm, ρ => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      simp [coordLift, CExpr.cctx]
  | .read a, u, v, e, ps, h, m, hm, ρ => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      simp [coordLift, CExpr.cctx]
  | .table l s t, u, v, e, ps, h, m, hm, ρ => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e', -, h1, rfl⟩ := h
      exact absurd hm (by simp)
  | .identity w, u, v, e, ps, h, m, hm, ρ => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact absurd hm (by simp)
  | .cup w, u, v, e, ps, h, m, hm, ρ => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e', -, h1, rfl⟩ := h
      exact absurd hm (by simp)
  | .cap w, u, v, e, ps, h, m, hm, ρ => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e', -, h1, rfl⟩ := h
      exact absurd hm (by simp)
  | .select ls, u, v, e, ps, h, m, hm, ρ => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      exact coordLift_readsOn σ ρ ls m hm
  | .comp f g, u, w, e, ps, h, m, hm, ρ => by
      obtain ⟨v, ef, eg, pf, pg, hf, hg, rfl, rfl⟩ := cexpand_comp_inv h
      have hlf : pf.length = (CExpr.cctx X ws f).length := by
        rw [length_cctx, plusVarCount_expandVars X ws f hf]
      by_cases hmf : m < pf.length
      · have hlt := lt_of_expand hf pf[m] (List.getElem_mem hmf)
        rw [getElem_armCoords_left hmf hm, coordLift_comp_left σ ρ ef eg hlt,
          expandVars_lift f hf m hmf ρ]
        simp only [CExpr.cctx]
        rw [List.getD_append _ _ _ _ (by omega)]
      · push Not at hmf
        have hm' : m - pf.length < pg.length := by simp [armCoords] at hm; omega
        rw [getElem_armCoords_right hmf hm, coordLift_comp_right σ ρ ef eg, expandVars_lift g hg _ hm' ρ]
        simp only [CExpr.cctx]
        rw [List.getD_append_right _ _ _ _ (by omega), ← hlf]
  | .tensor f g, u, v, e, ps, h, m, hm, ρ => by
      obtain ⟨u₁, v₁, u₂, v₂, ef, eg, pf, pg, rfl, rfl, hf, hg, he, rfl⟩ := cexpand_tensor_inv h
      cases he
      have hvg := (expandVars_ctx X ws σ g hg).1
      have hlf : pf.length = (CExpr.cctx X ws f).length := by
        rw [length_cctx, plusVarCount_expandVars X ws f hf]
      by_cases hmf : m < pf.length
      · have hlt := lt_of_expand hf pf[m] (List.getElem_mem hmf)
        have hmc : m < (CExpr.cctx X ws f).length := by omega
        rw [getElem_armCoords_left hmf hm, coordLift_tensor_left σ ρ ef eg hlt, expandVars_lift f hf m hmf,
          ← leftLift_append, hvg]
        simp only [CExpr.cctx]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simpa using hmc), List.getElem?_map, List.getElem?_eq_getElem hmc]
        rfl
      · push Not at hmf
        have hm' : m - pf.length < pg.length := by simp [armCoords] at hm; omega
        rw [getElem_armCoords_right hmf hm, coordLift_tensor_right σ ρ ef eg, expandVars_lift g hg _ hm' ρ]
        simp only [CExpr.cctx]
        rw [List.getD_append_right _ _ _ _ (by simp; omega)]
        simp [← hlf]

end SymPlGH.Paper.Section14Record
