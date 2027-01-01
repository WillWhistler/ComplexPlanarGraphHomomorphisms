module

public import SymPlGH.Even.Direct.Cut.CutJoinCodes
public import SymPlGH.Even.Direct.EndPiecesFold
public import SymPlGH.Even.Direct.RecipeAnchorsCompose
public import SymPlGH.Even.Direct.Cut.CutGraphSim

/-!
# The factors of the joins of a recipe on its words

See Section 11. The factor of a step of a strand through a join of a recipe is read off the words of the
two ends of the join: the join lies inside the first arm of a composite or of a tensor product when both words are
read by that arm, inside the second arm when both are read by it, and across the middle word of the composite
otherwise; across the middle word it is the multiplier of the source word of the second arm, the lists of the second
arms of the tensor products it enters on its way to its atom (`srcMultW`, `joinFactorW`).

* `rootTerm_add`, `srcMult_add`, `joinFactor_add`: the top labels, the multipliers and the factors at a later offset
  are the shifted ones.
* `srcMult_eq_W`, `joinFactor_eq_W`: the multiplier of a source place is that of its word, and the factor of a join
  is that of the words of its two ends, with the numbers of variables and the top labels of the expressions of the
  subrecipes.
* `nVL`, `rtL`, `nVL_rtL_eq`: the numbers of variables and the top labels of the subrecipes from data at the leaves
  agreeing with the expressions of the leaves.
* `recOf`, `combineF`, `fstep`, `foldl_fstep_serialize`: the data of a subrecipe at two words by one pass over its
  postfix tokens with a stack of the completed subrecipes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace AccTerm

/-- Shifting twice is shifting by the sum. -/
alias shift_shift := SymPlGH.Record.Direct.CutGraph.AccTerm.shift_shift

end AccTerm

section Root

variable {n : ℕ} {S : CouponSignature n}

/-- **The top label at a later base is the shifted top label.** -/
theorem rootTerm_add : ∀ (c : CExpr S) (b k : ℕ), rootTerm c (b + k) = AccTerm.shift k (rootTerm c b)
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .table _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .select _, _, _ => rfl
  | .comp f g, b, k => by
      simp only [rootTerm, AccTerm.shift]
      rw [show b + k + (CExpr.varKinds f).length = b + (CExpr.varKinds f).length + k by omega, rootTerm_add g,
        rootTerm_add f]
  | .tensor f g, b, k => by
      simp only [rootTerm, AccTerm.shift]
      rw [show b + k + (CExpr.varKinds f).length = b + (CExpr.varKinds f).length + k by omega, rootTerm_add g,
        rootTerm_add f]

/-- The root term at `k` is the root term at zero shifted by `k`. -/
theorem rootTerm_eq_shift (c : CExpr S) (k : ℕ) : rootTerm c k = AccTerm.shift k (rootTerm c 0) := by
  simpa using rootTerm_add c 0 k

end Root

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Shift

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The multiplier of a source place at a later offset is the shifted multiplier.** -/
theorem srcMult_add : ∀ (g : Recipe) (off k : ℕ),
    srcMult NT ws ra cutsAt segs g off k = AccTerm.shift off (srcMult NT ws ra cutsAt segs g 0 k)
  | .coupon _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .comp f _, off, k => by
      simp only [srcMult]
      exact srcMult_add f off k
  | .tensor f g, off, k => by
      simp only [srcMult]
      split_ifs with h
      · rw [srcMult_add f off k, rootTerm_eq_shift _ (off + _), rootTerm_eq_shift _ (0 + _)]
        simp only [AccTerm.shift, AccTerm.shift_shift, Nat.zero_add, Nat.add_comm off]
      · rw [srcMult_add g (off + _), srcMult_add g (0 + _), AccTerm.shift_shift, Nat.zero_add, Nat.add_comm off]

/-- **The factor of a join at a later offset is the shifted factor.** -/
theorem joinFactor_add : ∀ (r : Recipe) (off : ℕ) (e : (ℕ × ℕ) × Bool),
    joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r off e =
      AccTerm.shift off (joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r 0 e)
  | .coupon _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .comp f g, off, e => by
      simp only [joinFactor]
      split_ifs
      · exact joinFactor_add f off e
      · rw [joinFactor_add g (off + _), joinFactor_add g (0 + _), AccTerm.shift_shift, Nat.zero_add,
          Nat.add_comm off]
      · rw [srcMult_add NT ws ra cutsAt segs g (off + _), srcMult_add NT ws ra cutsAt segs g (0 + _),
          AccTerm.shift_shift, Nat.zero_add, Nat.add_comm off]
      · rw [srcMult_add NT ws ra cutsAt segs g (off + _), srcMult_add NT ws ra cutsAt segs g (0 + _)]
        simp only [AccTerm.shift, AccTerm.shift_shift, Nat.zero_add, Nat.add_comm off]
  | .tensor f g, off, e => by
      simp only [joinFactor]
      split_ifs
      · exact joinFactor_add f off e
      · rw [joinFactor_add g (off + _), joinFactor_add g (0 + _), AccTerm.shift_shift, Nat.zero_add,
          Nat.add_comm off]

end Shift

/-! ## The factors on words -/

section Words

variable (nV : Recipe → ℕ) (rt : Recipe → AccTerm)

/-- **The multiplier of the source words of a recipe at a word**, from the numbers of variables and the top labels of
its subrecipes: the lists of the second arms of the tensor products whose first arm the word enters. -/
def srcMultW : Recipe → ℕ → AccTerm
  | .comp f _, x => srcMultW f x
  | .tensor f g, x =>
      if x ∈ f.addresses then .mul (srcMultW f x) (AccTerm.shift (nV f) (rt g))
      else AccTerm.shift (nV f) (srcMultW g x)
  | _, _ => .one

/-- **The factor of a join of a recipe between two words**: inside the arm reading both words, or across the middle
word of a composite, the multiplier of the source word of the second arm up, its inverse down. -/
def joinFactorW : Recipe → ℕ → ℕ → AccTerm
  | .comp f g, w, w' =>
      if w ∈ f.addresses ∧ w' ∈ f.addresses then joinFactorW f w w'
      else if w ∈ g.addresses ∧ w' ∈ g.addresses then AccTerm.shift (nV f) (joinFactorW g w w')
      else if w ∈ f.addresses then AccTerm.shift (nV f) (srcMultW nV rt g w')
      else .inv (AccTerm.shift (nV f) (srcMultW nV rt g w))
  | .tensor f g, w, w' =>
      if w ∈ f.addresses ∧ w' ∈ f.addresses then joinFactorW f w w'
      else AccTerm.shift (nV f) (joinFactorW g w w')
  | _, _, _ => .one

end Words

section Agree

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

/-- The number of variables of the expression of a subrecipe. -/
abbrev nVC (f : Recipe) : ℕ := nVars (recipeC NT ws ra cutsAt f)

/-- The top label of the expression of a subrecipe, its variables counted from zero. -/
abbrev rtC (f : Recipe) : AccTerm := rootTerm (recipeC NT ws ra cutsAt f) 0

variable {NT ws ra cutsAt} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {ws0 : WordProgram} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- The source ends of a tensor are the source ends of its factors. -/
alias srcEnds_tensor := SymPlGH.Record.Direct.Expr.srcEnds_tensor

/-- The source ends of a composite are those of its left factor. -/
alias srcEnds_comp := SymPlGH.Record.Direct.Expr.srcEnds_comp

/-- **The multiplier of a source place is the multiplier of its word.** -/
theorem srcMult_eq_W : ∀ (g : Recipe), g.addresses.Nodup →
    (∀ a ∈ g.addresses, (segs (ra a)).length = (ws0.word a).length) →
    ∀ k (hk : k < (Expr.srcEnds ws0 g).length),
      srcMult NT ws ra cutsAt segs g 0 k = srcMultW (nVC NT ws ra cutsAt) (rtC NT ws ra cutsAt) g
        ((Expr.srcEnds ws0 g)[k]).1.1
  | .coupon _ _ _, _, _, _, _ => rfl
  | .identity _, _, _, _, _ => rfl
  | .cup _, _, _, _, _ => rfl
  | .cap _, _, _, _, _ => rfl
  | .comp f g, hnd, hseg, k, hk => by
      have hf : f.addresses.Nodup := (List.nodup_append.mp hnd).1
      simp only [srcMult, srcMultW]
      exact srcMult_eq_W f hf (fun a ha => hseg a (List.mem_append_left _ ha)) k hk
  | .tensor f g, hnd, hseg, k, hk => by
      have hf : f.addresses.Nodup := (List.nodup_append.mp hnd).1
      have hg : g.addresses.Nodup := (List.nodup_append.mp hnd).2.1
      have hdisj : ∀ a ∈ f.addresses, a ∉ g.addresses := fun a ha hb =>
        (List.nodup_append.mp hnd).2.2 a ha a hb rfl
      have hsf : (f.segSrc segs ra).length = (Expr.srcEnds ws0 f).length :=
        length_segSrc ra segs ws0 f (fun a ha => hseg a (List.mem_append_left _ ha))
      have hlen : (Expr.srcEnds ws0 (.tensor f g)).length = (Expr.srcEnds ws0 f).length +
          (Expr.srcEnds ws0 g).length := by
        rw [srcEnds_tensor, List.length_append]
      simp only [srcMult, srcMultW]
      rw [hsf]
      by_cases c : k < (Expr.srcEnds ws0 f).length
      · have hget : (Expr.srcEnds ws0 (.tensor f g))[k] = (Expr.srcEnds ws0 f)[k] := by
          simp only [srcEnds_tensor, List.getElem_append_left c]
        have hm : ((Expr.srcEnds ws0 f)[k]).1.1 ∈ f.addresses :=
          Expr.addr_of_mem_positions ws0 (Expr.mem_positions_of_srcEnds ws0 (List.getElem_mem c))
        rw [ite_eq_left c, hget, ite_eq_left hm, srcMult_eq_W f hf (fun a ha => hseg a (List.mem_append_left _ ha))
          k c, rootTerm_eq_shift _ (0 + _), Nat.zero_add]
      · have c' : k - (Expr.srcEnds ws0 f).length < (Expr.srcEnds ws0 g).length := by omega
        have hget : (Expr.srcEnds ws0 (.tensor f g))[k] =
            (Expr.srcEnds ws0 g)[k - (Expr.srcEnds ws0 f).length] := by
          simp only [srcEnds_tensor, List.getElem_append_right (Nat.le_of_not_lt c)]
        have hm : ((Expr.srcEnds ws0 g)[k - (Expr.srcEnds ws0 f).length]).1.1 ∈ g.addresses :=
          Expr.addr_of_mem_positions ws0 (Expr.mem_positions_of_srcEnds ws0 (List.getElem_mem c'))
        rw [ite_eq_right c, hget, ite_eq_right (fun h => hdisj _ h hm), srcMult_add,
          srcMult_eq_W g hg (fun a ha => hseg a (List.mem_append_right _ ha)) _ c', Nat.zero_add]

/-- **The factor of a join is the factor between the words of its two ends.** -/
theorem joinFactor_eq_W : ∀ (r : Recipe), r.addresses.Nodup →
    (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    ∀ {e e' : (ℕ × ℕ) × Bool}, Expr.joinPartner ws0 listOne tsrc r e = some e' →
      joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r 0 e =
        joinFactorW (nVC NT ws ra cutsAt) (rtC NT ws ra cutsAt) r e.1.1 e'.1.1
  | .coupon _ _ _, _, _, _, _, _ => rfl
  | .identity _, _, _, _, _, _ => rfl
  | .cup _, _, _, _, _, _ => rfl
  | .cap _, _, _, _, _, _ => rfl
  | .comp f g, hnd, hseg, e, e', hp => by
      have hf : f.addresses.Nodup := (List.nodup_append.mp hnd).1
      have hg : g.addresses.Nodup := (List.nodup_append.mp hnd).2.1
      have hdisj : ∀ a ∈ f.addresses, a ∉ g.addresses := fun a ha hb =>
        (List.nodup_append.mp hnd).2.2 a ha a hb rfl
      have hsegf := fun a ha => hseg a (List.mem_append_left g.addresses ha)
      have hsegg := fun a ha => hseg a (List.mem_append_right f.addresses ha)
      have hmem := Expr.joinPartner_mem ws0 listOne tsrc _ hp
      have hw : e.1.1 ∈ f.addresses ∨ e.1.1 ∈ g.addresses :=
        List.mem_append.mp (Expr.addr_of_mem_positions ws0 hmem.1)
      simp only [joinFactor, joinFactorW]
      rcases hw with hw | hw
      · rcases comp_join_cases_left hnd hp hw with ⟨hjf, -⟩ | ⟨hjf, hjg, ht, hs⟩
        · have hw' : e'.1.1 ∈ f.addresses :=
            Expr.addr_of_mem_positions ws0 (Expr.joinPartner_mem ws0 listOne tsrc _ hjf).2
          rw [hjf, Option.isSome_some, ite_eq_left rfl, ite_eq_left ⟨hw, hw'⟩]
          exact joinFactor_eq_W f hf hsegf hjf
        · have hk : (Expr.tgtEnds ws0 f).idxOf e < (Expr.srcEnds ws0 g).length := by
            by_contra hc
            rw [List.getElem?_eq_none (by omega)] at hs
            exact absurd hs (by simp)
          have he' : (Expr.srcEnds ws0 g)[(Expr.tgtEnds ws0 f).idxOf e] = e' := by
            rw [List.getElem?_eq_getElem hk] at hs
            exact Option.some.inj hs
          have hw' : e'.1.1 ∈ g.addresses := by
            rw [← he']
            exact Expr.addr_of_mem_positions ws0 (Expr.mem_positions_of_srcEnds ws0 (List.getElem_mem hk))
          rw [hjf, hjg, Option.isSome_none, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
            ite_eq_left ht, ite_eq_right (fun h => hdisj _ h.2 hw'), ite_eq_right (fun h => hdisj _ hw h.1),
            ite_eq_left hw, srcMult_add, srcMult_eq_W g hg hsegg _ hk, he', Nat.zero_add]
      · have hnf : e.1.1 ∉ f.addresses := fun h => hdisj _ h hw
        rcases comp_join_cases_right hnd hp hw with ⟨hjf, hjg, -⟩ | ⟨hjf, hjg, ht, hs, ht'⟩
        · have hw' : e'.1.1 ∈ g.addresses :=
            Expr.addr_of_mem_positions ws0 (Expr.joinPartner_mem ws0 listOne tsrc _ hjg).2
          rw [hjf, hjg, Option.isSome_none, Option.isSome_some, ite_eq_right Bool.false_ne_true, ite_eq_left rfl,
            ite_eq_right (fun h => hnf h.1), ite_eq_left ⟨hw, hw'⟩, joinFactor_add, joinFactor_eq_W g hg hsegg hjg,
            Nat.zero_add]
        · have hk : (Expr.srcEnds ws0 g).idxOf e < (Expr.srcEnds ws0 g).length := List.idxOf_lt_length_of_mem hs
          have hw' : e'.1.1 ∈ f.addresses := by
            have hk' : (Expr.srcEnds ws0 g).idxOf e < (Expr.tgtEnds ws0 f).length := by
              by_contra hc
              rw [List.getElem?_eq_none (by omega)] at ht'
              exact absurd ht' (by simp)
            rw [List.getElem?_eq_getElem hk'] at ht'
            rw [← Option.some.inj ht']
            exact Expr.addr_of_mem_positions ws0 (Expr.mem_positions_of_tgtEnds ws0 (List.getElem_mem hk'))
          rw [hjf, hjg, Option.isSome_none, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
            ite_eq_right ht, ite_eq_right (fun h => hnf h.1), ite_eq_right (fun h => hdisj _ hw' h.2),
            ite_eq_right hnf, srcMult_add,
            srcMult_eq_W g hg hsegg _ hk, List.getElem_idxOf hk, Nat.zero_add]
  | .tensor f g, hnd, hseg, e, e', hp => by
      have hf : f.addresses.Nodup := (List.nodup_append.mp hnd).1
      have hg : g.addresses.Nodup := (List.nodup_append.mp hnd).2.1
      have hdisj : ∀ a ∈ f.addresses, a ∉ g.addresses := fun a ha hb =>
        (List.nodup_append.mp hnd).2.2 a ha a hb rfl
      have hsegf := fun a ha => hseg a (List.mem_append_left g.addresses ha)
      have hsegg := fun a ha => hseg a (List.mem_append_right f.addresses ha)
      simp only [joinFactor, joinFactorW]
      rw [Expr.joinPartner_tensor] at hp
      cases hjf : Expr.joinPartner ws0 listOne tsrc f e with
      | some x =>
          rw [hjf] at hp
          simp only [Option.orElse_some, Option.some.injEq] at hp
          subst hp
          have hm := Expr.joinPartner_mem ws0 listOne tsrc _ hjf
          rw [Option.isSome_some, ite_eq_left rfl, ite_eq_left ⟨Expr.addr_of_mem_positions ws0 hm.1,
            Expr.addr_of_mem_positions ws0 hm.2⟩]
          exact joinFactor_eq_W f hf hsegf hjf
      | none =>
          rw [hjf] at hp
          simp only [Option.orElse_none] at hp
          have hm := Expr.joinPartner_mem ws0 listOne tsrc _ hp
          have hnf : e.1.1 ∉ f.addresses := fun h => hdisj _ h (Expr.addr_of_mem_positions ws0 hm.1)
          rw [Option.isSome_none, ite_eq_right Bool.false_ne_true, ite_eq_right (fun h => hnf h.1), joinFactor_add,
            joinFactor_eq_W g hg hsegg hp, Nat.zero_add]

end Agree

/-! ## The numbers of variables and the top labels from data at the leaves -/

section Leaves

variable (L : Recipe → ℕ × AccTerm)

/-- The number of variables of a subrecipe from the data at its leaves. -/
def nVL : Recipe → ℕ
  | .comp f g => nVL f + nVL g
  | .tensor f g => nVL f + nVL g
  | e => (L e).1

/-- The top label of a subrecipe from the data at its leaves. -/
def rtL : Recipe → AccTerm
  | .comp f g => .mul (AccTerm.shift (nVL L f) (rtL g)) (rtL f)
  | .tensor f g => .mul (rtL f) (AccTerm.shift (nVL L f) (rtL g))
  | e => (L e).2

/-- The leaves of a recipe. -/
def leavesOf : Recipe → List Recipe
  | .comp f g => leavesOf f ++ leavesOf g
  | .tensor f g => leavesOf f ++ leavesOf g
  | e => [e]

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

/-- **Data at the leaves agreeing with their expressions give the numbers of variables and the top labels of the
expressions of all subrecipes.** -/
theorem nVL_rtL_eq : ∀ r : Recipe, (∀ e ∈ leavesOf r, L e = (nVC NT ws ra cutsAt e, rtC NT ws ra cutsAt e)) →
    nVL L r = nVC NT ws ra cutsAt r ∧ rtL L r = rtC NT ws ra cutsAt r
  | .coupon l s t, h => by
      have := h _ (List.mem_singleton_self _)
      exact ⟨by simp only [nVL, this], by simp only [rtL, this]⟩
  | .identity w, h => by
      have := h _ (List.mem_singleton_self _)
      exact ⟨by simp only [nVL, this], by simp only [rtL, this]⟩
  | .cup w, h => by
      have := h _ (List.mem_singleton_self _)
      exact ⟨by simp only [nVL, this], by simp only [rtL, this]⟩
  | .cap w, h => by
      have := h _ (List.mem_singleton_self _)
      exact ⟨by simp only [nVL, this], by simp only [rtL, this]⟩
  | .comp f g, h => by
      obtain ⟨hf1, hf2⟩ := nVL_rtL_eq f fun e he => h e (List.mem_append_left _ he)
      obtain ⟨hg1, hg2⟩ := nVL_rtL_eq g fun e he => h e (List.mem_append_right _ he)
      refine ⟨by rw [nVL, hf1, hg1, nVC, nVC, nVC, nVars_recipeC_comp], ?_⟩
      show AccTerm.mul (AccTerm.shift (nVL L f) (rtL L g)) (rtL L f) =
        rootTerm (CExpr.comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)) 0
      rw [hf1, hf2, hg2]
      simp only [rootTerm, Nat.zero_add, rtC, nVC, nVars]
      rw [rootTerm_eq_shift _ (CExpr.varKinds _).length]
  | .tensor f g, h => by
      obtain ⟨hf1, hf2⟩ := nVL_rtL_eq f fun e he => h e (List.mem_append_left _ he)
      obtain ⟨hg1, hg2⟩ := nVL_rtL_eq g fun e he => h e (List.mem_append_right _ he)
      refine ⟨by rw [nVL, hf1, hg1, nVC, nVC, nVC, nVars_recipeC_tensor], ?_⟩
      show AccTerm.mul (rtL L f) (AccTerm.shift (nVL L f) (rtL L g)) =
        rootTerm (CExpr.tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)) 0
      rw [hf1, hf2, hg2]
      simp only [rootTerm, Nat.zero_add, rtC, nVC, nVars]
      rw [rootTerm_eq_shift _ (CExpr.varKinds _).length]

/-- The multiplier of a word from the data at the leaves. -/
theorem srcMultW_leaves : ∀ r : Recipe, (∀ e ∈ leavesOf r, L e = (nVC NT ws ra cutsAt e, rtC NT ws ra cutsAt e)) →
    ∀ x, srcMultW (nVL L) (rtL L) r x = srcMultW (nVC NT ws ra cutsAt) (rtC NT ws ra cutsAt) r x
  | .coupon _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .comp f g, h, x => by
      simp only [srcMultW]
      exact srcMultW_leaves f (fun e he => h e (List.mem_append_left _ he)) x
  | .tensor f g, h, x => by
      have hf := fun e he => h e (List.mem_append_left (leavesOf g) he)
      have hg := fun e he => h e (List.mem_append_right (leavesOf f) he)
      simp only [srcMultW, (nVL_rtL_eq L NT ws ra cutsAt f hf).1, (nVL_rtL_eq L NT ws ra cutsAt g hg).2,
        srcMultW_leaves f hf x, srcMultW_leaves g hg x]

/-- **The factor between two words from the data at the leaves.** -/
theorem joinFactorW_leaves : ∀ r : Recipe,
    (∀ e ∈ leavesOf r, L e = (nVC NT ws ra cutsAt e, rtC NT ws ra cutsAt e)) →
    ∀ w w', joinFactorW (nVL L) (rtL L) r w w' = joinFactorW (nVC NT ws ra cutsAt) (rtC NT ws ra cutsAt) r w w'
  | .coupon _ _ _, _, _, _ => rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .comp f g, h, w, w' => by
      have hf := fun e he => h e (List.mem_append_left (leavesOf g) he)
      have hg := fun e he => h e (List.mem_append_right (leavesOf f) he)
      simp only [joinFactorW, (nVL_rtL_eq L NT ws ra cutsAt f hf).1, joinFactorW_leaves f hf w w',
        joinFactorW_leaves g hg w w', srcMultW_leaves L NT ws ra cutsAt g hg]
  | .tensor f g, h, w, w' => by
      have hf := fun e he => h e (List.mem_append_left (leavesOf g) he)
      have hg := fun e he => h e (List.mem_append_right (leavesOf f) he)
      simp only [joinFactorW, (nVL_rtL_eq L NT ws ra cutsAt f hf).1, joinFactorW_leaves f hf w w',
        joinFactorW_leaves g hg w w']

end Leaves

/-- **The data at the leaves from a table at the addresses**: a coupon at its target, a cap at its word; no variable
and the unit at an identity and a cup. -/
def leafL (tbl : List (ℕ × (ℕ × AccTerm))) : Recipe → ℕ × AccTerm
  | .coupon _ _ t => (tbl.lookup t).getD (0, .one)
  | .cap w => (tbl.lookup w).getD (0, .one)
  | _ => (0, .one)

/-! ## The data of the subrecipes by one pass over the tokens -/

section Pass

/-- **The data of a subrecipe at two words**: whether it reads each word, its number of variables, its top label,
the multipliers of the two words and the factor between them. -/
abbrev FRec := (Bool × Bool) × ℕ × AccTerm × (AccTerm × AccTerm) × AccTerm

variable (L : Recipe → ℕ × AccTerm) (w w' : ℕ)

/-- The data of a subrecipe at two words. -/
def recOf (e : Recipe) : FRec :=
  ((decide (w ∈ e.addresses), decide (w' ∈ e.addresses)), nVL L e, rtL L e,
    (srcMultW (nVL L) (rtL L) e w, srcMultW (nVL L) (rtL L) e w'), joinFactorW (nVL L) (rtL L) e w w')

/-- **The combination of the data of two subrecipes** at a composite (tag `4`) or a tensor. -/
def combineF (tag : ℕ) (f g : FRec) : FRec :=
  if tag = 4 then
    ((f.1.1 || g.1.1, f.1.2 || g.1.2), f.2.1 + g.2.1, .mul (AccTerm.shift f.2.1 g.2.2.1) f.2.2.1, f.2.2.2.1,
      if f.1.1 && f.1.2 then f.2.2.2.2 else if g.1.1 && g.1.2 then AccTerm.shift f.2.1 g.2.2.2.2
      else if f.1.1 then AccTerm.shift f.2.1 g.2.2.2.1.2 else .inv (AccTerm.shift f.2.1 g.2.2.2.1.1))
  else
    ((f.1.1 || g.1.1, f.1.2 || g.1.2), f.2.1 + g.2.1, .mul f.2.2.1 (AccTerm.shift f.2.1 g.2.2.1),
      (if f.1.1 then .mul f.2.2.2.1.1 (AccTerm.shift f.2.1 g.2.2.1) else AccTerm.shift f.2.1 g.2.2.2.1.1,
        if f.1.2 then .mul f.2.2.2.1.2 (AccTerm.shift f.2.1 g.2.2.1) else AccTerm.shift f.2.1 g.2.2.2.1.2),
      if f.1.1 && f.1.2 then f.2.2.2.2 else AccTerm.shift f.2.1 g.2.2.2.2)

/-- **One token of the pass**: a leaf pushes its data, a composite or a tensor combines the two last subrecipes. -/
def fstep (leaf : Token → FRec) (st : List FRec) (t : Token) : List FRec :=
  if t.1 ≤ 3 then leaf t :: st else
    match st with
    | g :: f :: rest => combineF t.1 f g :: rest
    | _ => st

/-- The data of the leaf of a token. -/
def leafRec (t : Token) : FRec := recOf L w w' (leafExpr t)

/-- Combining factor records with tag four gives the record of the composite. -/
theorem combineF_comp (f g : Recipe) : combineF 4 (recOf L w w' f) (recOf L w w' g) = recOf L w w' (.comp f g) := by
  simp only [combineF, ↓reduceIte, recOf, Expr.addresses, List.mem_append, nVL, rtL, srcMultW, joinFactorW,
    Bool.decide_or, Bool.and_eq_true, decide_eq_true_eq]

/-- Combining factor records with tag five gives the record of the tensor. -/
theorem combineF_tensor (f g : Recipe) :
    combineF 5 (recOf L w w' f) (recOf L w w' g) = recOf L w w' (.tensor f g) := by
  simp only [combineF, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte, recOf, Expr.addresses, List.mem_append, nVL, rtL,
    srcMultW, joinFactorW, Bool.decide_or, Bool.and_eq_true, decide_eq_true_eq]

/-- **The pass over the tokens of a subrecipe pushes its data.** -/
theorem foldl_fstep_serialize : ∀ (e : Recipe) (rest : List Token) (st : List FRec),
    (e.serialize ++ rest).foldl (fstep (leafRec L w w')) st = rest.foldl (fstep (leafRec L w w')) (recOf L w w' e :: st)
  | .coupon _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .comp f g, rest, st => by
      rw [Expr.serialize, List.append_assoc, List.append_assoc, foldl_fstep_serialize f, foldl_fstep_serialize g,
        List.singleton_append, List.foldl_cons]
      simp only [fstep, show ¬ (4 : ℕ) ≤ 3 by omega, ↓reduceIte, combineF_comp]
  | .tensor f g, rest, st => by
      rw [Expr.serialize, List.append_assoc, List.append_assoc, foldl_fstep_serialize f, foldl_fstep_serialize g,
        List.singleton_append, List.foldl_cons]
      simp only [fstep, show ¬ (5 : ℕ) ≤ 3 by omega, ↓reduceIte, combineF_tensor]

end Pass

end SymPlGH.Record.Direct
