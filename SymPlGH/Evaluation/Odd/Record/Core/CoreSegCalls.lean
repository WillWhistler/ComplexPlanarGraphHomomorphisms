module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreReadRoute
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegments

/-!
# The calls of the definitions of a subterm and the blocks of the first arms

Lemma 14.36 (the nested fold of an island core; the supports from the leaves to the root).

The definitions of the nodes of a subterm (`siteDefs`) read the blocks of the nodes at the places, sites and starts at
which the recursion reaches them (`SiteCall`). Two families of blocks agreeing at these calls give the same definitions
(`siteDefs_congr_calls`). The blocks of the first arms of the composites, with their root tokens, depend only on the
first token and the start of the walk (`armPairsStd`, `armPairs_eq_std`, `tokOfBlock_eq_std`); every composite reached
off the leaves is listed (`siteCall_mem_armPairsStd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FoldDefs)
open EvenProg (rootAt tokens_length_comp tokens_length_tensor tokens_length_pos)

/-! ## The calls of the definitions -/

section Calls

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (W : ℕ) (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **The calls of the definitions of a subterm** `c` read at the place `q`, the offset `off`, the site `(ρ, s)` and the
start `st`: the node itself, the arms of a composite off the island cores and the occurrences read at their outputs,
and the arms of a tensor product, at the places, offsets, sites and starts at which `siteDefs` reads them. -/
inductive SiteCall (c : CExpr S) (q off : ℕ) (ρ s : H) (st : ℕ) : CExpr S → ℕ → ℕ → H → H → ℕ → Prop
  | root : SiteCall c q off ρ s st c q off ρ s st
  | compL {f g : CExpr S} {q' off' : ℕ} {ρ' s' : H} {st' : ℕ} :
      SiteCall c q off ρ s st (.comp f g) q' off' ρ' s' st' →
      (island (.comp f g) || occReadNode carries f g) = false → SiteCall c q off ρ s st f q' off' ρ' s' st'
  | compR {f g : CExpr S} {q' off' : ℕ} {ρ' s' : H} {st' : ℕ} :
      SiteCall c q off ρ s st (.comp f g) q' off' ρ' s' st' →
      (island (.comp f g) || occReadNode carries f g) = false →
      SiteCall c q off ρ s st g (q' + f.tokens.length) (off' + nWord f) ρ' 1 (st' + W * evalVisits carries island f)
  | tens_l {f g : CExpr S} {q' off' : ℕ} {ρ' s' : H} {st' : ℕ} :
      SiteCall c q off ρ s st (.tensor f g) q' off' ρ' s' st' →
      SiteCall c q off ρ s st f q' off' (permLift (outP g) ρ') (permTwist (inProgram g) (outP g) ρ' * s') st'
  | tens_r {f g : CExpr S} {q' off' : ℕ} {ρ' s' : H} {st' : ℕ} :
      SiteCall c q off ρ s st (.tensor f g) q' off' ρ' s' st' →
      SiteCall c q off ρ s st g (q' + f.tokens.length) (off' + nWord f) ρ' s' (st' + W * evalVisits carries island f)

variable {r₀ : ℕ} (blkC₁ blkT₁ blkC₂ blkT₂ : CExpr S → ℕ → H → H → ℕ → ℕ → FoldDefs r₀)
  (blkL₁ blkL₂ : CExpr S → ℕ → ℕ → H → H → FoldDefs r₀)

/-- **Blocks agreeing at the calls give the same definitions** (Lemma 14.36): when the blocks of the
composites and of the tensor products agree at the calls, at the blocks of their arms, and the leaf blocks agree at the
calls of the leaves of the evaluator, the definitions of the subterm agree. -/
theorem siteDefs_congr_calls (hlenC₂ : ∀ c off ρ s bf bg, (blkC₂ c off ρ s bf bg).length = W)
    (hlenT₂ : ∀ c off ρ s bf bg, (blkT₂ c off ρ s bf bg).length = W)
    (hlenL₂ : ∀ c t off ρ s, (blkL₂ c t off ρ s).length = W)
    (c : CExpr S) (q off : ℕ) (ρ s : H) (st : ℕ)
    (hC : ∀ f g q' off' ρ' s' st', SiteCall W inProgram outP carries island c q off ρ s st (.comp f g) q' off' ρ' s' st' →
      (island (.comp f g) || occReadNode carries f g) = false →
      blkC₁ (.comp f g) off' ρ' s' (st' + W * evalVisits carries island f - W)
          (st' + W * evalVisits carries island f + W * evalVisits carries island g - W) =
        blkC₂ (.comp f g) off' ρ' s' (st' + W * evalVisits carries island f - W)
          (st' + W * evalVisits carries island f + W * evalVisits carries island g - W))
    (hT : ∀ f g q' off' ρ' s' st', SiteCall W inProgram outP carries island c q off ρ s st (.tensor f g) q' off' ρ' s' st' →
      blkT₁ (.tensor f g) off' ρ' s' (st' + W * evalVisits carries island f - W)
          (st' + W * evalVisits carries island f + W * evalVisits carries island g - W) =
        blkT₂ (.tensor f g) off' ρ' s' (st' + W * evalVisits carries island f - W)
          (st' + W * evalVisits carries island f + W * evalVisits carries island g - W))
    (hL : ∀ c' q' off' ρ' s' st', SiteCall W inProgram outP carries island c q off ρ s st c' q' off' ρ' s' st' →
      IsEvalLeaf carries island c' → blkL₁ c' (rootAt q' c') off' ρ' s' = blkL₂ c' (rootAt q' c') off' ρ' s') :
    siteDefs W inProgram outP carries island blkC₁ blkT₁ blkL₁ c q off ρ s st =
      siteDefs W inProgram outP carries island blkC₂ blkT₂ blkL₂ c q off ρ s st := by
  suffices h : ∀ (c' : CExpr S) (q' off' : ℕ) (ρ' s' : H) (st' : ℕ),
      SiteCall W inProgram outP carries island c q off ρ s st c' q' off' ρ' s' st' →
      siteDefs W inProgram outP carries island blkC₁ blkT₁ blkL₁ c' q' off' ρ' s' st' =
        siteDefs W inProgram outP carries island blkC₂ blkT₂ blkL₂ c' q' off' ρ' s' st' from
    h c q off ρ s st .root
  intro c'
  induction c' with
  | comp f g ihf ihg =>
      intro q' off' ρ' s' st' hc
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · rw [siteDefs_comp_of_island W inProgram outP carries island _ _ _ hi,
          siteDefs_comp_of_island W inProgram outP carries island _ _ _ hi]
        exact hL _ _ _ _ _ _ hc hi
      · have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
        rw [siteDefs_comp W inProgram outP carries island _ _ _ hni, siteDefs_comp W inProgram outP carries island _ _ _ hni]
        simp only [armsDefsG]
        rw [ihf _ _ _ _ _ (.compL hc hni),
          length_siteDefs W inProgram outP carries island blkC₂ blkT₂ blkL₂ hlenC₂ hlenT₂ hlenL₂,
          ihg _ _ _ _ _ (.compR hc hni),
          length_siteDefs W inProgram outP carries island blkC₂ blkT₂ blkL₂ hlenC₂ hlenT₂ hlenL₂,
          hC f g q' off' ρ' s' st' hc hni]
  | tensor f g ihf ihg =>
      intro q' off' ρ' s' st' hc
      rw [siteDefs_tensor, siteDefs_tensor]
      simp only [armsDefsG]
      rw [ihf _ _ _ _ _ (.tens_l hc),
        length_siteDefs W inProgram outP carries island blkC₂ blkT₂ blkL₂ hlenC₂ hlenT₂ hlenL₂,
        ihg _ _ _ _ _ (.tens_r hc),
        length_siteDefs W inProgram outP carries island blkC₂ blkT₂ blkL₂ hlenC₂ hlenT₂ hlenL₂,
        hT f g q' off' ρ' s' st' hc]
  | _ =>
      intro q' off' ρ' s' st' hc
      rw [siteDefs_of_isEvalLeaf W inProgram outP carries island _ _ _ (by trivial),
        siteDefs_of_isEvalLeaf W inProgram outP carries island _ _ _ (by trivial)]
      exact hL _ _ _ _ _ _ hc (by trivial)

end Calls

/-! ## The blocks of the first arms at the first token and the start -/

section Arms

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (W : ℕ)

/-- **The blocks of the first arms of the composites with their root tokens, from a first token and a start**: the
pairs of `armPairs` on the walk whose visits are the first tokens and the starts. -/
def armPairsStd (c : CExpr S) (v : ℕ × ℕ) : List (ℕ × ℕ) :=
  armPairs carries island Prod.fst Prod.snd (fun v _ _ => v)
    (fun v f _ => (v.1 + f.tokens.length, v.2 + W * evalVisits carries island f)) (fun v _ _ => v)
    (fun v f _ => (v.1 + f.tokens.length, v.2 + W * evalVisits carries island f)) W c v

/-- The walk of the first tokens and the starts moves the starts as the blocks of `siteDefs`. -/
theorem blockArms_std :
    BlockArms carries island (Prod.snd : ℕ × ℕ → ℕ) (fun v _ _ => v)
      (fun v f _ => (v.1 + f.tokens.length, v.2 + W * evalVisits carries island f)) (fun v _ _ => v)
      (fun v f _ => (v.1 + f.tokens.length, v.2 + W * evalVisits carries island f)) W :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **The blocks of the first arms are distinct.** -/
theorem nodup_armPairsStd (hW : 1 ≤ W) (c : CExpr S) (v : ℕ × ℕ) :
    ((armPairsStd carries island W c v).map Prod.fst).Nodup :=
  nodup_armPairs carries island Prod.fst Prod.snd _ _ _ _ W (blockArms_std carries island W) hW c v

/-- **The blocks of the first arms lie in the blocks of the visits of the node, below its own block.** -/
theorem armPairsStd_range (hW : 1 ≤ W) (c : CExpr S) (v : ℕ × ℕ) :
    ∀ k ∈ (armPairsStd carries island W c v).map Prod.fst, v.2 ≤ k ∧ k + W < v.2 + W * evalVisits carries island c :=
  armPairs_range carries island Prod.fst Prod.snd _ _ _ _ W (blockArms_std carries island W) hW c v

variable {V : Type} (node : V → CExpr S) (tok st : V → ℕ) (armCL armCR armTL armTR : V → CExpr S → CExpr S → V)

/-- **The blocks of the first arms depend only on the first token and the start**: on a walk whose arms move the first
tokens as the tokens of the subterms and the starts as the blocks of `siteDefs`, the pairs are those of the first token
and the start of the visit. -/
theorem armPairs_eq_std (hb : BlockArms carries island st armCL armCR armTL armTR W)
    (hCL : ∀ v f g, tok (armCL v f g) = tok v) (hCR : ∀ v f g, tok (armCR v f g) = tok v + f.tokens.length)
    (hTL : ∀ v f g, tok (armTL v f g) = tok v) (hTR : ∀ v f g, tok (armTR v f g) = tok v + f.tokens.length) :
    ∀ (c : CExpr S) (v : V), armPairs carries island tok st armCL armCR armTL armTR W c v =
      armPairsStd carries island W c (tok v, st v)
  | .comp f g, v => by
      unfold armPairsStd
      simp only [armPairs]
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · simp only [hi, ite_true]
      · simp only [hi, Bool.false_eq_true, ite_false]
        rw [armPairs_eq_std hb hCL hCR hTL hTR f, armPairs_eq_std hb hCL hCR hTL hTR g, hCL, hCR, hb.cl, hb.cr]
        rfl
  | .tensor f g, v => by
      unfold armPairsStd
      simp only [armPairs]
      rw [armPairs_eq_std hb hCL hCR hTL hTR f, armPairs_eq_std hb hCL hCR hTL hTR g, hTL, hTR, hb.tl, hb.tr]
      rfl
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .select _, _ => rfl

/-- **The root token of the composite whose first arm has a block depends only on the first token and the start.** -/
theorem tokOfBlock_eq_std (hb : BlockArms carries island st armCL armCR armTL armTR W)
    (hCL : ∀ v f g, tok (armCL v f g) = tok v) (hCR : ∀ v f g, tok (armCR v f g) = tok v + f.tokens.length)
    (hTL : ∀ v f g, tok (armTL v f g) = tok v) (hTR : ∀ v f g, tok (armTR v f g) = tok v + f.tokens.length)
    (v₀ : V) (b : ℕ) :
    tokOfBlock carries island node tok st armCL armCR armTL armTR W v₀ b =
      (((armPairsStd carries island W (node v₀) (tok v₀, st v₀)).find? fun x => x.1 == b).map Prod.snd).getD 0 := by
  unfold tokOfBlock
  rw [armPairs_eq_std carries island W tok st armCL armCR armTL armTR hb hCL hCR hTL hTR]

end Arms

/-! ## The calls of the composites are listed -/

section Listed

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (W : ℕ) (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **The pairs of a called subterm are pairs of the subterm.** -/
theorem siteCall_sub_armPairsStd {c : CExpr S} {q off : ℕ} {ρ s : H} {st : ℕ} {c' : CExpr S} {q' off' : ℕ}
    {ρ' s' : H} {st' : ℕ} (h : SiteCall W inProgram outP carries island c q off ρ s st c' q' off' ρ' s' st') :
    ∀ x ∈ armPairsStd carries island W c' (q', st'), x ∈ armPairsStd carries island W c (q, st) := by
  induction h with
  | root => exact fun x hx => hx
  | @compL f g q₁ off₁ ρ₁ s₁ st₁ _ hni ih =>
      intro x hx
      refine ih x ?_
      unfold armPairsStd
      simp only [armPairs, hni, Bool.false_eq_true, ite_false]
      exact List.mem_append_left _ (List.mem_append_left _ hx)
  | @compR f g q₁ off₁ ρ₁ s₁ st₁ _ hni ih =>
      intro x hx
      refine ih x ?_
      unfold armPairsStd
      simp only [armPairs, hni, Bool.false_eq_true, ite_false]
      exact List.mem_append_left _ (List.mem_append_right _ hx)
  | @tens_l f g q₁ off₁ ρ₁ s₁ st₁ _ ih =>
      intro x hx
      refine ih x ?_
      unfold armPairsStd
      simp only [armPairs]
      exact List.mem_append_left _ hx
  | @tens_r f g q₁ off₁ ρ₁ s₁ st₁ _ ih =>
      intro x hx
      refine ih x ?_
      unfold armPairsStd
      simp only [armPairs]
      exact List.mem_append_right _ hx

/-- **The block of the first arm of a called composite is listed with its root token.** -/
theorem siteCall_mem_armPairsStd {c : CExpr S} {q off : ℕ} {ρ s : H} {st : ℕ} {f g : CExpr S} {q' off' : ℕ}
    {ρ' s' : H} {st' : ℕ} (h : SiteCall W inProgram outP carries island c q off ρ s st (.comp f g) q' off' ρ' s' st')
    (hni : (island (.comp f g) || occReadNode carries f g) = false) :
    (st' + W * evalVisits carries island f - W, rootAt q' (.comp f g)) ∈ armPairsStd carries island W c (q, st) := by
  refine siteCall_sub_armPairsStd W inProgram outP carries island h _ ?_
  unfold armPairsStd
  simp only [armPairs, hni, Bool.false_eq_true, ite_false]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **The root token of a called composite is read off the block of its first arm.** -/
theorem siteCall_find_armPairsStd (hW : 1 ≤ W) {c : CExpr S} {q off : ℕ} {ρ s : H} {st : ℕ} {f g : CExpr S}
    {q' off' : ℕ} {ρ' s' : H} {st' : ℕ}
    (h : SiteCall W inProgram outP carries island c q off ρ s st (.comp f g) q' off' ρ' s' st')
    (hni : (island (.comp f g) || occReadNode carries f g) = false) :
    (((armPairsStd carries island W c (q, st)).find? fun x => x.1 == st' + W * evalVisits carries island f - W).map
      Prod.snd).getD 0 = rootAt q' (.comp f g) := by
  rw [find?_fst_eq_of_nodup (nodup_armPairsStd carries island W hW c (q, st))
    (siteCall_mem_armPairsStd W inProgram outP carries island h hni)]
  rfl

end Listed

end SymPlGH.Evaluation.Odd.Record
