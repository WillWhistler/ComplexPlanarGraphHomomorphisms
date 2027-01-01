module

public import SymPlGH.Paper.Section14PlusLiftRotMap
public import SymPlGH.Paper.Section14PlusDiscKeysRepeat

/-!
# The keyed local tensors of the expansion and of the family of discs, node after node (proof of Lemma 14.36)

Along the expressions of a record, the parts of every node of the family of discs with seams below which no node lies
twice have their keyed local tensors at the lifts of the expansion of the node (`liftParts_below`): the step at each
kind of node (`LiftNodes`, `LiftWraps`, `LiftRotMap`) reads the parts of the nodes it refers to, whose keys lie at
nodes below them, so that the keys of two different arguments never meet.

* `fold_getD`: a list written node after node holds at each node its value given the earlier values;
* `liftParts_below`: the induction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

/-! ## Lists written node after node -/

/-- **A list written node after node holds at each node its value given the earlier values.** -/
theorem fold_getD {α : Type} (d : α) (node : (ℕ → α) → ℕ → ENode → α) (Fr : ℕ → List α → List ENode → List α)
    (hnil : ∀ i acc, Fr i acc [] = acc)
    (hcons : ∀ i acc e rest, Fr i acc (e :: rest) = Fr (i + 1) (acc ++ [node (fun j => acc.getD j d) i e]) rest) :
    ∀ (es : List ENode) (i : ℕ) (acc : List α), acc.length = i →
      acc <+: Fr i acc es ∧ ∀ m (hm : m < es.length), ∃ env : ℕ → α,
        (∀ j < i + m, env j = (Fr i acc es).getD j d) ∧ (Fr i acc es).getD (i + m) d = node env (i + m) es[m]
  | [], i, acc, h => ⟨by rw [hnil], fun m hm => by simp at hm⟩
  | e :: rest, i, acc, h => by
      obtain ⟨hp, hg⟩ := fold_getD d node Fr hnil hcons rest (i + 1)
        (acc ++ [node (fun j => acc.getD j d) i e]) (by simp [h])
      rw [hcons]
      refine ⟨(List.prefix_append acc _).trans hp, fun m hm => ?_⟩
      have hpre : ∀ j < i + 1, (Fr (i + 1) (acc ++ [node (fun j => acc.getD j d) i e]) rest).getD j d =
          (acc ++ [node (fun j => acc.getD j d) i e]).getD j d := by
        intro j hj
        obtain ⟨t, ht⟩ := hp
        rw [← ht, List.getD_append _ _ _ _ (by simp [h]; omega)]
      cases m with
      | zero =>
          refine ⟨fun j => acc.getD j d, fun j hj => ?_, ?_⟩
          · rw [hpre j (by omega), List.getD_append _ _ _ _ (by omega)]
          · simp only [Nat.add_zero]
            rw [hpre i (by omega), List.getD_append_right _ _ _ _ (by omega)]
            simp [h]
      | succ m =>
          obtain ⟨env, h1, h2⟩ := hg m (by simpa using hm)
          refine ⟨env, fun j hj => h1 j (by omega), ?_⟩
          rw [show i + (m + 1) = i + 1 + m by omega, h2]
          rfl

/-! ## The induction -/

section Induction

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (cands : Bool → List Letter)
  (X : CompressedExpansion P.R.signature) {H : Type} [Group H] (σ : Fin P.R.letters → H) (F : PlusVarKey → Prop)
  (Nt : Fin P.R.signature.coupons → Prop)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐋" => r.exprLegs K
local notation "𝐥𝐓" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐥𝐃" => Record.discLeg Cat K r
local notation "𝐫𝐃" => rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI
local notation "𝐞𝐓" => fun j => (Cat.plusFrom r.program 𝐥𝐓 K 𝐋 0 [] r.exprs).getD j none
local notation "𝐤𝐓" => fun j => (textKeysFrom Cat r.program 𝐥𝐓 K (rotTextKeys Cat r.program 𝐋) 0 [] r.exprs).getD j []
local notation "𝐩𝐃" => Record.partsEnv' Cat K cands r
local notation "𝐤𝐃" => fun j => (discKeysFrom Cat r.program 𝐥𝐃 K 𝐋 𝐫𝐃 (Record.partsEnv' Cat K cands r) 0 []
  r.exprs).getD j ⟨[], [], []⟩

theorem liftParts_of_none (kT : List PlusVarKey) (np : NodeParts P) (kp : KeyParts) :
    LiftParts Cat r.program X σ F Nt none kT np kp :=
  ⟨fun _ _ h _ => (by cases h), fun _ _ h _ => (by cases h), fun _ _ h _ => (by cases h)⟩

theorem below_succ_of_lt {u f : ℕ} (hu : u < r.exprs.length) :
    r.below (f + 1) u = u :: (r.exprs[u]).refs.flatMap (r.below f) := by
  simp [Record.below, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]

set_option maxHeartbeats 8000000 in
/-- **The parts of every node below which no node lies twice have their keyed local tensors at the lifts of its
expansion**, when the facts of the family hold at every node: the output words, the counts, the nodes of the keys of
the parts, the strings of the wraps and of the cups listed, a letter and its dual of inverse permutations, no key of a
local tensor of a map of a rotated form in the expansion, no local tensor at the key of a reader after a port, and the
step at the detached trees. -/
theorem liftParts_below (hB : r.ExprsBackward)
    (hleg : ∀ i e, r.exprs[i]? = some e → (∀ tR tL j k, e ≠ .rotMap tR tL j k) → ∀ j o a, 𝐥𝐓 i j o a = 𝐥𝐃 i j o a)
    (hwords : ∀ j, WordsOK Cat r.program X σ ((𝐞𝐓) j) (𝐩𝐃 j))
    (hcount : ∀ j, PartsCount Cat r.program X ((𝐞𝐓) j) ((𝐤𝐓) j) (𝐩𝐃 j) ((𝐤𝐃) j))
    (hKD : ∀ u f, u < f → (r.below f u).Nodup → ∀ key ∈ ((𝐤𝐃) u).all, key.node ∈ r.below f u)
    (hpws : ∀ ps, Cat.Listed (Cat.pws r.program ps))
    (hσ : ∀ a : Letter, σ (X.letterOf (a.1, !a.2)) = (σ (X.letterOf a))⁻¹)
    (hblocks : ∀ p, ∀ Xw ∈ cupBlocks Cat r.program p (Record.gapPlan Cat K r),
      Cat.Listed Xw ∧ Cat.Listed (WordNode.dualWord Xw))
    (hTL : ∀ j da, (𝐩𝐃 j).disc = some da → TgtsListed Cat (Disc.term 𝐊 da))
    (hTrot : ∀ j x, (𝐞𝐓) j = some x → ∀ key ∈ (𝐤𝐓) j, ∀ a b c, key ≠ .rot a b c)
    (hDtrans : ∀ j Δ, (𝐩𝐃 j).disc = some Δ → ∀ (m : ℕ) (s : Bool) (m₀ : ℕ),
      ((𝐤𝐃) j).disc[m]? = some (.trans j s m₀) →
        (CExpr.cocc (flatten Cat r.program (Disc.term 𝐊 Δ)))[m]? ≠ some true)
    (hdet : ∀ u t w, r.exprs[u]? = some (.detached t w) →
      LiftParts Cat r.program X σ F Nt ((𝐞𝐓) u) ((𝐤𝐓) u) (𝐩𝐃 u) ((𝐤𝐃) u)) :
    ∀ u f, u < f → (r.below f u).Nodup →
      LiftParts Cat r.program X σ F Nt ((𝐞𝐓) u) ((𝐤𝐓) u) (𝐩𝐃 u) ((𝐤𝐃) u) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro f huf hN
  by_cases hu : u < r.exprs.length
  swap
  · have : (𝐞𝐓) u = none := List.getD_eq_default _ _ (by
      rw [plusFrom_length]; simp; omega)
    rw [this]
    exact liftParts_of_none Cat r X σ F Nt _ _ _
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hbel := below_succ_of_lt r (f := f') hu
  rw [hbel] at hN
  -- the facts of the nodes referred to
  have hch : ∀ c ∈ (r.exprs[u]).refs, c < u ∧ c < f' ∧ (r.below f' c).Nodup := by
    intro c hc
    have hcu := hB u hu c hc
    exact ⟨hcu, by omega, (List.nodup_flatMap.mp (List.nodup_cons.mp hN).2).1 c hc⟩
  have hfacts : ∀ c ∈ (r.exprs[u]).refs, ChildFacts Cat r.program X σ F Nt ((𝐞𝐓) c) ((𝐤𝐓) c) (𝐩𝐃 c) ((𝐤𝐃) c) :=
    fun c hc => ⟨ih c (hch c hc).1 f' (hch c hc).2.1 (hch c hc).2.2, hwords c, hcount c⟩
  have hin : ∀ c ∈ (r.exprs[u]).refs, ∀ key ∈ (𝐤𝐓) c ++ ((𝐤𝐃) c).all, key.node ∈ r.below f' c := by
    intro c hc key hk
    rcases List.mem_append.mp hk with h | h
    · exact (textKeys_at_nodup Cat 𝐥𝐓 K hB c f' (hch c hc).2.1 (hch c hc).2.2).2 key h
    · exact hKD c f' (hch c hc).2.1 (hch c hc).2.2 key h
  have hnotu : ∀ c ∈ (r.exprs[u]).refs, u ∉ r.below f' c := by
    intro c hc h
    exact (List.nodup_cons.mp hN).1 (List.mem_flatMap.mpr ⟨c, hc, h⟩)
  -- the node written after the earlier nodes
  obtain ⟨-, hgT⟩ := fold_getD none (fun env i e => Cat.nodePlus r.program 𝐥𝐓 K 𝐋 env i e)
    (fun i acc es => Cat.plusFrom r.program 𝐥𝐓 K 𝐋 i acc es) (fun _ _ => rfl) (fun _ _ _ _ => rfl) r.exprs 0 [] rfl
  obtain ⟨-, hgK⟩ := fold_getD [] (fun env i e => nodeTextKeys Cat r.program 𝐥𝐓 K (rotTextKeys Cat r.program 𝐋) env i e)
    (fun i acc es => textKeysFrom Cat r.program 𝐥𝐓 K (rotTextKeys Cat r.program 𝐋) i acc es) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) r.exprs 0 [] rfl
  obtain ⟨-, hgP⟩ := fold_getD ⟨none, none, none⟩ (fun env i e => nodePartsWith Cat r.program 𝐥𝐃 K 𝐋
      (Record.gapPlan Cat K r) (rotMapDisc' Cat r.program 𝐥𝐃 cands K 𝐋) env i e)
    (fun i acc es => partsFromWith Cat r.program 𝐥𝐃 K 𝐋 (Record.gapPlan Cat K r)
      (rotMapDisc' Cat r.program 𝐥𝐃 cands K 𝐋) i acc es) (fun _ _ => rfl) (fun _ _ _ _ => rfl) r.exprs 0 [] rfl
  obtain ⟨-, hgD⟩ := fold_getD ⟨[], [], []⟩ (fun env i e => nodeDiscKeys Cat r.program 𝐥𝐃 K 𝐋 𝐫𝐃 𝐩𝐃 env i e)
    (fun i acc es => discKeysFrom Cat r.program 𝐥𝐃 K 𝐋 𝐫𝐃 𝐩𝐃 i acc es) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    r.exprs 0 [] rfl
  obtain ⟨e1, he1, hT⟩ := hgT u hu
  obtain ⟨e2, he2, hK⟩ := hgK u hu
  obtain ⟨e3, he3, hP⟩ := hgP u hu
  obtain ⟨e4, he4, hD⟩ := hgD u hu
  simp only [Nat.zero_add] at he1 he2 he3 he4 hT hK hP hD
  have hP' : 𝐩𝐃 u = nodePartsWith Cat r.program 𝐥𝐃 K 𝐋 (Record.gapPlan Cat K r)
      (rotMapDisc' Cat r.program 𝐥𝐃 cands K 𝐋) e3 u r.exprs[u] := hP
  have hei : r.exprs[u]? = some r.exprs[u] := List.getElem?_eq_getElem hu
  have eT : (𝐞𝐓) u = Cat.nodePlus r.program 𝐥𝐓 K 𝐋 e1 u r.exprs[u] := hT
  have eK : (𝐤𝐓) u = nodeTextKeys Cat r.program 𝐥𝐓 K (rotTextKeys Cat r.program 𝐋) e2 u r.exprs[u] := hK
  have eD : (𝐤𝐃) u = nodeDiscKeys Cat r.program 𝐥𝐃 K 𝐋 𝐫𝐃 e3 e4 u r.exprs[u] := by
    rw [show (𝐤𝐃) u = nodeDiscKeys Cat r.program 𝐥𝐃 K 𝐋 𝐫𝐃 𝐩𝐃 e4 u r.exprs[u] from hD]
    refine nodeDiscKeys_penv_congr Cat K r.program 𝐥𝐃 𝐋 𝐫𝐃 e4 u _ (fun a b hab => ?_)
    have ha : a ∈ (r.exprs[u]).refs := by rw [hab]; simp [ENode.refs]
    have hb : b ∈ (r.exprs[u]).refs := by rw [hab]; simp [ENode.refs]
    exact ⟨(he3 a (hch a ha).1).symm, (he3 b (hch b hb).1).symm⟩
  rw [eT, eK, hP', eD]
  have hf : ∀ c ∈ (r.exprs[u]).refs, ChildFacts Cat r.program X σ F Nt (e1 c) (e2 c) (e3 c) (e4 c) := by
    intro c hc
    rw [he1 c (hch c hc).1, he2 c (hch c hc).1, he3 c (hch c hc).1, he4 c (hch c hc).1]
    exact hfacts c hc
  have hin' : ∀ c ∈ (r.exprs[u]).refs, ∀ key ∈ e2 c ++ (e4 c).all, key.node ∈ r.below f' c := by
    intro c hc
    rw [he2 c (hch c hc).1, he4 c (hch c hc).1]
    exact hin c hc
  have hcnt : PartsCount Cat r.program X (Cat.nodePlus r.program 𝐥𝐓 K 𝐋 e1 u r.exprs[u])
      (nodeTextKeys Cat r.program 𝐥𝐓 K (rotTextKeys Cat r.program 𝐋) e2 u r.exprs[u])
      (nodePartsWith Cat r.program 𝐥𝐃 K 𝐋 (Record.gapPlan Cat K r) (rotMapDisc' Cat r.program 𝐥𝐃 cands K 𝐋) e3 u
        r.exprs[u]) (nodeDiscKeys Cat r.program 𝐥𝐃 K 𝐋 𝐫𝐃 e3 e4 u r.exprs[u]) := by
    have := hcount u; rw [eT, eK, hP', eD] at this; exact this
  have hTr : ∀ x₀, Cat.nodePlus r.program 𝐥𝐓 K 𝐋 e1 u r.exprs[u] = some x₀ →
      ∀ key ∈ nodeTextKeys Cat r.program 𝐥𝐓 K (rotTextKeys Cat r.program 𝐋) e2 u r.exprs[u], ∀ a b c,
      key ≠ .rot a b c := by
    intro x₀ hx₀
    have := hTrot u x₀ (by rw [eT]; exact hx₀); rw [eK] at this; exact this
  have hDt : ∀ Δ, (nodePartsWith Cat r.program 𝐥𝐃 K 𝐋 (Record.gapPlan Cat K r) (rotMapDisc' Cat r.program 𝐥𝐃 cands K 𝐋)
      e3 u r.exprs[u]).disc = some Δ → ∀ (m : ℕ) (s : Bool) (m₀ : ℕ),
      (nodeDiscKeys Cat r.program 𝐥𝐃 K 𝐋 𝐫𝐃 e3 e4 u r.exprs[u]).disc[m]? = some (.trans u s m₀) →
        (CExpr.cocc (flatten Cat r.program (Disc.term 𝐊 Δ)))[m]? ≠ some true := by
    intro Δ h; rw [← hP'] at h; have := hDtrans u Δ h; rw [eD] at this; exact this
  have hapart : ∀ a b, a ∈ (r.exprs[u]).refs → b ∈ (r.exprs[u]).refs → (r.below f' a ++ r.below f' b).Nodup →
      ∀ k ∈ e2 a ++ (e4 a).all, ∀ k' ∈ e2 b ++ (e4 b).all, k ≠ k' := by
    intro a b ha hb hnd k hk k' hk' e
    subst e
    exact not_mem_of_nodup_append hnd (hin' a ha k hk) (hin' b hb k hk')
  have hdet' := hdet u
  rw [eT, eK, hP', eD] at hdet'
  have hleg' := hleg u (r.exprs[u]) hei
  have hTL' : ∀ c, c < u → ∀ da, (e3 c).disc = some da → TgtsListed Cat (Disc.term 𝐊 da) := by
    intro c hc da h; rw [he3 c hc] at h; exact hTL c da h
  have hnodeRefs := hN
  revert hf hin' hcnt hTr hDt hapart hdet' hleg' hnodeRefs hnotu hch hei
  generalize r.exprs[u] = e
  intro hch hnotu hei hf hin' hcnt hTr hDt hapart hdet' hleg' hnodeRefs
  cases e with
  | fixed t sw gw =>
      exact liftParts_fixed (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) e1 e3 e2 e4 u t sw gw (hleg' (by intro _ _ _ _ h; cases h))
  | fixedMap t sw gw =>
      exact liftParts_fixedMap (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) e1 e3 e2 e4 u t sw gw (hleg' (by intro _ _ _ _ h; cases h))
  | cup p => exact liftParts_cup (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) e1 e3 e2 e4 u p
  | ident p => exact liftParts_ident (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) e1 e3 e2 e4 u p
  | transport p w inv => exact liftParts_transport (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) e1 e3 e2 e4 u p w inv
  | detached t w => exact hdet' t w hei
  | scalar c a => exact liftParts_scalar (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) e1 e3 e2 e4 u c a (hf a (by simp [ENode.refs])).lift
  | close a n p => exact liftParts_close (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) e1 e3 e2 e4 u a n p (hf a (by simp [ENode.refs])).lift
  | bend a n => exact liftParts_bend (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) e1 e3 e2 e4 u a n (hf a (by simp [ENode.refs])).lift
  | rotate a k => exact liftParts_rotate (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) hpws e1 e3 e2 e4 u a k (hf a (by simp [ENode.refs])).lift
  | placeCup p a n =>
      exact liftParts_placeCup (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) hσ e1 e3 e2 e4 u p a n (hf a (by simp [ENode.refs])).lift (hblocks p)
        (hTL' a (hch a (by simp [ENode.refs])).1)
  | juxt a b =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hnodeRefs
      exact liftParts_juxt (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) e1 e3 e2 e4 u a b (hf a (by simp [ENode.refs])) (hf b (by simp [ENode.refs]))
        (hapart a b (by simp [ENode.refs]) (by simp [ENode.refs])
          (by have := (List.nodup_cons.mp hnodeRefs).2; simpa using this))
  | mtensor a b =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hnodeRefs
      exact liftParts_mtensor (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) e1 e3 e2 e4 u a b (hf a (by simp [ENode.refs])) (hf b (by simp [ENode.refs]))
        (hapart a b (by simp [ENode.refs]) (by simp [ENode.refs])
          (by have := (List.nodup_cons.mp hnodeRefs).2; simpa using this))
  | apply m a =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hnodeRefs
      exact liftParts_apply (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) e1 e3 e2 e4 u m a (hf a (by simp [ENode.refs])) (hf m (by simp [ENode.refs]))
        (hapart a m (by simp [ENode.refs]) (by simp [ENode.refs])
          (by have := (List.nodup_cons.mp hnodeRefs).2; simpa using this))
  | mcomp a b =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hnodeRefs
      exact liftParts_mcomp (G := Record.gapPlan Cat K r) (legD := 𝐥𝐃) (rotD := 𝐫𝐃) e1 e3 e2 e4 u a b (hf a (by simp [ENode.refs])) (hf b (by simp [ENode.refs]))
        (hapart a b (by simp [ENode.refs]) (by simp [ENode.refs])
          (by have := (List.nodup_cons.mp hnodeRefs).2; simpa using this))
  | rotMap tR tL j k =>
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil] at hnodeRefs
      have hRm : tR ∈ ENode.refs (.rotMap tR tL j k) := by simp [ENode.refs]
      have hLm : tL ∈ ENode.refs (.rotMap tR tL j k) := by simp [ENode.refs]
      have hJm : j ∈ ENode.refs (.rotMap tR tL j k) := by simp [ENode.refs]
      have hnd := (List.nodup_cons.mp hnodeRefs).2
      have dRJ : ∀ x, x ∈ r.below f' tR → x ∈ r.below f' j → False := fun x h1 h2 =>
        not_mem_of_nodup_append hnd h1 (by simp [h2])
      have dLJ : ∀ x, x ∈ r.below f' tL → x ∈ r.below f' j → False := fun x h1 h2 =>
        not_mem_of_nodup_append (List.nodup_append.mp hnd).2.1 h1 (by simp [h2])
      refine liftParts_rotMap hpws e1 e3 e2 e4 u tR tL j k (hf j hJm).lift hcnt.1 (fun Δ h => ?_)
        (hf j hJm).count.1 (hf j hJm).count.2.1 (fun x₀ hx₀ key hk => hTr x₀ hx₀ key hk) ?_ ?_ ?_ (fun Δ h => ?_)
      · have := hcnt.2.1 Δ (by rw [nodePartsWith_rotMap, h]; rfl)
        simpa [nodeDiscKeys, KeyParts.ofDisc] using this
      · intro key hk hkd
        have hj' := hin' j hJm key (by simp [KeyParts.all, hkd])
        rcases List.mem_append.mp hk with h | h
        · exact dLJ _ (hin' tL hLm key (List.mem_append_left _ h)) hj'
        · exact dRJ _ (hin' tR hRm key (List.mem_append_left _ h)) hj'
      · intro key hk e
        exact hnotu j hJm (e ▸ hin' j hJm key (by simp [KeyParts.all, hk]))
      · intro key hk e
        exact hnotu j hJm (e ▸ hin' j hJm key (List.mem_append_left _ hk))
      · have := hDt Δ (by rw [nodePartsWith_rotMap, h]; rfl)
        simpa [nodeDiscKeys, KeyParts.ofDisc] using this
end Induction

end SymPlGH.Paper.Section14Record
