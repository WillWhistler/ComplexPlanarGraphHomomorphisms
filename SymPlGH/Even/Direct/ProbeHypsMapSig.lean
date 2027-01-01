module

public import SymPlGH.Even.Direct.Core.CoreWalkMapSig
public import SymPlGH.Evaluation.Odd.Record.LiftedProbeRows
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftMapSig
public import SymPlGH.Evaluation.Odd.Record.LegCopies
public import SymPlGH.Evaluation.Odd.Record.Row.RowMapSig
public import SymPlGH.Even.Direct.Route.RouteMirrorLabels
public import SymPlGH.Even.Direct.Route.RouteMirrorTable

/-!
# The hypotheses of the probe evaluator at the lifts along a map of coupon signatures

Lemma 14.37, read in the labelled frame of Lemma 14.24,
along a map of coupon signatures keeping the words and the matrices of the coupons (as the embedding of a datum into the
datum with mirrors).

The tests of the probe evaluator of a core with its coupons mapped are read at the mapped expressions (`pushSig`). When
the tests are false at the empty reader layer, a node accepted by a mapped test is the map of a node accepted by the
test (`exists_mapSig_of_pushSig`), and so is every word node (`exists_mapSig_of_isWordNode`) and every node of the
enlarged recursion form of the mapped tests (`exists_probeForm_of_pushSig`). Every field of `ProbeHypsL` is guarded by
one of these: the hypotheses at the mapped expressions hold whenever they hold at the expressions, with the handles
read at the mapped expressions, an expansion whose mapped nodes have the mapped expansions, word coordinates kept at the
word nodes, the same fitting and turns of the oracles, and consistent labellings, output selected words, probe rows and
local matrices kept along the map (`ProbeHypsL.mapSigWith`). The values at the lifts in typed coordinates of a mapped
node are those of the node (`LiftedLetters.typedVal_mapSig`), so the probe rows and the local matrices at the lifts are
kept when the matrices of the coupons are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section Shapes

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)

/-- **A node accepted by a test read at the mapped expressions is a mapped node accepted by the test**, when the test
is false at the empty reader layer. -/
theorem exists_mapSig_of_pushSig {g : CExpr S → Bool} (h0 : g (.select []) = false) {c' : CExpr S'}
    (h : pushSig f g c' = true) : ∃ c, CExpr.mapSig f c = c' ∧ g c = true := by
  unfold pushSig at h
  split at h
  · rename_i hc
    exact ⟨hc.choose, hc.choose_spec, h⟩
  · rw [h0] at h
    exact absurd h Bool.false_ne_true

/-- **Every word node is a mapped word node.** -/
theorem exists_mapSig_of_isWordNode {c' : CExpr S'} (h : IsWordNode c') :
    ∃ c, CExpr.mapSig f c = c' ∧ IsWordNode c := by
  rcases c' with _ | _ | ⟨l, s, t⟩ | w | w | w | _ | _ | _
  · exact h.elim
  · exact h.elim
  · exact ⟨.table l s t, rfl, trivial⟩
  · exact ⟨.identity w, rfl, trivial⟩
  · exact ⟨.cup w, rfl, trivial⟩
  · exact ⟨.cap w, rfl, trivial⟩
  · exact h.elim
  · exact h.elim
  · exact h.elim

/-- A function of four expressions read at the mapped expressions is the function at the expressions. -/
theorem pushSig_mapSig_four (hf : Function.Injective f) {α : Type} (g : CExpr S → CExpr S → CExpr S → CExpr S → α)
    (a b c e : CExpr S) :
    pushSig f (fun a₀ => pushSig f (fun b₀ => pushSig f (fun c₀ => pushSig f (fun e₀ => g a₀ b₀ c₀ e₀)
      (CExpr.mapSig f e)) (CExpr.mapSig f c)) (CExpr.mapSig f b)) (CExpr.mapSig f a) = g a b c e := by
  rw [pushSig_mapSig f hf, pushSig_mapSig f hf, pushSig_mapSig f hf]
  exact pushSig_mapSig f hf (fun e₀ => g a b c e₀) e

/-- **The outer words of a mapped word subdivision are those of the word subdivision.** -/
theorem stripWords_mapSig_iff (ws : WordProgram) (c : CExpr S) :
    StripWords ws (CExpr.mapSig f c) ↔ StripWords ws c := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | ⟨a, b⟩ | _ <;> try exact Iff.rfl
  rcases a with _ | _ | ⟨l, s, t⟩ | _ | _ | _ | _ | _ | _ <;> try exact Iff.rfl
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | ⟨b₁, b₂⟩ <;> try exact Iff.rfl
  rcases b₁ with _ | _ | _ | a₁ | _ | _ | _ | _ | _ <;> try exact Iff.rfl
  rcases b₂ with _ | _ | _ | _ | _ | _ | _ | _ | ⟨C, b₃⟩ <;> try exact Iff.rfl
  rcases b₃ with _ | _ | _ | a₂ | _ | _ | _ | _ | _ <;> exact Iff.rfl

/-- **The leg words of a mapped enlarged leaf are those of the enlarged leaf.** -/
theorem leafTie_mapSig_iff (ws : WordProgram) (c : CExpr S) :
    LeafTie ws (CExpr.mapSig f c) ↔ LeafTie ws c := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | ⟨a, b⟩ | _ <;> try exact Iff.rfl
  rcases a with _ | _ | _ | _ | _ | _ | _ | _ | ⟨a₁, a₂⟩ <;> try exact Iff.rfl
  rcases a₁ with _ | _ | _ | w₀ | _ | _ | _ | _ | _ <;> try exact Iff.rfl
  rcases a₂ with _ | _ | _ | _ | _ | _ | _ | _ | ⟨a₃, a₄⟩ <;> try exact Iff.rfl
  rcases a₃ with _ | _ | _ | _ | _ | _ | _ | ⟨a₅, a₆⟩ | _ <;> try exact Iff.rfl
  rcases a₅ with _ | _ | _ | _ | _ | _ | _ | _ | ⟨D, a₈⟩ <;> try exact Iff.rfl
  rcases a₈ with _ | _ | _ | ds | _ | _ | _ | _ | _ <;> try exact Iff.rfl
  rcases a₆ with _ | _ | _ | _ | _ | _ | _ | _ | ⟨a₉, a₁₀⟩ <;> try exact Iff.rfl
  rcases a₉ with _ | _ | _ | i | _ | _ | _ | _ | _ <;> try exact Iff.rfl
  rcases a₁₀ with _ | _ | _ | _ | _ | _ | _ | _ | ⟨a₁₁, a₁₂⟩ <;> try exact Iff.rfl
  rcases a₁₁ with _ | _ | _ | _ | _ | ds' | _ | _ | _ <;> try exact Iff.rfl
  rcases a₁₂ with _ | _ | _ | e | _ | _ | _ | _ | _ <;> try exact Iff.rfl
  rcases a₄ with _ | _ | _ | w₁ | _ | _ | _ | _ | _ <;> try exact Iff.rfl
  rcases b with _ | _ | ⟨l, s, t⟩ | _ | _ | _ | _ | _ | _ <;> exact Iff.rfl

variable {isLocal isStripP isLeafP : CExpr S → Bool}

/-- **A mapped node read by the leaf handle of the mapped tests is read by the leaf handle.** -/
theorem probeLeaf_of_mapSig (hf : Function.Injective f) {c : CExpr S}
    (h : ProbeLeaf (pushSig f isLocal) (pushSig f isStripP) (CExpr.mapSig f c)) : ProbeLeaf isLocal isStripP c := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | ⟨a, g⟩ | ⟨a, g⟩
  all_goals try trivial
  · obtain ⟨hl, hs⟩ := h
    refine ⟨(pushSig_mapSig f hf isLocal a).symm.trans hl, ?_⟩
    rintro i₁ C i₂ rfl
    exact (pushSig_mapSig f hf isStripP (.comp a (.tensor i₁ (.tensor C i₂)))).symm.trans (hs _ _ _ rfl)

variable (isLocal isStripP isLeafP) in
/-- The enlarged form of a local map followed by a node is the enlarged form of the node. -/
theorem probeForm_comp_of_local {a g : CExpr S} (hl : isLocal a = true) :
    ProbeForm isLocal isStripP isLeafP (.comp a g) ↔ ProbeForm isLocal isStripP isLeafP g := by
  rcases g with _ | _ | _ | _ | _ | _ | _ | _ | ⟨i₁, g₂⟩
  all_goals try (simp [ProbeForm, hl]; done)
  rcases g₂ with _ | _ | _ | _ | _ | _ | _ | _ | ⟨C, i₂⟩
  all_goals simp [ProbeForm, hl]

variable (isLocal isStripP isLeafP) in
/-- **The enlarged form of a node after a coupon that is not local**: a word subdivision around a node of the enlarged
form, or a leaf. -/
theorem probeForm_comp_iff {a g : CExpr S} (hl : isLocal a = false) :
    ProbeForm isLocal isStripP isLeafP (.comp a g) ↔
      (∃ i₁ C i₂, g = .tensor i₁ (.tensor C i₂) ∧ isStripP (.comp a g) = true ∧
        ProbeForm isLocal isStripP isLeafP C) ∨
      ((∀ i₁ C i₂, g = .tensor i₁ (.tensor C i₂) → isStripP (.comp a g) = false) ∧ isLeafP (.comp a g) = true) := by
  rcases g with _ | _ | _ | _ | _ | _ | _ | _ | ⟨i₁, g₂⟩
  all_goals try (simp [ProbeForm, hl]; done)
  rcases g₂ with _ | _ | _ | _ | _ | _ | _ | _ | ⟨C, i₂⟩
  all_goals try (simp [ProbeForm, hl]; done)
  cases hs : isStripP (.comp a (.tensor i₁ (.tensor C i₂))) <;> simp [ProbeForm, hl, hs]

/-- **Every node of the enlarged form of the mapped tests is a mapped node of the enlarged form**, when the tests are
false at the empty reader layer (by induction on a bound of the size of the node). -/
theorem exists_probeForm_of_pushSig (hf : Function.Injective f) (h0 : isLocal (.select []) = false)
    (h0s : isStripP (.select []) = false) (h0l : isLeafP (.select []) = false) (N : ℕ) :
    ∀ c' : CExpr S', sizeOf c' < N → ProbeForm (pushSig f isLocal) (pushSig f isStripP) (pushSig f isLeafP) c' →
      ∃ c, CExpr.mapSig f c = c' ∧ ProbeForm isLocal isStripP isLeafP c := by
  induction N with
  | zero => intro c' hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N ih =>
    intro c' hN h
    have hleaf : pushSig f isLeafP c' = true → (∀ a g, c' ≠ .comp a g) → (∀ a g, c' ≠ .tensor a g) →
        ∃ c, CExpr.mapSig f c = c' ∧ ProbeForm isLocal isStripP isLeafP c := by
      intro hl hnc hnt
      obtain ⟨c, hc, hlc⟩ := exists_mapSig_of_pushSig f h0l hl
      refine ⟨c, hc, ?_⟩
      rcases c with _ | _ | _ | _ | _ | _ | _ | ⟨a, g⟩ | ⟨a, g⟩
      all_goals try exact hlc
      · exact absurd hc.symm (hnc _ _)
      · exact absurd hc.symm (hnt _ _)
    rcases c' with _ | _ | _ | _ | _ | _ | _ | ⟨a', g'⟩ | ⟨a', g'⟩
    all_goals try exact hleaf h (fun _ _ => by simp) (fun _ _ => by simp)
    · have hsa : sizeOf a' < N := by simp only [CExpr.comp.sizeOf_spec] at hN; omega
      have hsg : sizeOf g' < N := by simp only [CExpr.comp.sizeOf_spec] at hN; omega
      cases hl' : pushSig f isLocal a' with
      | true =>
          obtain ⟨a, rfl, ha⟩ := exists_mapSig_of_pushSig f h0 hl'
          obtain ⟨g, rfl, hg⟩ := ih g' hsg ((probeForm_comp_of_local _ _ _ hl').mp h)
          exact ⟨.comp a g, rfl, (probeForm_comp_of_local _ _ _ ha).mpr hg⟩
      | false =>
          rcases (probeForm_comp_iff _ _ _ hl').mp h with ⟨i₁', C', i₂', rfl, hs, hC⟩ | ⟨hns, hlf⟩
          · have hsC : sizeOf C' < N := by
              simp only [CExpr.comp.sizeOf_spec, CExpr.tensor.sizeOf_spec] at hN; omega
            obtain ⟨c, hcm, hsc⟩ := exists_mapSig_of_pushSig f h0s hs
            obtain ⟨a, g, rfl, rfl, hg⟩ := CExpr.mapSig_eq_comp f hcm
            obtain ⟨i₁, g₂, rfl, rfl, hg₂⟩ := CExpr.mapSig_eq_tensor f hg
            obtain ⟨C, i₂, rfl, rfl, rfl⟩ := CExpr.mapSig_eq_tensor f hg₂
            obtain ⟨C₁, hC₁, hpC⟩ := ih _ hsC hC
            obtain rfl := CExpr.mapSig_injective f hf hC₁
            have ha : isLocal a = false := (pushSig_mapSig f hf isLocal a).symm.trans hl'
            exact ⟨_, rfl, (probeForm_comp_iff _ _ _ ha).mpr (Or.inl ⟨i₁, C₁, i₂, rfl, hsc, hpC⟩)⟩
          · obtain ⟨c, hcm, hlc⟩ := exists_mapSig_of_pushSig f h0l hlf
            obtain ⟨a, g, rfl, rfl, rfl⟩ := CExpr.mapSig_eq_comp f hcm
            have ha : isLocal a = false := (pushSig_mapSig f hf isLocal a).symm.trans hl'
            refine ⟨_, rfl, (probeForm_comp_iff _ _ _ ha).mpr (Or.inr ⟨?_, hlc⟩)⟩
            rintro i₁ C i₂ rfl
            exact (pushSig_mapSig f hf isStripP (.comp a (.tensor i₁ (.tensor C i₂)))).symm.trans
              (hns _ _ _ rfl)
    · have hsa : sizeOf a' < N := by simp only [CExpr.tensor.sizeOf_spec] at hN; omega
      have hsg : sizeOf g' < N := by simp only [CExpr.tensor.sizeOf_spec] at hN; omega
      obtain ⟨a, rfl, ha⟩ := ih a' hsa h.1
      obtain ⟨g, rfl, hg⟩ := ih g' hsg h.2
      exact ⟨.tensor a g, rfl, ha, hg⟩

/-- **A node of the enlarged form maps to a node of the enlarged form of the mapped tests** (by induction on a bound
of the size of the node). -/
theorem probeForm_mapSig (hf : Function.Injective f) (N : ℕ) :
    ∀ c : CExpr S, sizeOf c < N → ProbeForm isLocal isStripP isLeafP c →
      ProbeForm (pushSig f isLocal) (pushSig f isStripP) (pushSig f isLeafP) (CExpr.mapSig f c) := by
  induction N with
  | zero => intro c hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N ih =>
    intro c hN h
    rcases c with _ | _ | _ | _ | _ | _ | _ | ⟨a, g⟩ | ⟨a, g⟩
    all_goals try exact (pushSig_mapSig f hf isLeafP _).trans h
    · have hsg : sizeOf g < N := by simp only [CExpr.comp.sizeOf_spec] at hN; omega
      cases hl : isLocal a with
      | true =>
          have hl' : pushSig f isLocal (CExpr.mapSig f a) = true := (pushSig_mapSig f hf isLocal a).trans hl
          exact (probeForm_comp_of_local _ _ _ hl').mpr (ih g hsg ((probeForm_comp_of_local _ _ _ hl).mp h))
      | false =>
          have hl' : pushSig f isLocal (CExpr.mapSig f a) = false := (pushSig_mapSig f hf isLocal a).trans hl
          refine (probeForm_comp_iff _ _ _ hl').mpr ?_
          rcases (probeForm_comp_iff _ _ _ hl).mp h with ⟨i₁, C, i₂, rfl, hs, hC⟩ | ⟨hns, hlf⟩
          · have hsC : sizeOf C < N := by
              simp only [CExpr.comp.sizeOf_spec, CExpr.tensor.sizeOf_spec] at hN; omega
            exact Or.inl ⟨_, _, _, rfl, (pushSig_mapSig f hf isStripP (.comp a (.tensor i₁ (.tensor C i₂)))).trans hs,
              ih C hsC hC⟩
          · refine Or.inr ⟨?_, (pushSig_mapSig f hf isLeafP (.comp a g)).trans hlf⟩
            intro i₁' C' i₂' hg
            obtain ⟨i₁, g₂, rfl, rfl, hg₂⟩ := CExpr.mapSig_eq_tensor f hg
            obtain ⟨C, i₂, rfl, rfl, rfl⟩ := CExpr.mapSig_eq_tensor f hg₂
            exact (pushSig_mapSig f hf isStripP (.comp a (.tensor i₁ (.tensor C i₂)))).trans (hns _ _ _ rfl)
    · have hsa : sizeOf a < N := by simp only [CExpr.tensor.sizeOf_spec] at hN; omega
      have hsg : sizeOf g < N := by simp only [CExpr.tensor.sizeOf_spec] at hN; omega
      exact ⟨ih a hsa h.1, ih g hsg h.2⟩

variable (isLocal isStripP) in
/-- The outer words at the word subdivisions after a local map are those of the node. -/
theorem probeWords_comp_of_local (ws : WordProgram) {a g : CExpr S} (hl : isLocal a = true) :
    ProbeWords ws isLocal isStripP (.comp a g) ↔ ProbeWords ws isLocal isStripP g := by
  rcases g with _ | _ | _ | _ | _ | _ | _ | _ | ⟨i₁, g₂⟩
  all_goals try (simp [ProbeWords, hl]; done)
  rcases g₂ with _ | _ | _ | _ | _ | _ | _ | _ | ⟨C, i₂⟩
  all_goals simp [ProbeWords, hl]

variable (isLocal isStripP) in
/-- **The outer words at the word subdivisions of a node after a coupon that is not local**: at a word subdivision,
its outer words and those of its child. -/
theorem probeWords_comp_iff (ws : WordProgram) {a g : CExpr S} (hl : isLocal a = false) :
    ProbeWords ws isLocal isStripP (.comp a g) ↔
      (∀ i₁ C i₂, g = .tensor i₁ (.tensor C i₂) → isStripP (.comp a g) = true →
        StripWords ws (.comp a g) ∧ ProbeWords ws isLocal isStripP C) ∧
      ((∀ i₁ C i₂, g = .tensor i₁ (.tensor C i₂) → isStripP (.comp a g) = false) → LeafTie ws (.comp a g)) := by
  rcases g with _ | _ | _ | _ | _ | _ | _ | _ | ⟨i₁, g₂⟩
  all_goals try (simp [ProbeWords, hl]; done)
  rcases g₂ with _ | _ | _ | _ | _ | _ | _ | _ | ⟨C, i₂⟩
  all_goals try (simp [ProbeWords, hl]; done)
  cases hs : isStripP (.comp a (.tensor i₁ (.tensor C i₂))) <;> simp [ProbeWords, hl, hs]

/-- **The outer words at the word subdivisions of a node are those of the mapped node at the mapped tests** (by
induction on a bound of the size of the node). -/
theorem probeWords_mapSig (hf : Function.Injective f) (ws : WordProgram) (N : ℕ) :
    ∀ c : CExpr S, sizeOf c < N → ProbeWords ws isLocal isStripP c →
      ProbeWords ws (pushSig f isLocal) (pushSig f isStripP) (CExpr.mapSig f c) := by
  induction N with
  | zero => intro c hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N ih =>
    intro c hN h
    rcases c with _ | _ | _ | _ | _ | _ | _ | ⟨a, g⟩ | ⟨a, g⟩
    all_goals try trivial
    · have hsg : sizeOf g < N := by simp only [CExpr.comp.sizeOf_spec] at hN; omega
      cases hl : isLocal a with
      | true =>
          have hl' : pushSig f isLocal (CExpr.mapSig f a) = true := (pushSig_mapSig f hf isLocal a).trans hl
          exact (probeWords_comp_of_local _ _ ws hl').mpr (ih g hsg ((probeWords_comp_of_local _ _ ws hl).mp h))
      | false =>
          have hl' : pushSig f isLocal (CExpr.mapSig f a) = false := (pushSig_mapSig f hf isLocal a).trans hl
          obtain ⟨hw₀, hlt₀⟩ := (probeWords_comp_iff _ _ ws hl).mp h
          refine (probeWords_comp_iff _ _ ws hl').mpr ⟨?_, ?_⟩
          swap
          · intro hns'
            refine (leafTie_mapSig_iff f ws (.comp a g)).mpr (hlt₀ ?_)
            rintro i₁ C i₂ rfl
            exact (pushSig_mapSig f hf isStripP (.comp a (.tensor i₁ (.tensor C i₂)))).symm.trans (hns' _ _ _ rfl)
          intro i₁' C' i₂' hg hs
          obtain ⟨i₁, g₂, rfl, rfl, hg₂⟩ := CExpr.mapSig_eq_tensor f hg
          obtain ⟨C, i₂, rfl, rfl, rfl⟩ := CExpr.mapSig_eq_tensor f hg₂
          have hsC : sizeOf C < N := by
            simp only [CExpr.comp.sizeOf_spec, CExpr.tensor.sizeOf_spec] at hN; omega
          obtain ⟨hw, hC⟩ := hw₀ i₁ C i₂ rfl
            ((pushSig_mapSig f hf isStripP (.comp a (.tensor i₁ (.tensor C i₂)))).symm.trans hs)
          exact ⟨(stripWords_mapSig_iff f ws (.comp a (.tensor i₁ (.tensor C i₂)))).mpr hw, ih C hsC hC⟩
    · have hsa : sizeOf a < N := by simp only [CExpr.tensor.sizeOf_spec] at hN; omega
      have hsg : sizeOf g < N := by simp only [CExpr.tensor.sizeOf_spec] at hN; omega
      exact ⟨ih a hsa h.1, ih g hsg h.2⟩

end Shapes

section Expansions

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {X : CompressedExpansion S} {X' : CompressedExpansion S'} {ws : WordProgram}

/-- **An expansion of a mapped node is the map of an expansion of the node**, at an expansion whose mapped nodes have
the mapped expansions. -/
theorem exists_expandVars_of_mapSig
    (hX : ∀ c, CExpr.expandVars X' ws (CExpr.mapSig f c) = (CExpr.expandVars X ws c).map (mapRes f hin hout))
    {c : CExpr S} {E' : Σ u v, OExpr S' u v} {ps : List ℕ}
    (h : CExpr.expandVars X' ws (CExpr.mapSig f c) = some (E', ps)) :
    ∃ E : Σ u v, OExpr S u v, CExpr.expandVars X ws c = some (E, ps) ∧
      E' = ⟨E.1, E.2.1, Expr.mapSig f hin hout E.2.2⟩ := by
  rw [hX] at h
  obtain ⟨⟨E, ps₀⟩, hr, hm⟩ := Option.map_eq_some_iff.mp h
  simp only [mapRes, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  exact ⟨E, hr, rfl⟩

/-- A mapped node has the arity of the node, at an expansion whose mapped nodes have the mapped expansions. -/
theorem arityC_mapSig_of
    (hX : ∀ c, CExpr.expandVars X' ws (CExpr.mapSig f c) = (CExpr.expandVars X ws c).map (mapRes f hin hout))
    (c : CExpr S) : arityC ws X' (CExpr.mapSig f c) = arityC ws X c := by
  unfold arityC
  rw [hX]
  cases CExpr.expandVars X ws c with
  | none => rfl
  | some r => exact Expr.arity_mapSig f hin hout r.1.2.2

/-- **A mapped node has the word coordinates of the node**, at an expansion whose mapped nodes have the mapped
expansions and word coordinates kept at the word nodes. -/
theorem wordCoords_mapSig_of
    (hX : ∀ c, CExpr.expandVars X' ws (CExpr.mapSig f c) = (CExpr.expandVars X ws c).map (mapRes f hin hout))
    {wp : CExpr S → List ℕ} {wp' : CExpr S' → List ℕ} (hwp : ∀ c, wp' (CExpr.mapSig f c) = wp c) :
    ∀ c : CExpr S, wordCoords ws X' wp' (CExpr.mapSig f c) = wordCoords ws X wp c
  | .comp a b => by
      show (wordCoords ws X' wp' (CExpr.mapSig f a)).map (· + 1) ++
          (wordCoords ws X' wp' (CExpr.mapSig f b)).map (· + (1 + arityC ws X' (CExpr.mapSig f a))) = _
      rw [wordCoords_mapSig_of hX hwp a, wordCoords_mapSig_of hX hwp b, arityC_mapSig_of f hin hout hX]
      rfl
  | .tensor a b => by
      show (wordCoords ws X' wp' (CExpr.mapSig f a)).map (· + 1) ++
          (wordCoords ws X' wp' (CExpr.mapSig f b)).map (· + (1 + arityC ws X' (CExpr.mapSig f a))) = _
      rw [wordCoords_mapSig_of hX hwp a, wordCoords_mapSig_of hX hwp b, arityC_mapSig_of f hin hout hX]
      rfl
  | .table l s t => hwp (.table l s t)
  | .identity w => hwp (.identity w)
  | .cup w => hwp (.cup w)
  | .cap w => hwp (.cap w)
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl

variable {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **A mapped labelling selects the labels of the labelling.** -/
theorem agrees_labelsMap_iff {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) (ps : List ℕ)
    (y : List (Fin d)) :
    Agrees code hr (Expr.mapSig f hin hout e) (Expr.labelsMap G readers f hin hout e ℓ) ps y ↔ Agrees code hr e ℓ ps y
    := by
  unfold Agrees
  rw [Expr.encode_mapSig code hr f hin hout e ℓ]

variable {L : ExactFieldPresentation} {R : RecordDatum L} {A : SelAlg R} {O : ℕ → A.Sel}
  {wp : CExpr S → List ℕ} {wp' : CExpr S' → List ℕ} {Q : CExpr S → A.Sel → Prop} {Q' : CExpr S' → A.Sel → Prop}

/-- **An oracle fits a mapped node exactly when it fits the node**, at word coordinates and conditions agreeing on the
mapped nodes. -/
theorem oracleFits_mapSig_iff (hwp : ∀ c, wp' (CExpr.mapSig f c) = wp c)
    (hQ : ∀ c σ, Q' (CExpr.mapSig f c) σ ↔ Q c σ) :
    ∀ (c : CExpr S) (off : ℕ), OracleFits wp' A O Q' (CExpr.mapSig f c) off ↔ OracleFits wp A O Q c off
  | .occ _, _ => Iff.rfl
  | .read _, _ => Iff.rfl
  | .select _, _ => Iff.rfl
  | .table l s t, _ => by
      show _ = (wp' (CExpr.mapSig f (.table l s t))).length ∧ Q' (CExpr.mapSig f (.table l s t)) _ ↔ _
      rw [hwp, hQ]; rfl
  | .identity q, _ => by
      show _ = (wp' (CExpr.mapSig f (.identity q))).length ∧ Q' (CExpr.mapSig f (.identity q)) _ ↔ _
      rw [hwp, hQ]; rfl
  | .cup q, _ => by
      show _ = (wp' (CExpr.mapSig f (.cup q))).length ∧ Q' (CExpr.mapSig f (.cup q)) _ ↔ _
      rw [hwp, hQ]; rfl
  | .cap q, _ => by
      show _ = (wp' (CExpr.mapSig f (.cap q))).length ∧ Q' (CExpr.mapSig f (.cap q)) _ ↔ _
      rw [hwp, hQ]; rfl
  | .comp a b, off => by
      simp only [CExpr.mapSig, OracleFits, nWord_mapSig]
      exact and_congr (oracleFits_mapSig_iff hwp hQ a off) (oracleFits_mapSig_iff hwp hQ b _)
  | .tensor a b, off => by
      simp only [CExpr.mapSig, OracleFits, nWord_mapSig]
      exact and_congr (oracleFits_mapSig_iff hwp hQ a off) (oracleFits_mapSig_iff hwp hQ b _)

end Expansions

section Mirrors

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (hd : ∀ a, lo (dualLetter a) = R.withMirrors.dual (lo a))
  (rail : Letter → Bool) (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo)))

include hdual in
/-- **The expansion of the datum at a table, carried into the datum with mirrors, is the expansion of the datum with
mirrors at the table read there**: the entries are read along the embedding, and so are the read cups and the caps of
the words. -/
theorem mapSig_datumExpansionAt :
    CompressedExpansion.mapSig R.embedIdx R.input_embedIdx R.output_embedIdx (datumExpansionAt lo hdual rail table) =
      datumExpansionAt (R := R.withMirrors) lo hd rail (mirrorTable lo table) := by
  unfold CompressedExpansion.mapSig datumExpansionAt
  congr 1
  · funext w
    exact congrArg some (toMirrors_readCup lo hdual hd w)
  · funext w
    exact congrArg some (toMirrors_wordCapAt lo hdual hd rail w)

include hdual in
/-- **The expansion of a mapped node over the datum with mirrors at the table read there is the mapped expansion of the
node** (Lemma 14.34), with the same coordinates of the variables. -/
theorem expandVars_mirrorTable_mapSig (ws : WordProgram) (c : CExpr R.signature) :
    CExpr.expandVars (datumExpansionAt (R := R.withMirrors) lo hd rail (mirrorTable lo table)) ws
        (CExpr.mapSig R.embedIdx c) =
      (CExpr.expandVars (datumExpansionAt lo hdual rail table) ws c).map
        (mapRes R.embedIdx R.input_embedIdx R.output_embedIdx) := by
  rw [← mapSig_datumExpansionAt lo hdual hd rail table]
  exact CExpr.expandVars_mapSig R.embedIdx R.input_embedIdx R.output_embedIdx _ ws c

end Mirrors

/-! ## The values at the lifts in typed coordinates along a map of coupon types -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K)
  (hmat : ∀ k, HEq (mat' (f k)) (mat k)) (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

include hmat in
/-- **The value at the lifts in typed coordinates of a mapped node is that of the node** at corresponding labellings,
when the matrix of every image coupon is that of the coupon. -/
theorem typedVal_mapSig (lin ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (h : R.Perms) (s : H) :
    T.typedVal laws mat' A readers hreaders lin ρ (Expr.mapSig f hin hout e)
        (Expr.labelsMap R.Perms readers f hin hout e ℓ) h s =
      T.typedVal laws mat A readers hreaders lin ρ e ℓ h s := by
  unfold typedVal
  rw [T.unitL_mapSig laws A hreaders f hin hout mat mat' hmat ρ e ℓ]

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

end LiftedLetters

/-! ## The hypotheses of the probe evaluator at the lifts along a map -/

section Hyps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S S' : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {f : Fin S.coupons → Fin S'.coupons} {hin : ∀ k, S'.input (f k) = S.input k}
  {hout : ∀ k, S'.output (f k) = S.output k}
  {outP : CExpr S → H} {o : CExpr S' → H} {ws : WordProgram} {wp : CExpr S → List ℕ} {wp' : CExpr S' → List ℕ}
  {A A' : SelAlg R} {lift : Fin n → H}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : LiftSelAlg n readers R.Perms H mv} {P : ProbeTables M hsize Λ val}
  {isLocal isStripP isLeafP : CExpr S → Bool}
  {LH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
  {SH : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
    (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
  {X : CompressedExpansion S} {X' : CompressedExpansion S'} {O : ℕ → A.Sel} {O' : ℕ → A'.Sel}
  {Q : CExpr S → A.Sel → Prop} {Q' : CExpr S' → A'.Sel → Prop} {K : ℕ}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {Cons' : H → ∀ {u v : List (Fin n)} (e : Expr S' u v), Expr.Labels R.Perms readers e → Prop}
  {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {outSelL' : H → ∀ {u v : List (Fin n)} (e : Expr S' u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {ty : List (Fin n) → H → List (Fin R.letters)} {tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R}
  {prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {prowL' : H → ∀ {u v : List (Fin n)} (e : Expr S' u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat}
  {lmatL' : H → ∀ {u v : List (Fin n)} (e : Expr S' u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat}

/-- **The hypotheses of the probe evaluator at the lifts along an injective map of coupon signatures** (Lemma 14.37):
with the tests and the handles read at the mapped expressions (`pushSig`), the tests false at the empty reader layer,
the output permutations, the word coordinates, the expansions, the fitting and the turns of the oracles, the consistent
labellings, the output selected words, the probe rows and the local matrices at the lifts kept on the mapped nodes and
labellings, the hypotheses at the lifts at the mapped expressions hold when they hold at the expressions: every node met
by a field is accepted by a mapped test or is a word node, hence a mapped node. -/
theorem ProbeHypsL.mapSigWith
    (HP : ProbeHypsL code hr hrL outP ws wp A lift AL P isLocal isStripP isLeafP LH SH PH X O Q K Cons outSelL ty
      tySel prowL lmatL)
    (hf : Function.Injective f) (h0 : isLocal (.select []) = false) (h0s : isStripP (.select []) = false)
    (h0l : isLeafP (.select []) = false) (ho : ∀ c, o (CExpr.mapSig f c) = outP c)
    (hwp : ∀ c, wp' (CExpr.mapSig f c) = wp c)
    (hX : ∀ c, CExpr.expandVars X' ws (CExpr.mapSig f c) = (CExpr.expandVars X ws c).map (mapRes f hin hout))
    (hfit : ∀ c off, OracleFits wp' A' O' Q' (CExpr.mapSig f c) off ↔ OracleFits wp A O Q c off)
    (hturn : ∀ c off, OracleFits wp A O Q c off →
      oracleTurns hr A' O' (CExpr.mapSig f c) off = oracleTurns hr A O c off)
    (hcons : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      Cons' ρ (Expr.mapSig f hin hout e) (Expr.labelsMap R.Perms readers f hin hout e ℓ) ↔ Cons ρ e ℓ)
    (houtSel : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) tu,
      outSelL' ρ (Expr.mapSig f hin hout e) (Expr.labelsMap R.Perms readers f hin hout e ℓ) tu = outSelL ρ e ℓ tu)
    (hprow : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms)
      (s : H) (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = v) (c : Fin M.blocks),
      prowL' ρ (Expr.mapSig f hin hout e) (Expr.labelsMap R.Perms readers f hin hout e ℓ) h s tv ev c =
        prowL ρ e ℓ h s tv ev c)
    (hlmat : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms)
      (s : H), lmatL' ρ (Expr.mapSig f hin hout e) (Expr.labelsMap R.Perms readers f hin hout e ℓ) h s =
        lmatL ρ e ℓ h s) :
    ProbeHypsL code hr hrL o ws wp' A' lift AL P (pushSig f isLocal) (pushSig f isStripP) (pushSig f isLeafP)
      (pushSig f LH)
      (fun a b c e => pushSig f (fun a₀ => pushSig f (fun b₀ => pushSig f (fun c₀ => pushSig f
        (fun e₀ => SH a₀ b₀ c₀ e₀) e) c) b) a)
      (pushSig f PH) X' O' Q' K Cons' outSelL' ty tySel prowL' lmatL' where
  wordBound := by
    intro c' hw E' ps hE p hp
    obtain ⟨c, rfl, hwc⟩ := exists_mapSig_of_isWordNode f hw
    obtain ⟨E, hE₀, rfl⟩ := exists_expandVars_of_mapSig f hin hout hX hE
    rw [hwp] at hp
    show p < Expr.arity (Expr.mapSig f hin hout E.2.2)
    rw [Expr.arity_mapSig]
    exact HP.wordBound c hwc hE₀ p hp
  localOut := by
    intro c' hl E' ps hE
    obtain ⟨c, rfl, hlc⟩ := exists_mapSig_of_pushSig f h0 hl
    obtain ⟨E, hE₀, rfl⟩ := exists_expandVars_of_mapSig f hin hout hX hE
    exact HP.localOut c hlc hE₀
  localRep := by
    intro c' hl E' ps hE ρ ℓ' y off hc hy hft hτ h s
    obtain ⟨c, rfl, hlc⟩ := exists_mapSig_of_pushSig f h0 hl
    obtain ⟨E, hE₀, rfl⟩ := exists_expandVars_of_mapSig f hin hout hX hE
    obtain ⟨ℓ, rfl⟩ := Expr.exists_labelsMap f hin hout E.2.2 ℓ'
    have hfs := (hfit c off).mp hft
    rw [wordCoords_mapSig_of f hin hout hX hwp, hturn c off hfs] at hτ
    have key := HP.localRep c hlc hE₀ ρ ℓ y off ((hcons ρ E.2.2 ℓ).mp hc)
      ((agrees_labelsMap_iff f hin hout code hrL E.2.2 ℓ ps y).mp hy) hfs
      ((agrees_labelsMap_iff f hin hout code hrL E.2.2 ℓ _ _).mp hτ) h s
    rw [← hlmat ρ E.2.2 ℓ h s, ← pushSig_mapSig f hf LH c] at key
    exact key
  leafRep := by
    intro c' hpl hlf htie E' ps hE ρ ℓ' y off hc hy hft hτ h s sv svw hsv ev hl col
    obtain ⟨c, rfl, hlc⟩ := exists_mapSig_of_pushSig f h0l hlf
    replace htie := (leafTie_mapSig_iff f ws c).mp htie
    obtain ⟨E, hE₀, rfl⟩ := exists_expandVars_of_mapSig f hin hout hX hE
    obtain ⟨ℓ, rfl⟩ := Expr.exists_labelsMap f hin hout E.2.2 ℓ'
    have hfs := (hfit c off).mp hft
    rw [wordCoords_mapSig_of f hin hout hX hwp, hturn c off hfs] at hτ
    have key := HP.leafRep c (probeLeaf_of_mapSig f hf hpl) hlc htie hE₀ ρ ℓ y off ((hcons ρ E.2.2 ℓ).mp hc)
      ((agrees_labelsMap_iff f hin hout code hrL E.2.2 ℓ ps y).mp hy) hfs
      ((agrees_labelsMap_iff f hin hout code hrL E.2.2 ℓ _ _).mp hτ) h s sv svw hsv ev hl col
    rw [← hprow ρ E.2.2 ℓ h s svw ev col, ← pushSig_mapSig f hf PH c] at key
    exact key
  stripRep := by
    intro f' i₁' C' i₂' hl hs hsw E' ps hE hK ρ ℓ' y off hc hy hft hτ h s sv svw hsv ev hlines su hsu hsvw col xC
      hxC
    obtain ⟨c, hcm, hsc⟩ := exists_mapSig_of_pushSig f h0s hs
    obtain ⟨a, g, rfl, rfl, hg⟩ := CExpr.mapSig_eq_comp f hcm
    obtain ⟨i₁, g₂, rfl, rfl, hg₂⟩ := CExpr.mapSig_eq_tensor f hg
    obtain ⟨C, i₂, rfl, rfl, rfl⟩ := CExpr.mapSig_eq_tensor f hg₂
    have hla : isLocal a = false := (pushSig_mapSig f hf isLocal a).symm.trans hl
    replace hE : CExpr.expandVars X' ws (CExpr.mapSig f (.comp a (.tensor i₁ (.tensor C i₂)))) = some (E', ps) := hE
    replace hft : OracleFits wp' A' O' Q' (CExpr.mapSig f (.comp a (.tensor i₁ (.tensor C i₂)))) off := hft
    replace hτ : Agrees code hrL E'.2.2 ℓ' (wordCoords ws X' wp' (CExpr.mapSig f (.comp a (.tensor i₁ (.tensor C i₂)))))
      (oracleTurns hr A' O' (CExpr.mapSig f (.comp a (.tensor i₁ (.tensor C i₂)))) off) := hτ
    have hsw' := (stripWords_mapSig_iff f ws (.comp a (.tensor i₁ (.tensor C i₂)))).mp hsw
    obtain ⟨E, hE₀, rfl⟩ := exists_expandVars_of_mapSig f hin hout hX hE
    obtain ⟨ℓ, rfl⟩ := Expr.exists_labelsMap f hin hout E.2.2 ℓ'
    have hfs := (hfit _ off).mp hft
    rw [wordCoords_mapSig_of f hin hout hX hwp, hturn _ off hfs] at hτ
    simp only [ho, nVars_mapSig, nWord_mapSig, outLenC_mapSig f hout] at hxC
    suffices key : P.Represents (SH a i₁ C i₂ y off ρ h s sv col xC) (prowL ρ E.2.2 ℓ h s svw ev col) by
      rw [← hprow ρ E.2.2 ℓ h s svw ev col, ← pushSig_mapSig_four f hf SH a i₁ C i₂] at key
      exact key
    refine HP.stripRep a i₁ C i₂ hla hsc hsw' hE₀ hK ρ ℓ y off ((hcons ρ E.2.2 ℓ).mp hc)
      ((agrees_labelsMap_iff f hin hout code hrL E.2.2 ℓ ps y).mp hy) hfs
      ((agrees_labelsMap_iff f hin hout code hrL E.2.2 ℓ _ _).mp hτ) h s sv svw hsv ev hlines su hsu
      (hsvw.trans (houtSel ρ E.2.2 ℓ _)) col xC ?_
    intro EC psC hEC hKC ℓC hcC hyC hfC hτC svC hsvC evC hlC suC hsuC hsvC' c₁
    have hEC' : CExpr.expandVars X' ws (CExpr.mapSig f C) =
        some ((⟨EC.1, EC.2.1, Expr.mapSig f hin hout EC.2.2⟩ : Σ u v, OExpr S' u v), psC) := by
      rw [hX, hEC]
      rfl
    have key := hxC hEC' hKC (Expr.labelsMap R.Perms readers f hin hout EC.2.2 ℓC) ((hcons _ EC.2.2 ℓC).mpr hcC)
      ((agrees_labelsMap_iff f hin hout code hrL EC.2.2 ℓC _ _).mpr hyC) ((hfit C _).mpr hfC)
      (by
        rw [wordCoords_mapSig_of f hin hout hX hwp, hturn C _ hfC]
        exact (agrees_labelsMap_iff f hin hout code hrL EC.2.2 ℓC _ _).mpr hτC)
      svC hsvC evC hlC suC hsuC (hsvC'.trans (houtSel _ EC.2.2 ℓC _).symm) c₁
    rw [hprow] at key
    exact key
  bank := by
    intro c' hpf E' ps hE hK ρ ℓ' hc h s svw ev hl col
    obtain ⟨c, rfl, hpc⟩ := exists_probeForm_of_pushSig f hf h0 h0s h0l _ c' (Nat.lt_succ_self _) hpf
    obtain ⟨E, hE₀, rfl⟩ := exists_expandVars_of_mapSig f hin hout hX hE
    obtain ⟨ℓ, rfl⟩ := Expr.exists_labelsMap f hin hout E.2.2 ℓ'
    have key := HP.bank c hpc hE₀ hK ρ ℓ ((hcons ρ E.2.2 ℓ).mp hc) h s svw ev hl col
    rw [← hprow ρ E.2.2 ℓ h s svw ev col] at key
    exact key

end Hyps

end SymPlGH.Evaluation.Odd.Record
