module

public import SymPlGH.Even.Direct.Cut.CutGraph
public import SymPlGH.Even.Direct.Elim.ElimFrameTyping
public import SymPlGH.Even.Direct.Compile.CompileRotate

/-!
# The lifts of the ports along the tracking elimination

Lemma 14.23 (the position of a strand at a piece is its start variable carried along the strand,
moved by `h_c` across a branch of the reference with the list `h`; the prefixes of the two ports at the cap of a
ribbon), at the typed datum (Lemmas 13.25 and 14.24).

Read a node of the tracking elimination at a right lift `ρ`: its port `k` at the left lift of the rest of its row,
times the prefix of the port read at the twists of the occurrences of the node at `ρ` (`ktPortLift`). A rotation
by a port `p`, read at the right lift before it multiplied by the permutation of the word of `p`, keeps the lifts of
the ports: it moves the prefix of `p` by the inverse of the top label, the twist of the node (`ktInv_rot`,
`ktInv_rotK`). A tensor product reading its first factor at the left lift of the row of the second keeps them
(`ktInv_tensor`), and so does a cap for the other ports (`ktInv_cap`). So, given lifts `Λ₀` of the ports, a node all
of whose ports have the lifts `Λ₀` keeps this, and every cap of a ribbon it records relates the lifts of its two ports
through their prefixes (`CapRel`: `Λ₀ q₀ P₀⁻¹ = σ(V_{q₀})⁻¹ Λ₀ q₁ P₁⁻¹`), the tensor product of the nodes at the end
included (`ktInv_close`). Across the ribbon, the lift at a position of the port `q` moved by the inverse of the join
weight `P_{q̄}⁻¹ P_q` gives the letter there the sort that the lift at the mirrored position of the other port `q̄`
gives the dual letter (`ribbon_sort`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section PortLifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)

variable (R₀) in
/-- An instrumented node carrying an expression only. -/
def exprNodeW (c : CExpr R₀.signature) : NodeW R₀ := (c, [], [], [])

variable (R₀) in
/-- **An expression of a node is its twist and outputs its row** (Lemma 14.24). -/
def KtExprOK (row : List (ℕ × Bool)) (c : CExpr R₀.signature) : Prop :=
  TwistOK T X ws addr row (exprNodeW R₀ c) ∧ OutOK X ws addr row (exprNodeW R₀ c)

/-- **The lift of the port `k` of a tracked node read at the right lift `ρ`**: the left lift of the rest of its row,
times its prefix read at the twists of the occurrences of the node at `ρ`. -/
def ktPortLift (ρ : H) (z : List (ℕ × Bool) × NodeKt R₀) (k : ℕ) : H :=
  rowPortLift T X ws addr z.1 ρ k * (z.2.2.1.getD k .one).eval (leafTwAt T X ws z.2.1 ρ) fun _ => 1

/-- **The cap of a ribbon relates the lifts of its two ports** through their prefixes read at the leaves `ℓ`:
`Λ₀ q₀ P₀⁻¹ = σ(V_{q₀})⁻¹ Λ₀ q₁ P₁⁻¹`, `V_{q₀}` the word of the first port. -/
def CapRel (Λ₀ : ℕ × Bool → H) (ℓ : ℕ → H) : KeyOrigin → Prop
  | .ribCap q₀ P₀ q₁ P₁ => Λ₀ q₀ * (P₀.eval ℓ fun _ => 1)⁻¹ =
      (wordPerm T.σ (portWordLetters X ws addr q₀))⁻¹ * (Λ₀ q₁ * (P₁.eval ℓ fun _ => 1)⁻¹)
  | _ => True

/-- The prefixes of a cap of a ribbon read only the variables below `n`. -/
def KeyVars (n : ℕ) : KeyOrigin → Prop
  | .ribCap _ P₀ _ P₁ => P₀.VarsBelow n ∧ P₁.VarsBelow n
  | _ => True

/-- **A tracked node whose ports have the lifts `Λ₀`** at the right lift `ρ`: its expression is its twist and
outputs its row, it has a prefix at every port, its prefixes and the prefixes of its caps read only its variables,
the lift of every port is `Λ₀` of the port, and every cap of a ribbon it records relates the lifts of its two ports. -/
structure KtInv (Λ₀ : ℕ × Bool → H) (ρ : H) (z : List (ℕ × Bool) × NodeKt R₀) : Prop where
  ok : KtExprOK R₀ T X ws addr z.1 z.2.1
  len : z.2.2.1.length = z.1.length
  vars : ∀ m ∈ z.2.2.1, m.VarsBelow (CExpr.varKinds z.2.1).length
  kvars : ∀ t ∈ z.2.2.2.1, KeyVars (CExpr.varKinds z.2.1).length t.2
  port : ∀ k < z.1.length, Λ₀ (z.1.getD k (0, false)) = ktPortLift T X ws addr ρ z k
  caps : ∀ t ∈ z.2.2.2.1, CapRel T X ws addr Λ₀ (leafTwAt T X ws z.2.1 ρ) t.2

variable {T X ws addr}

/-- Key variable bounds hold for every larger bound. -/
theorem keyVars_mono {m n : ℕ} (h : m ≤ n) : ∀ o : KeyOrigin, KeyVars m o → KeyVars n o
  | .word _ _, _ => trivial
  | .rotCup _ _, _ => trivial
  | .rotCap _ _, _ => trivial
  | .ribCap _ _ _ _, hv => ⟨AccTerm.VarsBelow.mono h _ hv.1, AccTerm.VarsBelow.mono h _ hv.2⟩

/-- Shifting a key origin by `k` raises its variable bound by `k`. -/
theorem keyVars_shift (k n : ℕ) : ∀ o : KeyOrigin, KeyVars n o → KeyVars (k + n) (o.shift k)
  | .word _ _, _ => trivial
  | .rotCup _ _, _ => trivial
  | .rotCap _ _, _ => trivial
  | .ribCap _ _ _ _, hv => ⟨AccTerm.varsBelow_shift k n _ hv.1, AccTerm.varsBelow_shift k n _ hv.2⟩

/-- A cap relation reads only the leaves below the bound of its prefixes. -/
theorem capRel_congr {Λ₀ : ℕ × Bool → H} {n : ℕ} {ℓ ℓ' : ℕ → H} (hl : ∀ j < n, ℓ j = ℓ' j) :
    ∀ o : KeyOrigin, KeyVars n o → (CapRel T X ws addr Λ₀ ℓ o ↔ CapRel T X ws addr Λ₀ ℓ' o)
  | .word _ _, _ => Iff.rfl
  | .rotCup _ _, _ => Iff.rfl
  | .rotCap _ _, _ => Iff.rfl
  | .ribCap _ _ _ _, hv => by
      simp only [CapRel]
      rw [AccTerm.eval_congr_leaves hl _ _ hv.1, AccTerm.eval_congr_leaves hl _ _ hv.2]

/-- A shifted cap relation is the cap relation at the shifted leaves. -/
theorem capRel_shift {Λ₀ : ℕ × Bool → H} (ℓ : ℕ → H) (k : ℕ) :
    ∀ o : KeyOrigin, CapRel T X ws addr Λ₀ ℓ (o.shift k) ↔ CapRel T X ws addr Λ₀ (fun i => ℓ (i + k)) o
  | .word _ _ => Iff.rfl
  | .rotCup _ _ => Iff.rfl
  | .rotCap _ _ => Iff.rfl
  | .ribCap _ _ _ _ => by
      simp only [CapRel, KeyOrigin.shift]
      rw [AccTerm.eval_shift, AccTerm.eval_shift]

/-- An entry with unit default of members with bounded variables has bounded variables. -/
theorem varsBelow_getD {n : ℕ} {ms : List AccTerm} (h : ∀ m ∈ ms, m.VarsBelow n) (k : ℕ) :
    (ms.getD k .one).VarsBelow n := by
  by_cases hk : k < ms.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact h _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]
    trivial

/-! ## Rotations -/

/-- **A rotation keeps the lifts of the ports** (Lemma 14.24), read at the right lift before it multiplied by the
permutation of the word of the moved port: the inverse of the top label, the twist of the node, carries the lift of
the moved port from the first place of the row to the last. -/
theorem ktInv_rot {e0 : ℕ} (empty : ws.word e0 = []) {Λ₀ : ℕ × Bool → H} (q : ℕ × Bool) (row : List (ℕ × Bool))
    (x : NodeKt R₀) (ρ : H)
    (h : KtInv T X ws addr Λ₀ (leftLift T.σ (portWordLetters X ws addr q) ρ) (q :: row, x)) :
    KtInv T X ws addr Λ₀ ρ (row ++ [q], rotNodeKt e0 addr q row x) := by
  obtain ⟨⟨htw, -⟩, hlen, hvars, hkv, hport, hcaps⟩ := h
  have hleaf : leafTwAt T X ws (rotNode e0 addr q row x.1) ρ =
      leafTwAt T X ws x.1 (leftLift T.σ (portWordLetters X ws addr q) ρ) := leafTwAt_rotNode q row x.1 ρ
  have hvk : (CExpr.varKinds (rotNode e0 addr q row x.1)).length = (CExpr.varKinds x.1).length := by
    rw [varKinds_rotNode]
  obtain ⟨ms, mss, hx, hmss⟩ : ∃ ms mss, x.2.1 = ms :: mss ∧ mss.length = row.length := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hlen; simp at hlen
    | cons ms mss => rw [h'] at hlen; exact ⟨ms, mss, rfl, by simpa using hlen⟩
  have hpre : (rotNodeKt e0 addr q row x).2.1 = mss ++ [AccTerm.mul (.inv (rootTerm x.1 0)) ms] := by
    simp only [rotNodeKt, hx, List.tail_cons, List.headD_cons]
  refine ⟨⟨twistOK_rotNodeW (T := T) (X := X) (ws := ws) (addr := addr) (segs := fun _ => []) (e0 := e0) htw,
    outOK_rot (segs := fun _ => []) (x := exprNodeW R₀ x.1) empty⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpre]
    simp [hmss]
  · intro m hm
    show m.VarsBelow (CExpr.varKinds (rotNode e0 addr q row x.1)).length
    rw [hvk]
    rw [hpre] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hvars m (by rw [hx]; exact List.mem_cons_of_mem _ hm)
    · rw [List.mem_singleton.mp hm]
      have hr := AccTerm.varsBelow_rootTerm x.1 0
      rw [Nat.zero_add] at hr
      exact ⟨hr, hvars ms (by rw [hx]; exact List.mem_cons_self)⟩
  · intro t ht
    show KeyVars (CExpr.varKinds (rotNode e0 addr q row x.1)).length t.2
    rw [hvk]
    simp only [rotNodeKt, List.mem_append, List.mem_singleton, List.mem_map] at ht
    rcases ht with (rfl | ⟨s, hs, rfl⟩) | rfl
    · trivial
    · exact hkv s hs
    · trivial
  · intro k hk
    have hk' : k < row.length + 1 := by simpa using hk
    unfold ktPortLift
    show Λ₀ ((row ++ [q]).getD k (0, false)) = rowPortLift T X ws addr (row ++ [q]) ρ k *
      (((rotNodeKt e0 addr q row x).2.1).getD k .one).eval (leafTwAt T X ws (rotNode e0 addr q row x.1) ρ)
        fun _ => 1
    rw [hpre, hleaf]
    rcases Nat.lt_or_ge k row.length with hkr | hkr
    · rw [getD_rot_old hkr, portLift_rot_old T X ws addr q row ρ hkr,
        List.getD_append _ _ _ _ (by omega), hport (k + 1) (by simp; omega)]
      unfold ktPortLift
      simp only [hx, List.getD_cons_succ]
    · have hke : k = row.length := by omega
      subst hke
      have h0 := hport 0 (by simp)
      dsimp only at h0
      rw [List.getD_cons_zero] at h0
      rw [getD_rot_new, portLift_rot_new, List.getD_append_right _ _ _ _ (by omega), hmss, Nat.sub_self,
        List.getD_cons_zero, h0]
      unfold ktPortLift
      have ht0 := htw (leftLift T.σ (portWordLetters X ws addr q) ρ)
        (leafTwAt T X ws x.1 (leftLift T.σ (portWordLetters X ws addr q) ρ)) (fun _ => 1) (leafAt_leafTwAt x.1 _)
      simp only [exprNodeW] at ht0
      dsimp only at ht0 ⊢
      simp only [AccTerm.eval, ht0, portLift_zero, hx, List.getD_cons_zero]
      group
  · intro t ht
    show CapRel T X ws addr Λ₀ (leafTwAt T X ws (rotNode e0 addr q row x.1) ρ) t.2
    rw [hleaf]
    simp only [rotNodeKt, List.mem_append, List.mem_singleton, List.mem_map] at ht
    rcases ht with (rfl | ⟨s, hs, rfl⟩) | rfl
    · trivial
    · exact hcaps s hs
    · trivial

/-! ## Tensor products -/

/-- **A tensor product keeps the lifts of the ports** (Lemma 14.24): its first factor read at the left lift of the
row of the second, its second factor at the right lift; the prefixes of the second factor are shifted past the
variables of the first. -/
theorem ktInv_tensor {Λ₀ : ℕ × Bool → H} {x y : List (ℕ × Bool) × NodeKt R₀} {ρ : H}
    (hx : KtInv T X ws addr Λ₀ (leftLift T.σ (rowWordLetters X ws addr y.1) ρ) x)
    (hy : KtInv T X ws addr Λ₀ ρ y) :
    KtInv T X ws addr Λ₀ ρ (x.1 ++ y.1, tensorKt x.2 y.2) := by
  set n := (CExpr.varKinds x.2.1).length with hn
  have hout : outLettersC X ws y.2.1 = rowWordLetters X ws addr y.1 := hy.ok.2
  have hL : ∀ j < n, leafTwAt T X ws (.tensor x.2.1 y.2.1) ρ j =
      leafTwAt T X ws x.2.1 (leftLift T.σ (rowWordLetters X ws addr y.1) ρ) j := by
    intro j hj
    simp only [leafTwAt, CExpr.occLifts]
    rw [List.getD_append _ _ _ _ (by rw [CExpr.length_occLifts]; omega), ← hout]
    rfl
  have hR : (fun j => leafTwAt T X ws (.tensor x.2.1 y.2.1) ρ (j + n)) = leafTwAt T X ws y.2.1 ρ := by
    funext j
    have hlf := CExpr.length_occLifts (outPC T X ws) ((outPC T X ws y.2.1)⁻¹ * ρ) x.2.1
    simp only [leafTwAt, CExpr.occLifts]
    rw [hn, ← hlf, Nat.add_comm, getD_append_length_add]
  have hvk : (CExpr.varKinds (CExpr.tensor x.2.1 y.2.1)).length = n + (CExpr.varKinds y.2.1).length := by
    simp [CExpr.varKinds, hn]
  have hlx := hx.len
  refine ⟨⟨twistOK_tensorW hy.ok.2 hx.ok.1 hy.ok.1, outOK_tensor hx.ok.2 hy.ok.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tensorKt, hx.len, hy.len]
  · intro m hm
    show m.VarsBelow (CExpr.varKinds (CExpr.tensor x.2.1 y.2.1)).length
    rw [hvk]
    simp only [tensorKt, List.mem_append, List.mem_map] at hm
    rcases hm with hm | ⟨a, ha, rfl⟩
    · exact AccTerm.VarsBelow.mono (by omega) _ (hx.vars m hm)
    · exact AccTerm.varsBelow_shift n _ a (hy.vars a ha)
  · intro t ht
    show KeyVars (CExpr.varKinds (CExpr.tensor x.2.1 y.2.1)).length t.2
    rw [hvk]
    simp only [tensorKt, List.mem_append, List.mem_map] at ht
    rcases ht with ht | ⟨s, hs, rfl⟩
    · exact keyVars_mono (by omega) _ (hx.kvars t ht)
    · exact keyVars_shift n _ s.2 (hy.kvars s hs)
  · intro k hk
    unfold ktPortLift
    show Λ₀ ((x.1 ++ y.1).getD k (0, false)) = rowPortLift T X ws addr (x.1 ++ y.1) ρ k *
      ((x.2.2.1 ++ y.2.2.1.map (AccTerm.shift n)).getD k .one).eval
        (leafTwAt T X ws (.tensor x.2.1 y.2.1) ρ) fun _ => 1
    rcases Nat.lt_or_ge k x.1.length with hkx | hkx
    · rw [getD_append_left_row hkx, portLift_tensor_left T X ws addr _ _ ρ hkx,
        List.getD_append _ _ _ _ (by omega),
        AccTerm.eval_congr_leaves hL _ _ (varsBelow_getD hx.vars k), hx.port k hkx]
      rfl
    · obtain ⟨k', rfl⟩ : ∃ k', k = x.1.length + k' := ⟨k - x.1.length, by omega⟩
      have hk' : k' < y.1.length := by simp at hk; omega
      rw [getD_append_right_row, portLift_tensor_right, ← hlx, getD_append_length_add,
        show (AccTerm.one : AccTerm) = AccTerm.shift n .one from rfl, List.getD_map, AccTerm.eval_shift, hR,
        hy.port k' hk']
      rfl
  · intro t ht
    show CapRel T X ws addr Λ₀ (leafTwAt T X ws (.tensor x.2.1 y.2.1) ρ) t.2
    simp only [tensorKt, List.mem_append, List.mem_map] at ht
    rcases ht with ht | ⟨s, hs, rfl⟩
    · exact (capRel_congr hL t.2 (hx.kvars t ht)).mpr (hx.caps t ht)
    · show CapRel T X ws addr Λ₀ _ (s.2.shift n)
      rw [capRel_shift, hR]
      exact hy.caps s hs

/-! ## Caps -/

/-- **The two ends of a ribbon have inverse permutations**, under the mate law. -/
theorem wordPerm_portWord_flip (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (q : ℕ × Bool) :
    wordPerm T.σ (portWordLetters X ws addr (q.1, !q.2)) = (wordPerm T.σ (portWordLetters X ws addr q))⁻¹ := by
  simp only [portWordLetters]
  rw [show portAt addr (q.1, !q.2) = ((portAt addr q).1, !(portAt addr q).2) from rfl, portWordAt_flip]
  exact wordPerm_dualWord hmate _

/-- **The top label of a cap of the first two ports of a node is its twist**, the two ports the ends of a
ribbon. -/
theorem twistOK_capNode_flip (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    {e0 : ℕ} {p' : ℕ × Bool} {row : List (ℕ × Bool)} {c : CExpr R₀.signature}
    (htw : TwistOK T X ws addr ((p'.1, !p'.2) :: p' :: row) (exprNodeW R₀ c)) :
    TwistOK T X ws addr row (exprNodeW R₀ (capNode e0 addr p' row c)) := by
  intro ρ leaf fr hleaf
  have hleaf0 : LeafAt T X ws c ρ leaf := by
    intro j hj
    have := hleaf j (by show j < (CExpr.varKinds (capNode e0 addr p' row c)).length; rwa [varKinds_capNode])
    rwa [show (exprNodeW R₀ (capNode e0 addr p' row c)).1 = capNode e0 addr p' row c from rfl,
      occLifts_capNode] at this
  show (rootTerm (capNode e0 addr p' row c) 0).eval leaf fr = _
  simp only [capNode, rootTerm, AccTerm.eval, eval_rootTerm_idRow, mul_one, one_mul]
  have e := htw ρ leaf fr hleaf0
  simp only [exprNodeW] at e
  rw [e, rowWordLetters_cons X ws addr (p'.1, !p'.2), rowWordLetters_cons X ws addr p',
    leftLift_append, leftLift_append]
  simp only [leftLift]
  rw [wordPerm_portWord_flip hmate p']
  group

/-- **A cap keeps the lifts of the other ports and relates the lifts of its two ports** (Lemmas 13.25 and 14.23):
the cap of the first two ports of a node, the two ends of a ribbon, at the same right lift. -/
theorem ktInv_cap {e0 : ℕ} (empty : ws.word e0 = [])
    (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (NT : NodeTables R₀.signature) (Dd : ReplayDeco) (p : MacroState) {Λ₀ : ℕ × Bool → H} {p' : ℕ × Bool}
    {z : List (ℕ × Bool) × NodeKt R₀} {ρ : H} (hrow : z.1 = (p'.1, !p'.2) :: p' :: z.1.drop 2)
    (h : KtInv T X ws addr Λ₀ ρ z) :
    KtInv T X ws addr Λ₀ ρ (z.1.drop 2, capNodeKt NT Dd p e0 addr p' (z.1.drop 2) z.2) := by
  obtain ⟨⟨htw, -⟩, hlen, hvars, hkv, hport, hcaps⟩ := h
  set rest := z.1.drop 2 with hrest
  have hleaf : leafTwAt T X ws (capNode e0 addr p' rest z.2.1) ρ = leafTwAt T X ws z.2.1 ρ :=
    leafTwAt_capNode p' rest z.2.1 ρ
  have hvk : (CExpr.varKinds (capNode e0 addr p' rest z.2.1)).length = (CExpr.varKinds z.2.1).length := by
    rw [varKinds_capNode]
  have hzl : z.1.length = rest.length + 2 := by rw [hrow]; simp
  have hd0 : z.2.2.1.headD .one = z.2.2.1.getD 0 .one := by cases z.2.2.1 <;> rfl
  have hd1 : (z.2.2.1.drop 1).headD .one = z.2.2.1.getD 1 .one := by
    rcases z.2.2.1 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  refine ⟨⟨twistOK_capNode_flip hmate (by rw [← hrow]; exact htw),
    outOK_cap (segs := fun _ => []) (ent := fun _ => []) (x := exprNodeW R₀ z.2.1) empty⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show (z.2.2.1.drop 2).length = rest.length
    simp [hlen, hzl]
  · intro m hm
    show m.VarsBelow (CExpr.varKinds (capNode e0 addr p' rest z.2.1)).length
    rw [hvk]
    exact hvars m (List.mem_of_mem_drop hm)
  · intro t ht
    show KeyVars (CExpr.varKinds (capNode e0 addr p' rest z.2.1)).length t.2
    rw [hvk]
    simp only [capNodeKt, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact hkv t ht
    · exact ⟨by rw [hd0]; exact varsBelow_getD hvars 0,
        by rw [hd1]; exact varsBelow_getD hvars 1⟩
  · intro k hk
    unfold ktPortLift
    show Λ₀ (rest.getD k (0, false)) = rowPortLift T X ws addr rest ρ k *
      ((z.2.2.1.drop 2).getD k .one).eval (leafTwAt T X ws (capNode e0 addr p' rest z.2.1) ρ) fun _ => 1
    have e1 : rest.getD k (0, false) = z.1.getD (k + 2) (0, false) := by
      rw [hrest]; simp [List.getD_eq_getElem?_getD, Nat.add_comm]
    have e2 : rowPortLift T X ws addr rest ρ k = rowPortLift T X ws addr z.1 ρ (k + 2) := by
      simp only [rowPortLift, hrest, List.drop_drop, Nat.add_comm]
    have e3 : (z.2.2.1.drop 2).getD k .one = z.2.2.1.getD (k + 2) .one := by
      simp [List.getD_eq_getElem?_getD, Nat.add_comm]
    have hk' : k < rest.length := hk
    rw [e1, e2, e3, hleaf, hport (k + 2) (by omega)]
    rfl
  · intro t ht
    show CapRel T X ws addr Λ₀ (leafTwAt T X ws (capNode e0 addr p' rest z.2.1) ρ) t.2
    rw [hleaf]
    simp only [capNodeKt, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact hcaps t ht
    · show Λ₀ (p'.1, !p'.2) * ((z.2.2.1.headD .one).eval (leafTwAt T X ws z.2.1 ρ) fun _ => 1)⁻¹ =
        (wordPerm T.σ (portWordLetters X ws addr (p'.1, !p'.2)))⁻¹ *
          (Λ₀ p' * (((z.2.2.1.drop 1).headD .one).eval (leafTwAt T X ws z.2.1 ρ) fun _ => 1)⁻¹)
      have h0 := hport 0 (by omega)
      have h1 := hport 1 (by omega)
      have g0 : z.1.getD 0 (0, false) = (p'.1, !p'.2) := by rw [hrow]; rfl
      have g1 : z.1.getD 1 (0, false) = p' := by rw [hrow]; rfl
      have r1 : z.1.drop 1 = p' :: rest := by rw [hrow]; rfl
      have r0 : rowPortLift T X ws addr z.1 ρ 0 =
          leftLift T.σ (portWordLetters X ws addr (p'.1, !p'.2)) (rowPortLift T X ws addr z.1 ρ 1) := by
        simp only [rowPortLift, List.drop_zero]
        rw [r1]
        conv_lhs => rw [hrow]
        rw [rowWordLetters_cons, leftLift_append]
      rw [g0] at h0
      rw [g1] at h1
      unfold ktPortLift at h0 h1
      rw [hd0, hd1, h0, h1, r0]
      simp only [leftLift]
      group

/-! ## The closure -/

/-- **The tensor product of the nodes at the end keeps the lifts of the ports** at the right lift one, every row
empty. -/
theorem ktInv_close {e0 : ℕ} (empty : ws.word e0 = []) {Λ₀ : ℕ × Bool → H} :
    ∀ nodes : List (List (ℕ × Bool) × NodeKt R₀), (∀ s ∈ nodes, s.1 = [] ∧ KtInv T X ws addr Λ₀ 1 s) →
      KtInv T X ws addr Λ₀ 1 ([], closeNodesKt e0 nodes)
  | [], _ => by
      refine ⟨⟨?_, ?_⟩, rfl, fun m hm => absurd hm List.not_mem_nil, fun t ht => absurd ht List.not_mem_nil,
        fun k hk => absurd hk (by simp), fun t ht => absurd ht List.not_mem_nil⟩
      · intro ρ leaf fr _
        show (rootTerm (CExpr.identity (S := R₀.signature) (e0, false)) 0).eval leaf fr = _
        simp [rootTerm, AccTerm.eval, rowWordLetters, rowWord]
      · show outLettersC X ws (CExpr.identity (S := R₀.signature) (e0, false)) = rowWordLetters X ws addr []
        simp [outLettersC, portWordAt, empty, rowWordLetters, rowWord]
  | x :: rest, h => by
      obtain ⟨hx1, hx⟩ := h x List.mem_cons_self
      have hr := ktInv_close empty rest fun s hs => h s (List.mem_cons_of_mem _ hs)
      have hx' : KtInv T X ws addr Λ₀ (leftLift T.σ (rowWordLetters X ws addr ([] : List (ℕ × Bool))) 1) x := by
        simpa [rowWordLetters, rowWord] using hx
      have ht := ktInv_tensor (x := x) (y := ([], closeNodesKt e0 rest)) hx' hr
      rw [hx1] at ht
      exact ht

/-! ## Across a ribbon -/

variable (T X ws addr) in
/-- **The lift at the position `i` of a port** given the lift `Λ₀ q` of the port: the permutation of the letters of
the port before the position times the lift of the port. -/
def portPlaceLift (Λ₀ : ℕ × Bool → H) (q : ℕ × Bool) (i : ℕ) : H :=
  wordPerm T.σ ((portWordLetters X ws addr q).take i) * Λ₀ q

/-- **The permutations around a letter of a word and its mirrored letter of the dual word**, under the mate
law. -/
theorem wordPerm_take_dual (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (W : Word) {i : ℕ} (hi : i < W.length) :
    wordPerm T.σ (((WordNode.dualWord W).map X.letterOf).take (W.length - 1 - i)) *
        (wordPerm T.σ ((WordNode.dualWord W).map X.letterOf))⁻¹ =
      T.σ (X.letterOf W[i]) * wordPerm T.σ ((W.map X.letterOf).take i) := by
  have hW : W = W.take i ++ W[i] :: W.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  set u := W.take i
  set v := W.drop (i + 1)
  have hv : v.length = W.length - 1 - i := by simp [v]; omega
  have hd : WordNode.dualWord W = WordNode.dualWord v ++ WordNode.dualWord [W[i]] ++ WordNode.dualWord u := by
    conv_lhs => rw [hW]
    rw [show u ++ W[i] :: v = u ++ [W[i]] ++ v by simp, WordNode.dualWord_append, WordNode.dualWord_append,
      List.append_assoc]
  have hdl : (WordNode.dualWord v).length = v.length := by simp [WordNode.dualWord]
  have ht : ((WordNode.dualWord W).map X.letterOf).take (W.length - 1 - i) =
      (WordNode.dualWord v).map X.letterOf := by
    rw [hd, List.append_assoc, List.map_append, List.take_append_of_le_length (by simp [hdl, hv]),
      List.take_of_length_le (by simp [hdl, hv])]
  have hu : (W.map X.letterOf).take i = u.map X.letterOf := by simp [u, List.map_take]
  rw [ht, hu, hd, List.map_append, List.map_append, wordPerm_append, wordPerm_append,
    wordPerm_dualWord hmate, wordPerm_dualWord hmate, wordPerm_dualWord hmate]
  simp only [List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil, one_mul]
  group

/-- **Across a ribbon the lifts of the two ports agree on the sorts** (Lemmas 13.25 and 14.23): at a cap relating
the lifts of the two ends `q₀ = q̄₁`, `q₁` of a ribbon through their prefixes, the lift at the position `i` of a port
`q` of the ribbon moved by the inverse of the weight `P_{q̄}⁻¹ P_q` gives the letter there the sort that the lift at
the mirrored position of the other port gives the dual letter, under the mate law, the dual law of the sorts and the
right congruence of the sorts. -/
theorem ribbon_sort (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x : Letter, RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) =
      RT.letterSort (T.lo 1 (X.letterOf x)))
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (u : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * u) a) = RT.letterSort (T.lo (l₂ * u) b))
    {Λ₀ : ℕ × Bool → H} {ℓ : ℕ → H} {q₀ q₁ : ℕ × Bool} {P₀ P₁ : AccTerm} (hq₀ : q₀ = (q₁.1, !q₁.2))
    (hc : CapRel T X ws addr Λ₀ ℓ (.ribCap q₀ P₀ q₁ P₁)) {q : ℕ × Bool} (hq : q = q₀ ∨ q = q₁)
    {i : ℕ} (hi : i < (portWordAt ws (portAt addr q)).length) :
    RT.letterSort (T.lo (portPlaceLift T X ws addr Λ₀ q i *
        ((AccTerm.mul (.inv (if q₀ = q then P₁ else P₀)) (if q₀ = q then P₀ else P₁)).eval ℓ fun _ => 1)⁻¹)
        (X.letterOf (portWordAt ws (portAt addr q))[i])) =
      RT.letterSort (T.lo (portPlaceLift T X ws addr Λ₀ (q.1, !q.2) ((portWordAt ws (portAt addr q)).length - 1 - i))
        (X.letterOf (dualLetter (portWordAt ws (portAt addr q))[i]))) := by
  set W := portWordAt ws (portAt addr q) with hWd
  set qb : ℕ × Bool := (q.1, !q.2) with hqb
  have hne : ∀ r : ℕ × Bool, (r.1, !r.2) ≠ r := fun r h => by
    have := congrArg Prod.snd h; simp at this
  -- the prefixes of `q` and of the other port, and the cap relation from `q` to the other port
  obtain ⟨a, b, ha, hb, hrel⟩ : ∃ a b : H,
      ((if q₀ = q then P₀ else P₁).eval ℓ fun _ => 1) = a ∧ ((if q₀ = q then P₁ else P₀).eval ℓ fun _ => 1) = b ∧
        Λ₀ qb * b⁻¹ = (wordPerm T.σ (portWordLetters X ws addr qb))⁻¹ * (Λ₀ q * a⁻¹) := by
    rcases hq with hq | hq
    · subst hq
      have hq1 : q₁ = (q.1, !q.2) := by rw [hq₀]; simp
      refine ⟨_, _, rfl, rfl, ?_⟩
      simp only [↓reduceIte]
      simp only [CapRel] at hc
      rw [hqb, wordPerm_portWord_flip hmate, inv_inv, hc, ← hq1]
      group
    · subst hq
      have h0 : q₀ ≠ q := by rw [hq₀]; exact hne q
      refine ⟨_, _, rfl, rfl, ?_⟩
      simp only [h0, ↓reduceIte]
      simp only [CapRel] at hc
      rw [hqb, ← hq₀]
      exact hc
  simp only [AccTerm.eval]
  rw [ha, hb]
  have hwq : portWordLetters X ws addr q = W.map X.letterOf := rfl
  have hwqb : portWordLetters X ws addr qb = (WordNode.dualWord W).map X.letterOf := by
    simp only [portWordLetters, hqb]
    rw [show portAt addr (q.1, !q.2) = ((portAt addr q).1, !(portAt addr q).2) from rfl, portWordAt_flip]
  have key : portPlaceLift T X ws addr Λ₀ qb (W.length - 1 - i) =
      T.σ (X.letterOf W[i]) * (wordPerm T.σ ((W.map X.letterOf).take i) * (Λ₀ q * a⁻¹)) * b := by
    unfold portPlaceLift
    have e : Λ₀ qb = (wordPerm T.σ (portWordLetters X ws addr qb))⁻¹ * (Λ₀ q * a⁻¹) * b := by
      rw [← hrel]; group
    rw [e, hwqb, ← mul_assoc, ← mul_assoc, wordPerm_take_dual hmate W hi]
    group
  have lhs : portPlaceLift T X ws addr Λ₀ q i * (b⁻¹ * a)⁻¹ =
      wordPerm T.σ ((W.map X.letterOf).take i) * (Λ₀ q * a⁻¹) * b := by
    unfold portPlaceLift
    rw [hwq]
    group
  rw [key, lhs]
  have hd := hsortR _ _ _ _ (wordPerm T.σ ((W.map X.letterOf).take i) * (Λ₀ q * a⁻¹)) (hdual W[i])
  rw [one_mul] at hd
  exact hsortR _ _ _ _ b hd.symm

end PortLifts

end CutGraph

end SymPlGH.Record.Direct
