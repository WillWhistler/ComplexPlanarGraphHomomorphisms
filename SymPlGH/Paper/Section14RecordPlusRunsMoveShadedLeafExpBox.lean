module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNodePlus

/-!
# The expansions of the box and of the regrouping of the shaded doubled leaf (Lemma 14.22, Lemma 14.23, Lemma 14.40)

The expansion of a map applied to a node and of a composite of maps is the composite of the expansions
(`plusAt_apply_sl`, `plusAt_mcomp_sl`), that of a fixed scalar times a node is the expansion of the node
(`plusAt_scalar_sl`), that of an identity the identity of the port of its node (`plusAt_ident_sl`), and that of a
tensor of maps the tensor of the expansions (`plusAt_mtensor_sl`), each with its items. The identity on the strings
of a list of nodes (`slIdents`) expands to the tensor of the identities of their ports (`plusAt_slIdents`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (legs : ℕ → Option (List Item × List Item)) (es : List ENode)

/-- **The expansion of a fixed scalar times a node** is that of the node. -/
theorem plusFrom_scalar_sl {i c a : ℕ} (hi : i < es.length) (he : es[i] = .scalar c a) (ha : a < i) :
    (Cat.plusFrom ws leg K legs 0 [] es).getD i none = (Cat.plusFrom ws leg K legs 0 [] es).getD a none := by
  have e := plusFrom_eq Cat ws leg K legs [] es
  simp only [List.length_nil] at e
  rw [e, foldApp_getD _ _ _ hi, he]
  simp only [nodePlus, getD_take, ha, ↓reduceIte]

/-- **The expansion of an identity** is the identity of the port of its node. -/
theorem plusFrom_ident_sl {i p : ℕ} (hi : i < es.length) (he : es[i] = .ident p) :
    (Cat.plusFrom ws leg K legs 0 [] es).getD i none = some (.identity (Cat.flatAddr ws p, false)) := by
  have e := plusFrom_eq Cat ws leg K legs [] es
  simp only [List.length_nil] at e
  rw [e, foldApp_getD _ _ _ hi, he]
  rfl

end PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {R : Record}

/-- **The expansion of a map applied to a node**, with its items. -/
theorem plusAt_apply_sl (hT : R.WellTyped K) {j m a : ℕ} (he : R.exprs[j]? = some (.apply m a)) (hm : m < j)
    (ha : a < j) {x y : CExpr P.R.signature} (hx : Record.plusAt Cat (Cat.legTag R.program) K R a = some x)
    (hy : Record.plusAt Cat (Cat.legTag R.program) K R m = some y) {sa ta sm tm : List Item}
    (hla : R.exprLegs K a = some (sa, ta)) (hlm : R.exprLegs K m = some (sm, tm)) :
    R.exprLegs K j = some (sa, tm) ∧ Record.plusAt Cat (Cat.legTag R.program) K R j = some (.comp x y) := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  refine ⟨?_, ?_⟩
  · obtain ⟨src, tgt, hlg, -⟩ := hT j hj
    have hlg' := hlg
    rw [exprLegs_eq K R j hj, hej] at hlg'
    simp only [ENode.legs, ha, hm, ite_true, hla, hlm, Option.bind_some] at hlg'
    split at hlg'
    · rw [exprLegs_eq K R j hj, hej]
      simp only [ENode.legs, ha, hm, ite_true, hla, hlm, Option.bind_some]
      rw [if_pos (by assumption)]
    · cases hlg'
  · unfold Record.plusAt
    rw [PlusCatalogue.plusFrom_apply Cat R.program (Cat.legTag R.program) K (R.exprLegs K) R.exprs hj hej hm ha]
    unfold Record.plusAt at hx hy
    rw [hx, hy]; rfl

/-- **The expansion of a composite of maps**, with its items. -/
theorem plusAt_mcomp_sl (hT : R.WellTyped K) {j a b : ℕ} (he : R.exprs[j]? = some (.mcomp a b)) (ha : a < j)
    (hb : b < j) {x y : CExpr P.R.signature} (hx : Record.plusAt Cat (Cat.legTag R.program) K R a = some x)
    (hy : Record.plusAt Cat (Cat.legTag R.program) K R b = some y) {sa ta sb tb : List Item}
    (hla : R.exprLegs K a = some (sa, ta)) (hlb : R.exprLegs K b = some (sb, tb)) :
    R.exprLegs K j = some (sa, tb) ∧ Record.plusAt Cat (Cat.legTag R.program) K R j = some (.comp x y) := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  refine ⟨?_, ?_⟩
  · obtain ⟨src, tgt, hlg, -⟩ := hT j hj
    have hlg' := hlg
    rw [exprLegs_eq K R j hj, hej] at hlg'
    simp only [ENode.legs, ha, hb, ite_true, hla, hlb, Option.bind_some] at hlg'
    split at hlg'
    · rw [exprLegs_eq K R j hj, hej]
      simp only [ENode.legs, ha, hb, ite_true, hla, hlb, Option.bind_some]
      rw [if_pos (by assumption)]
    · cases hlg'
  · unfold Record.plusAt
    rw [PlusCatalogue.plusFrom_mcomp Cat R.program (Cat.legTag R.program) K (R.exprLegs K) R.exprs hj hej ha hb]
    unfold Record.plusAt at hx hy
    rw [hx, hy]; rfl

/-- **The expansion of a fixed scalar times a node**, with its items. -/
theorem plusAt_scalar_sl {j c a : ℕ} (he : R.exprs[j]? = some (.scalar c a)) (ha : a < j) :
    R.exprLegs K j = R.exprLegs K a ∧
      Record.plusAt Cat (Cat.legTag R.program) K R j = Record.plusAt Cat (Cat.legTag R.program) K R a := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  refine ⟨?_, ?_⟩
  · rw [exprLegs_eq K R j hj, hej]
    simp [ENode.legs, ha]
  · unfold Record.plusAt
    exact PlusCatalogue.plusFrom_scalar_sl Cat R.program (Cat.legTag R.program) K (R.exprLegs K) R.exprs hj hej ha

/-- **The expansion of an identity**, with its items. -/
theorem plusAt_ident_sl {j p : ℕ} (he : R.exprs[j]? = some (.ident p)) :
    R.exprLegs K j = some ([Item.node p false], [Item.node p false]) ∧
      Record.plusAt Cat (Cat.legTag R.program) K R j = some (.identity (Cat.flatAddr R.program p, false)) := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  refine ⟨?_, ?_⟩
  · rw [exprLegs_eq K R j hj, hej]; rfl
  · unfold Record.plusAt
    exact PlusCatalogue.plusFrom_ident_sl Cat R.program (Cat.legTag R.program) K (R.exprLegs K) R.exprs hj hej

/-- **The expansion of a tensor of maps**, with its items. -/
theorem plusAt_mtensor_sl {j a b : ℕ} (he : R.exprs[j]? = some (.mtensor a b)) (ha : a < j) (hb : b < j)
    {x y : CExpr P.R.signature} (hx : Record.plusAt Cat (Cat.legTag R.program) K R a = some x)
    (hy : Record.plusAt Cat (Cat.legTag R.program) K R b = some y) {sa ta sb tb : List Item}
    (hla : R.exprLegs K a = some (sa, ta)) (hlb : R.exprLegs K b = some (sb, tb)) :
    R.exprLegs K j = some (sa ++ sb, ta ++ tb) ∧
      Record.plusAt Cat (Cat.legTag R.program) K R j = some (.tensor x y) := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  refine ⟨?_, ?_⟩
  · rw [exprLegs_eq K R j hj, hej]
    simp [ENode.legs, ha, hb, hla, hlb]
  · unfold Record.plusAt
    rw [PlusCatalogue.plusFrom_mtensor Cat R.program (Cat.legTag R.program) K (R.exprLegs K) R.exprs hj hej ha hb]
    unfold Record.plusAt at hx hy
    rw [hx, hy]; rfl

/-! ## The identity on the strings of a list of nodes -/

/-- **The expansion of the identity on the strings of a list of nodes**: the tensor of the identities of their
ports. -/
def PlusCatalogue.identChainE (Cat : PlusCatalogue P) (ws : WordProgram) : List ℕ → CExpr P.R.signature
  | [] => .identity (Cat.flatAddr ws 0, false)
  | [q] => .identity (Cat.flatAddr ws q, false)
  | q :: q' :: qs => .tensor (.identity (Cat.flatAddr ws q, false)) (Cat.identChainE ws (q' :: qs))

theorem slIdents_length_pos (g : ℕ) : ∀ (q : ℕ) (qs : List ℕ), 0 < (slIdents g (q :: qs)).length
  | _, [] => by simp [slIdents]
  | _, _ :: _ => by simp [slIdents]

/-- **The expansion of the identity on the strings of a list of nodes**, written from the address `g`, at its root
(the last node written), with its items. -/
theorem plusAt_slIdents : ∀ (qs : List ℕ) (g : ℕ), qs ≠ [] →
    (∀ i (e : ENode), (slIdents g qs)[i]? = some e → R.exprs[g + i]? = some e) →
    R.exprLegs K (g + (slIdents g qs).length - 1) = some (qs.map (Item.node · false), qs.map (Item.node · false)) ∧
      Record.plusAt Cat (Cat.legTag R.program) K R (g + (slIdents g qs).length - 1) =
        some (Cat.identChainE R.program qs)
  | [], _, h, _ => absurd rfl h
  | [q], g, _, hR => by
    have he := hR 0 (.ident q) rfl
    simp only [slIdents, List.length_singleton, Nat.add_sub_cancel] at he ⊢
    exact plusAt_ident_sl Cat K he
  | q :: q' :: qs, g, _, hR => by
    set L := (slIdents (g + 1) (q' :: qs)).length with hL
    have hpos : 0 < L := slIdents_length_pos (g + 1) q' qs
    have hlen : (slIdents g (q :: q' :: qs)).length = L + 2 := by
      simp only [slIdents, List.length_cons, List.length_append, List.length_nil, ← hL]
    have h₀ : R.exprs[g]? = some (.ident q) := by simpa using hR 0 (.ident q) (by simp [slIdents])
    have hrest : ∀ i (e : ENode), (slIdents (g + 1) (q' :: qs))[i]? = some e → R.exprs[g + 1 + i]? = some e := by
      intro i e hi
      have := hR (i + 1) e (by
        simp only [slIdents, List.cons_append, List.getElem?_cons_succ]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi)
      rwa [show g + (i + 1) = g + 1 + i by omega] at this
    have hroot : R.exprs[g + L + 1]? = some (.mtensor g (g + L)) := by
      have := hR (L + 1) (.mtensor g (g + L)) (by
        simp only [slIdents, List.cons_append, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by omega)]; simp [← hL])
      rwa [show g + (L + 1) = g + L + 1 by omega] at this
    obtain ⟨hl₀, hp₀⟩ := plusAt_ident_sl Cat K h₀
    obtain ⟨hl₁, hp₁⟩ := plusAt_slIdents (q' :: qs) (g + 1) (List.cons_ne_nil _ _) hrest
    rw [show g + 1 + L - 1 = g + L by omega] at hl₁ hp₁
    obtain ⟨hl, hp⟩ := plusAt_mtensor_sl Cat K hroot (by omega) (by omega) hp₀ hp₁ hl₀ hl₁
    rw [hlen, show g + (L + 2) - 1 = g + L + 1 by omega, hl, hp]
    refine ⟨by simp, rfl⟩

theorem slRegroupNodes_fst_length : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)),
    (slRegroupNodes ws cs).1.length = cs.length
  | _, [] => rfl
  | ws, x :: xs => by simp only [slRegroupNodes, List.length_cons, slRegroupNodes_fst_length _ xs]

/-! ## The regrouping -/

/-- **The regrouping of a box along a list of entries composes its expansion with the identity on the strings of the
entries**, whose items are the nodes of the entries. -/
theorem slRegroup_expAt {cs : List (ℕ × Bool)} (hcs : cs ≠ []) {rf : Record × BVForm}
    (hc : rf.2.node < rf.1.exprs.length) :
    rf.1.Extends (slRegroup cs rf).1 ∧ (slRegroup cs rf).2.node < (slRegroup cs rf).1.exprs.length ∧
      ∀ R : Record, (slRegroup cs rf).1.Extends R → R.WellTyped K → ∀ x t,
        Record.ExpAt Cat K R rf.2.node x t →
        Record.ExpAt Cat K R (slRegroup cs rf).2.node
          (.comp x (Cat.identChainE R.program (slRegroupNodes rf.1.program cs).1))
          ((slRegroupNodes rf.1.program cs).1.map (Item.node · false)) := by
  set qs := (slRegroupNodes rf.1.program cs).1 with hqs
  have hqne : qs ≠ [] := by
    intro h; have := slRegroupNodes_fst_length rf.1.program cs; rw [← hqs, h] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  obtain ⟨q₀, qs₀, hq₀⟩ := List.exists_cons_of_ne_nil hqne
  set r₁ : Record := { rf.1 with program := (slRegroupNodes rf.1.program cs).2 } with hr₁
  set g := r₁.exprs.length with hg
  set n₁ := (slIdents g qs).length with hn₁
  set n₂ := (slIdents (g + n₁) qs).length with hn₂
  have hn₁p : 0 < n₁ := by rw [hn₁, hq₀]; exact slIdents_length_pos g q₀ qs₀
  have hn₂p : 0 < n₂ := by rw [hn₂, hq₀]; exact slIdents_length_pos (g + n₁) q₀ qs₀
  set N : List ENode := slIdents g qs ++ slIdents (g + n₁) qs ++ [.mcomp rf.2.map (g + n₁ - 1),
    .mcomp rf.2.node (g + n₁ + n₂ - 1)] with hN
  have e : slRegroup cs rf = (r₁.pushExprs N, ⟨g + n₁ + n₂ + 1, rf.2.right, rf.2.left, g + n₁ + n₂⟩) := by
    unfold slRegroup; rw [if_neg hcs]
  rw [e]
  have hgl : g = rf.1.exprs.length := rfl
  have he : (r₁.pushExprs N).exprs[g + (n₁ + n₂ + 1)]? = some (.mcomp rf.2.node (g + n₁ + n₂ - 1)) := by
    refine pushExprs_getElem? r₁ N _ _ ?_
    rw [hN, List.getElem?_append_right (by simp [← hn₁, ← hn₂])]
    simp [← hn₁, ← hn₂]
  have hB : ∀ i (e : ENode), (slIdents (g + n₁) qs)[i]? = some e → (r₁.pushExprs N).exprs[g + n₁ + i]? = some e := by
    intro i e hi
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    rw [show g + n₁ + i = g + (n₁ + i) by omega]
    refine pushExprs_getElem? r₁ N _ _ ?_
    rw [hN, List.getElem?_append_left (by simp [← hn₁]; omega), List.getElem?_append_right (by omega)]
    have h' : n₁ + i - (slIdents g qs).length = i := by rw [← hn₁]; omega
    rw [h']; exact hi
  have hext : rf.1.Extends (r₁.pushExprs N) := by
    obtain ⟨more, hm⟩ := slRegroupNodes_grow rf.1.program cs
    exact slExt_trans (r' := r₁) ⟨⟨more, hm⟩, ⟨[], (List.append_nil _).symm⟩⟩ (pushExprs_extends_sl r₁ N)
  have hlt := (List.getElem?_eq_some_iff.mp he).1
  refine ⟨hext, by show g + n₁ + n₂ + 1 < (r₁.pushExprs N).exprs.length; omega, fun R hR hT x t hx => ?_⟩
  obtain ⟨hl₂, hp₂⟩ := plusAt_slIdents Cat K qs (g + n₁) hqne fun i e hi => hR.getElem?_mg (hB i e hi)
  rw [← hn₂] at hl₂ hp₂
  obtain ⟨hl, hp⟩ := plusAt_mcomp_sl Cat K hT (hR.getElem?_mg he) (by omega) (by omega) hx.1 hp₂ hx.2 hl₂
  rw [show g + (n₁ + n₂ + 1) = g + n₁ + n₂ + 1 by omega] at he
  exact ⟨by rw [show g + n₁ + n₂ + 1 = g + (n₁ + n₂ + 1) by omega]; exact hp,
    by rw [show g + n₁ + n₂ + 1 = g + (n₁ + n₂ + 1) by omega]; exact hl⟩

end SymPlGH.Paper.Section14Record
