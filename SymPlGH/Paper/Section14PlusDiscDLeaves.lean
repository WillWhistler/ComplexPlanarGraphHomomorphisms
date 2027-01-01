module

public import SymPlGH.Paper.Section14PlusDiscLeavesKeyedSeam
public import SymPlGH.Paper.Section14PlusRotSeamDLeaves
public import SymPlGH.Paper.Section14PlusDiscKindKeys

/-!
# The variables of the disc of the root under a condition at their keys (Lemma 14.36, with Lemma 14.43)

The proof that the term of the disc of the node `root` is keyed by its keys (`discLeavesKeyed`) goes node after node:
every node other than a map of a rotated form is a local tensor with its legs, a detached tree, or a rearrangement of
the parts of earlier nodes with identities, cups, wraps and pairings. It proves any condition `R` on a key and its
variable leaf that holds at the local tensors and legs of the fixed nodes and detached trees (whose keys are at a leg or
at a local tensor, `occKeys_atLeg`, `detKeys_atLeg`) and that the maps of rotated forms keep (`partsRel_partsFromWith`,
`discRel_root`). At the family with the seams, with the condition `DLeaf` (`discDLeaf_root'`): every variable of the
disc of the root is keyed, no variable has the key of the reader of a transport, and the variable with the key
`.trans i s m` reads the current of `TransLeafD`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊𝐝" => plusKinds Cat r.program
local notation "𝐏𝐓" => plusTermLeaves Cat r.program

/-! ## The keys of the local tensors are at legs or at local tensors -/

theorem legKeysAt_atLeg (i j : ℕ) : ∀ (off : ℕ) (w : Word), ∀ k ∈ legKeysAt leg i j off w, k.AtLeg
  | _, [] => by simp [legKeysAt]
  | off, a :: w => by
      intro k hk
      simp only [legKeysAt, List.mem_append, List.mem_map, List.mem_range] at hk
      rcases hk with ⟨t, -, rfl⟩ | hk
      · trivial
      · exact legKeysAt_atLeg i j (off + 1) w k hk

theorem occKeys_atLeg (i j : ℕ) (u v : Word) : ∀ k ∈ occKeys leg i j u v, k.AtLeg := by
  intro k hk
  simp only [occKeys, List.mem_append, List.mem_singleton] at hk
  rcases hk with (hk | rfl) | hk
  · exact legKeysAt_atLeg leg i j _ _ k hk
  · trivial
  · exact legKeysAt_atLeg leg i j _ _ k hk

mutual
theorem treeKeys_atLeg (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ), ∀ k ∈ (treeKeys Cat leg i s t j).1, k.AtLeg
  | .equality cs, j => by rw [treeKeys]; exact forestKeys_atLeg i s cs j
  | .crossing _ _ _ c, j => by rw [treeKeys]; exact treeKeys_atLeg i s c j
  | .readout _ k' _ d, j => by rw [treeKeys]; exact occKeys_atLeg leg i j _ _
  | .corner _, j => by rw [treeKeys]; simp

theorem forestKeys_atLeg (i : ℕ) (s : Bool) : ∀ (cs : RForest) (j : ℕ),
    ∀ k ∈ (forestKeys Cat leg i s cs j).1, k.AtLeg
  | .nil, j => by rw [forestKeys]; simp
  | .cons t .nil, j => by rw [forestKeys]; exact treeKeys_atLeg i s t j
  | .cons t (.cons t' rest), j => by
      intro k hk
      simp only [forestKeys, List.mem_append] at hk
      rcases hk with (hk | hk) | hk
      · exact occKeys_atLeg leg i j _ _ k hk
      · exact forestKeys_atLeg i s (.cons t' rest) _ k hk
      · exact treeKeys_atLeg i s t (j + 1) k hk
end

theorem detKeys_atLeg (i : ℕ) (m : Letter) (t : RTree) :
    ∀ k ∈ (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).1 ++
        (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.1 ++
        (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.2 ++
        (treeKeys Cat leg i (Cat.side m) t 2).1, k.AtLeg := by
  intro k hk
  simp only [detTopKeys, List.mem_append] at hk
  rcases hk with ((hk | hk) | hk) | hk
  · exact occKeys_atLeg leg i 0 _ _ k hk
  · exact occKeys_atLeg leg i 1 _ _ k hk
  · exact occKeys_atLeg leg i _ _ _ k hk
  · exact treeKeys_atLeg Cat leg i _ t 2 k hk

section Generic

variable {Cat K r leg} {R : PlusVarKey → CExpr P.R.signature → Prop}

theorem forall₂_rel_of_atLeg (hR : ∀ key x, KeyLeaf Cat K r leg key x → key.AtLeg → R key x) :
    ∀ {ks : List PlusVarKey} {xs : List (CExpr P.R.signature)}, List.Forall₂ (KeyLeaf Cat K r leg) ks xs →
      (∀ k ∈ ks, k.AtLeg) → List.Forall₂ R ks xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, ha =>
      .cons (hR _ _ h (ha _ (by simp))) (forall₂_rel_of_atLeg hR hs fun k hk => ha k (by simp [hk]))

end Generic

/-! ## The parts of the nodes -/

variable (R : PlusVarKey → CExpr P.R.signature → Prop)

/-- **The parts of a node satisfy `R` at their keys**: the term of its disc, of the discs and legs of its
construction (C1), and of the local tensor in its port. -/
abbrev PartsRel (np : NodeParts P) (kp : KeyParts) : Prop :=
  (∀ Δ, np.disc = some Δ → List.Forall₂ R kp.disc (𝐏𝐓 (Disc.term 𝐊𝐝 Δ))) ∧
    (∀ b, np.body = some b → List.Forall₂ R kp.body (𝐏𝐓 (Body.term 𝐊𝐝 b))) ∧
    ∀ t, np.port = some t → List.Forall₂ R kp.port (𝐏𝐓 t)

section Nodes

variable {Cat K r leg R}

theorem partsRel_none (kp : KeyParts) : PartsRel Cat r R ⟨none, none, none⟩ kp :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem partsRel_discParts {Δ : Disc Letter (Section14Composite.Piece P)} {ks : List PlusVarKey}
    (h : List.Forall₂ R ks (𝐏𝐓 (Disc.term 𝐊𝐝 Δ))) :
    PartsRel Cat r R (discParts Δ) (KeyParts.ofDisc ks) := by
  refine ⟨fun Δ' h' => ?_, fun b h' => ?_, fun t h' => by cases h'⟩
  · cases h'; exact h
  · cases h'
    simpa [KeyParts.ofDisc, Body.term, termLeaves_tensor, termLeaves_ident] using h

theorem partsRel_compParts {na nm : NodeParts P} {ka km : KeyParts} (ha : PartsRel Cat r R na ka)
    (hm : PartsRel Cat r R nm km) :
    PartsRel Cat r R (compParts Cat r.program na nm) (KeyParts.comp ka km) := by
  unfold compParts
  split
  · rename_i l b hl hb
    split_ifs
    · refine partsRel_discParts ?_
      simp only [Disc.term, termLeaves_comp]
      exact List.rel_append (ha.2.2 l hl) (hm.2.1 b hb)
    · exact partsRel_none _
  · exact partsRel_none _

variable (hR : ∀ key x, KeyLeaf Cat K r leg key x → key.AtLeg → R key x)
include hR

set_option maxHeartbeats 4000000 in
/-- **The parts of a node satisfy `R` at their keys** when those of the earlier nodes do, the nodes not yet written
have no parts, and the parts read for the choice of a regrouping are those of the earlier nodes. -/
theorem partsRel_node (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (G : List ℕ) (env : ℕ → NodeParts P) (envK : ℕ → KeyParts)
    (penv : ℕ → NodeParts P) (henv : ∀ j, PartsRel Cat r R (env j) (envK j)) {i : ℕ}
    (hpenv : ∀ j < i, penv j = env j) (hnone : ∀ j, i ≤ j → env j = ⟨none, none, none⟩) {e : ENode}
    (he : r.exprs[i]? = some e)
    (hrm : ∀ tR tL j k, e = .rotMap tR tL j k →
      PartsRel Cat r R (nodeParts Cat r.program leg K (r.exprLegs K) G env i (.rotMap tR tL j k))
        (nodeDiscKeys Cat r.program leg K (r.exprLegs K) rotD penv envK i (.rotMap tR tL j k))) :
    PartsRel Cat r R (nodeParts Cat r.program leg K (r.exprLegs K) G env i e)
      (nodeDiscKeys Cat r.program leg K (r.exprLegs K) rotD penv envK i e) := by
  have hget : r.exprs.getD i (.cup 0) = e := by rw [List.getD_eq_getElem?_getD, he]; rfl
  cases e with
  | fixed t s g =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · rename_i x hx
        have hx' : Cat.occAt r.program leg i 0 (Cat.fixed t (legWord r.program s) (legWord r.program g))
            (Cat.flatW (legWord r.program s)) (Cat.flatW (legWord r.program g)) = some x := hx
        obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.mp hx'
        have hw := legWords_fixed Cat K r (Or.inl hget) hk
        have hkx := forall₂_rel_of_atLeg hR (keyed_occAt hw hx') (occKeys_atLeg leg _ _ _ _)
        refine ⟨fun Δ h => ?_, fun b h => ?_, fun t' h => ?_⟩ <;> cases h <;>
          simpa [localParts, localPiece, Disc.term, Body.term, termLeaves_comp, termLeaves_tensor,
            termLeaves_ident] using hkx
      · exact partsRel_none _
  | fixedMap t s g =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · rename_i x hx
        have hx' : Cat.occAt r.program leg i 0 (Cat.fixed t (legWord r.program s) (legWord r.program g))
            (Cat.flatW (legWord r.program s)) (Cat.flatW (legWord r.program g)) = some x := hx
        obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.mp hx'
        have hw := legWords_fixed Cat K r (Or.inr hget) hk
        have hkx := forall₂_rel_of_atLeg hR (keyed_occAt hw hx') (occKeys_atLeg leg _ _ _ _)
        refine ⟨fun Δ h => ?_, fun b h => ?_, fun t' h => ?_⟩ <;> cases h <;>
          simpa [localParts, localPiece, Disc.term, Body.term, termLeaves_comp, termLeaves_tensor,
            termLeaves_ident] using hkx
      · exact partsRel_none _
  | cup p =>
      simp only [nodeParts, nodeDiscKeys]
      refine ⟨fun Δ h => ?_, fun b h => ?_, fun t' h => ?_⟩ <;> cases h <;>
        simp [Disc.term, Body.term, termLeaves_tensor, termLeaves_ident, termLeaves_cup]
  | ident p =>
      simp only [nodeParts, nodeDiscKeys]
      refine ⟨(fun Δ h => by cases h), fun b h => ?_, fun t' h => ?_⟩ <;> cases h <;>
        simp [Body.term, termLeaves_tensor, termLeaves_ident]
  | juxt a b =>
      simp only [nodeParts, nodeDiscKeys]
      refine ⟨fun Δ h => ?_, fun bb h => ?_, (fun t' h => by cases h)⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨da, hda, db, hdb, rfl⟩ := h
        simp only [Disc.term, Body.term, termLeaves_tensor, termLeaves_ident, List.append_nil]
        exact List.rel_append ((henv a).1 da hda) ((henv b).1 db hdb)
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := h
        rw [termLeaves_bodyAppend]
        exact List.rel_append ((henv a).2.1 ba hba) ((henv b).2.1 bb' hbb)
  | mtensor a b =>
      simp only [nodeParts, nodeDiscKeys]
      refine ⟨fun Δ h => ?_, fun bb h => ?_, fun t' h => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨da, hda, db, hdb, rfl⟩ := h
        simp only [Disc.term, Body.term, termLeaves_tensor, termLeaves_ident, List.append_nil]
        exact List.rel_append ((henv a).1 da hda) ((henv b).1 db hdb)
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := h
        rw [termLeaves_bodyAppend]
        exact List.rel_append ((henv a).2.1 ba hba) ((henv b).2.1 bb' hbb)
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨pa, hpa, pb, hpb, rfl⟩ := h
        exact List.rel_append ((henv a).2.2 pa hpa) ((henv b).2.2 pb hpb)
  | placeCup p a n =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · refine ⟨fun Δ h => ?_, fun bb h => ?_, fun t' h => ?_⟩
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨da, hda, rfl⟩ := h
          rw [termLeaves_insertCups]
          exact (henv a).1 da hda
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨da, hda, rfl⟩ := h
          simp only [Body.term, termLeaves_tensor, termLeaves_ident, List.append_nil]
          rw [termLeaves_insertCups]
          exact (henv a).1 da hda
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨t₀, ht₀, h⟩ := h
          cases t₀ with
          | ident w =>
              simp only [portCup, Option.some.injEq] at h
              subst h
              have h0 := (henv a).2.2 _ ht₀
              rw [termLeaves_ident] at h0
              rw [List.forall₂_nil_right_iff.mp h0]
              simp [termLeaves_tensor, termLeaves_ident, termLeaves_cup]
          | _ => simp [portCup] at h
      · exact partsRel_none _
  | rotate a k =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · rename_i da c hda _
        refine partsRel_discParts ?_
        have hcap : plusVarLeaves (Cat.capPorts r.program
            (Section14Composite.leafPorts Cat r.program (discLetters Cat r.program c.1))) = [] :=
          plusVarLeaves_eq_nil (plusVarCount_capPorts Cat r.program _)
        simp only [Disc.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_atom, hcap,
          List.append_nil, List.nil_append]
        rw [termLeaves_wrapItems]
        exact (henv a).1 da hda
      · exact partsRel_none _
  | close a n p =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · rename_i da cd hda _
        refine partsRel_discParts ?_
        simp only [Disc.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_atom, plusVarLeaves,
          List.append_nil, List.nil_append]
        exact (henv a).1 da hda
      · exact partsRel_none _
  | apply m a =>
      simp only [nodeParts, nodeDiscKeys]
      exact partsRel_compParts (henv a) (henv m)
  | mcomp a b =>
      simp only [nodeParts, nodeDiscKeys]
      by_cases hab : a < i ∧ b < i
      · rw [hpenv a hab.1, hpenv b hab.2]
        unfold regroupParts
        split
        · rename_i Δ t T hΔ ht hT
          simp only [hΔ, ht, hT]
          split_ifs
          · exact partsRel_discParts ((henv a).1 Δ hΔ)
          · exact partsRel_compParts (henv a) (henv b)
        · rename_i hno
          split
          · rename_i Δ t T hΔ ht hT
            exfalso; exact hno Δ t T hΔ ht hT
          · exact partsRel_compParts (henv a) (henv b)
      · have hnp : regroupParts Cat r.program (env a) (env b) ((r.exprLegs K b).map Prod.snd) = ⟨none, none, none⟩ := by
          rcases not_and_or.mp hab with ha | hb
          · rw [hnone a (Nat.le_of_not_lt ha)]
            rfl
          · rw [hnone b (Nat.le_of_not_lt hb)]
            unfold regroupParts compParts
            split <;> simp_all
        rw [hnp]
        exact partsRel_none _
  | scalar c a =>
      simp only [nodeParts, nodeDiscKeys]
      exact henv a
  | bend a n =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · rename_i da c hda _
        refine partsRel_discParts ?_
        simp only [Disc.term, Body.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup,
          List.append_nil, List.nil_append]
        exact (henv a).1 da hda
      · exact partsRel_none _
  | transport p w inv =>
      simp only [nodeParts]
      exact partsRel_none _
  | detached t w =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · rename_i m hm
        simp only [hm]
        split
        · rename_i Δ hΔ
          exact partsRel_discParts (forall₂_rel_of_atLeg hR (keyed_detachedDisc hget hm hΔ)
            (detKeys_atLeg Cat leg i m t))
        · exact partsRel_none _
      · exact partsRel_none _
  | rotMap tR tL j k => exact hrm tR tL j k rfl


end Nodes

/-! ## The family with a rule at the maps of rotated forms -/

section Family

variable {Cat K r leg R} (G : List ℕ)
  (rmd : Option (Disc Letter (Section14Composite.Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ →
    Option (Disc Letter (Section14Composite.Piece P)))
  (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
  (hR : ∀ key x, KeyLeaf Cat K r leg key x → key.AtLeg → R key x)
  (hnone : ∀ i tR tL j k, rmd none i tR tL j k = none)
  (hrot : ∀ (i tR tL j k : ℕ) (Δj Δ : Disc Letter (Section14Composite.Piece P)) (ksJ : List PlusVarKey),
    r.exprs.getD i (.cup 0) = .rotMap tR tL j k →
    List.Forall₂ R ksJ (𝐏𝐓 (Disc.term 𝐊𝐝 Δj)) → rmd (some Δj) i tR tL j k = some Δ →
      List.Forall₂ R (rotD i tR tL j k ksJ) (𝐏𝐓 (Disc.term 𝐊𝐝 Δ)))

include hR hnone hrot in
theorem partsRel_nodeWith (env : ℕ → NodeParts P) (envK : ℕ → KeyParts) (penv : ℕ → NodeParts P)
    (henv : ∀ j, PartsRel Cat r R (env j) (envK j)) {i : ℕ}
    (hpenv : ∀ j < i, penv j = env j) (hnil : ∀ j, i ≤ j → env j = ⟨none, none, none⟩) {e : ENode}
    (he : r.exprs[i]? = some e) :
    PartsRel Cat r R (nodePartsWith Cat r.program leg K (r.exprLegs K) G rmd env i e)
      (nodeDiscKeys Cat r.program leg K (r.exprLegs K) rotD penv envK i e) := by
  have hget : r.exprs.getD i (.cup 0) = e := by rw [List.getD_eq_getElem?_getD, he]; rfl
  by_cases hrm : ∃ tR tL j k, e = .rotMap tR tL j k
  · obtain ⟨tR, tL, j, k, rfl⟩ := hrm
    rw [nodePartsWith_rotMap]
    simp only [nodeDiscKeys]
    cases hΔ : rmd (env j).disc i tR tL j k with
    | none => exact partsRel_none _
    | some Δ =>
      refine partsRel_discParts ?_
      cases hdj : (env j).disc with
      | none =>
          rw [hdj, hnone] at hΔ
          cases hΔ
      | some Δj =>
          rw [hdj] at hΔ
          exact hrot i tR tL j k Δj Δ (envK j).disc hget ((henv j).1 Δj hdj) hΔ
  · have hne : ∀ tR tL j k, e ≠ .rotMap tR tL j k := fun tR tL j k h => hrm ⟨tR, tL, j, k, h⟩
    rw [nodePartsWith_of_ne Cat r.program leg K (r.exprLegs K) G rmd env i e hne]
    exact partsRel_node hR rotD G env envK penv henv hpenv hnil he (fun tR tL j k h => absurd h (hne tR tL j k))

theorem partsRel_append {acc : List (NodeParts P)} {accK : List KeyParts} (hl : accK.length = acc.length)
    (h : ∀ j, PartsRel Cat r R (acc.getD j ⟨none, none, none⟩) (accK.getD j ⟨[], [], []⟩))
    {np : NodeParts P} {kp : KeyParts} (hn : PartsRel Cat r R np kp) :
    ∀ j, PartsRel Cat r R ((acc ++ [np]).getD j ⟨none, none, none⟩) ((accK ++ [kp]).getD j ⟨[], [], []⟩) := by
  intro j
  rcases Nat.lt_trichotomy j acc.length with hj | rfl | hj
  · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ (hl ▸ hj)]
    exact h j
  · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self,
      List.getD_append_right _ _ _ _ (hl ▸ le_refl _), hl, Nat.sub_self]
    exact hn
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    exact partsRel_none _

theorem partsFromWith_prefix' :
    ∀ (rest : List ENode) (i : ℕ) (acc : List (NodeParts P)),
      acc <+: partsFromWith Cat r.program leg K (r.exprLegs K) G rmd i acc rest
  | [], _, _ => List.prefix_refl _
  | e :: rest, i, acc => by
      rw [partsFromWith]
      exact (List.prefix_append acc _).trans (partsFromWith_prefix' rest (i + 1) _)

include hR hnone hrot in
theorem partsRel_partsFromWith (F : List (NodeParts P)) :
    ∀ (rest : List ENode) (i : ℕ) (acc : List (NodeParts P)) (accK : List KeyParts), acc.length = i →
      accK.length = i → r.exprs.drop i = rest →
      partsFromWith Cat r.program leg K (r.exprLegs K) G rmd i acc rest = F →
      (∀ j, PartsRel Cat r R (acc.getD j ⟨none, none, none⟩) (accK.getD j ⟨[], [], []⟩)) →
      ∀ j, PartsRel Cat r R ((partsFromWith Cat r.program leg K (r.exprLegs K) G rmd i acc rest).getD j
          ⟨none, none, none⟩)
        ((discKeysFrom Cat r.program leg K (r.exprLegs K) rotD (fun j => F.getD j ⟨none, none, none⟩) i accK
          rest).getD j ⟨[], [], []⟩)
  | [], i, acc, accK, _, _, _, _, h => by simpa [partsFromWith, discKeysFrom] using h
  | e :: rest, i, acc, accK, hi, hk, hd, hF, h => by
      have he : r.exprs[i]? = some e := by
        have := congrArg (fun l => l[0]?) hd
        simpa [List.getElem?_drop] using this
      have hpre := partsFromWith_prefix' (Cat := Cat) (K := K) (r := r) (leg := leg) G rmd (e :: rest) i acc
      rw [hF] at hpre
      have hpenv : ∀ j < i, F.getD j ⟨none, none, none⟩ = acc.getD j ⟨none, none, none⟩ := by
        intro j hj
        obtain ⟨l, hl⟩ := hpre
        rw [← hl, List.getD_append _ _ _ _ (hi ▸ hj)]
      have hnil : ∀ j, i ≤ j → acc.getD j ⟨none, none, none⟩ = ⟨none, none, none⟩ := fun j hj =>
        List.getD_eq_default _ _ (by omega)
      have hn := partsRel_nodeWith G rmd rotD hR hnone hrot (fun j => acc.getD j ⟨none, none, none⟩)
        (fun j => accK.getD j ⟨[], [], []⟩) (fun j => F.getD j ⟨none, none, none⟩) h hpenv hnil he
      rw [partsFromWith, discKeysFrom]
      rw [partsFromWith] at hF
      refine partsRel_partsFromWith F rest (i + 1) _ _ (by simp [hi]) (by simp [hk]) ?_ hF
        (partsRel_append (hk.trans hi.symm) h hn)
      rw [← List.drop_drop, hd]
      rfl

include hR hnone hrot in
/-- **The variables of the disc of the node `root` of the family with the rule satisfy `R` at their keys.** -/
theorem discRel_root (root : ℕ) (Δ : Disc Letter (Section14Composite.Piece P))
    (hΔ : ((partsFromWith Cat r.program leg K (r.exprLegs K) G rmd 0 [] r.exprs).getD root ⟨none, none, none⟩).disc =
      some Δ) :
    List.Forall₂ R (Record.discKeysWith Cat K r leg rotD
        (fun j => (partsFromWith Cat r.program leg K (r.exprLegs K) G rmd 0 [] r.exprs).getD j ⟨none, none, none⟩)
        root)
      (𝐏𝐓 (Disc.term 𝐊𝐝 Δ)) :=
  (partsRel_partsFromWith G rmd rotD hR hnone hrot _ r.exprs 0 [] [] rfl rfl rfl rfl
    (fun j => by simpa using partsRel_none _) root).1 Δ hΔ

end Family

/-! ## The family with the seams -/

variable {Cat K r}

/-- **The variables of the disc of the node `root` of the family with the seams satisfy `DLeaf`**: keyed by their keys
(`Record.discKeys'` with `rotDiscKeysS` and the counters `seamCtrA`, `seamCtrI`), none with the key of the reader of
a transport, and the variable with the key `.trans i s m` reading the current of `TransLeafD`. -/
theorem discDLeaf_root' (cands : Bool → List Letter) (root : ℕ) (Δ : Disc Letter (Section14Composite.Piece P))
    (hΔ : Record.discAt' Cat (Record.discLeg Cat K r) cands K r root = some Δ) :
    List.Forall₂ (DLeaf Cat K r)
      (Record.discKeys' Cat K cands r
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI) root)
      (plusVarLeaves (flatten Cat r.program (Δ.term (plusKinds Cat r.program)))) :=
  discRel_root (Record.gapPlan Cat K r) (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K))
    (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI)
    (fun key x h ha => ⟨h, by cases key <;> trivial⟩)
    (fun i tR tL j k => by unfold rotMapDisc'; rfl)
    (fun i tR tL j k Δj Δ ksJ hi hJ hΔ => rotDiscKeysS_dleaf Cat K r cands i tR tL j k Δj Δ ksJ hi hJ hΔ)
    root Δ hΔ

end SymPlGH.Paper.Section14Record
