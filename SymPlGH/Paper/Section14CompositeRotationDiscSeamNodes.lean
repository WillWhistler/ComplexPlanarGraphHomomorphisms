module

public import SymPlGH.Paper.Section14CompositeRotationDiscSeamRel

@[expose] public section

/-!
# The family of discs with the seams has the seams inserted into the family (Section 14.10, Lemma 14.43)

Node by node, the parts of the family with the seams at the maps of rotated forms (`partsFrom'`) are those of the family
(`partsFrom`) with seams inserted (`NodeRel`): the discs and the constructions (C1) are related by `SeamRel`, the local
tensors in their ports are equal. Every construction of the parts of a node keeps the relation (`nodeParts_rel`), and at a
map of a rotated form the disc with the seams is related to the disc where the wires of the seams exist
(`rotMapDisc'_rel`). So the disc of every node with the seams has the seams inserted into its disc
(`discAt'_rel`).
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The parts of a node with seams inserted into those of another**: the discs and the constructions (C1) related,
where defined on both sides, and the local tensors in their ports equal. -/
def NodeRel (np' np : NodeParts P) : Prop :=
  Option.Rel (SeamRelP Cat ws leg) np'.disc np.disc ∧
    Option.Rel (BodyRel (plusKinds Cat ws) (SeamTerm Cat ws leg)) np'.body np.body ∧ np'.port = np.port

variable {Cat ws leg}

theorem orel_elim {α β : Type} {R : α → β → Prop} {x' : Option α} {x : Option β} (h : Option.Rel R x' x) :
    (x' = none ∧ x = none) ∨ ∃ a' a, x' = some a' ∧ x = some a ∧ R a' a := by
  cases h with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some h => exact Or.inr ⟨_, _, rfl, rfl, h⟩

theorem orel_bind2 {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {T' : Type} {T : Type}
    {U : T' → T → Prop} {x' : Option α} {x : Option β} {y' : Option γ} {y : Option δ}
    (hx : Option.Rel R x' x) (hy : Option.Rel S y' y) {f : α → γ → T'} {g : β → δ → T}
    (hfg : ∀ a' a b' b, R a' a → S b' b → U (f a' b') (g a b)) :
    Option.Rel U (x'.bind fun a => y'.map (f a)) (x.bind fun a => y.map (g a)) := by
  cases hx with
  | none => exact .none
  | some ha => cases hy with
    | none => exact .none
    | some hb => exact .some (hfg _ _ _ _ ha hb)

theorem orel_map {α β γ δ : Type} {R : α → β → Prop} {U : γ → δ → Prop} {x' : Option α} {x : Option β}
    (hx : Option.Rel R x' x) {f : α → γ} {g : β → δ} (hfg : ∀ a' a, R a' a → U (f a') (g a)) :
    Option.Rel U (x'.map f) (x.map g) := by
  cases hx with
  | none => exact .none
  | some ha => exact .some (hfg _ _ ha)

theorem BodyRel.append {K : Kinds Letter (Piece P)} {Q : Term Letter (Piece P) → Prop} :
    ∀ {a' a b' b : Body Letter (Piece P)}, BodyRel K Q a' a → BodyRel K Q b' b → BodyRel K Q (a'.append b') (a.append b)
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .disc hd r, hb => .disc hd (BodyRel.append r hb)
  | _, _, _, _, .leg w r, hb => .leg w (BodyRel.append r hb)

theorem nodeRel_refl (np : NodeParts P) : NodeRel Cat ws leg np np := by
  refine ⟨?_, ?_, rfl⟩
  · cases np.disc with
    | none => exact .none
    | some d => exact .some (SeamRel.refl d)
  · cases np.body with
    | none => exact .none
    | some b => exact .some (BodyRel.refl b)

theorem nodeRel_discParts {Δ' Δ : Disc Letter (Piece P)} (h : SeamRelP Cat ws leg Δ' Δ) :
    NodeRel Cat ws leg (discParts Δ') (discParts Δ) :=
  ⟨.some h, .some (.disc h .nil), rfl⟩

theorem nodeRel_none : NodeRel Cat ws leg (⟨none, none, none⟩ : NodeParts P) ⟨none, none, none⟩ :=
  ⟨.none, .none, rfl⟩

theorem wrapItems_rel : ∀ {Δ' Δ : Disc Letter (Piece P)} (items : List Item), SeamRelP Cat ws leg Δ' Δ →
    SeamRelP Cat ws leg (wrapItems Cat ws Δ' items) (wrapItems Cat ws Δ items)
  | _, _, [], h => h
  | _, _, _ :: rest, h => wrapItems_rel rest (.wrap _ _ _ h)

theorem compParts_rel {na' na nm' nm : NodeParts P} (ha : NodeRel Cat ws leg na' na) (hm : NodeRel Cat ws leg nm' nm) :
    NodeRel Cat ws leg (compParts Cat ws na' nm') (compParts Cat ws na nm) := by
  unfold compParts
  rw [ha.2.2]
  obtain ⟨-, hb, -⟩ := hm
  cases hp : na.port with
  | none => exact nodeRel_none
  | some l =>
      rcases orel_elim hb with ⟨h1, h2⟩ | ⟨b', b, h1, h2, hb⟩
      · simp only [h1, h2]; exact nodeRel_none
      · simp only [h1, h2]
        split_ifs
        · exact nodeRel_discParts (.local _ _ hb)
        · exact nodeRel_none

theorem regroupParts_rel {na' na nb' nb : NodeParts P} (ha : NodeRel Cat ws leg na' na)
    (hb : NodeRel Cat ws leg nb' nb) (T : Option (List Item)) :
    NodeRel Cat ws leg (regroupParts Cat ws na' nb' T) (regroupParts Cat ws na nb T) := by
  have hc := compParts_rel ha hb
  unfold regroupParts
  rw [hb.2.2]
  obtain ⟨hd, -, -⟩ := ha
  rcases orel_elim hd with ⟨h1, h2⟩ | ⟨Δ', Δ, h1, h2, hd⟩
  · simp only [h1, h2]; exact hc
  · simp only [h1, h2]
    cases nb.port with
      | none => exact hc
      | some t =>
          cases T with
          | none => exact hc
          | some T =>
              dsimp only
              have hg : GapsOK Cat ws Δ' T ↔ GapsOK Cat ws Δ T :=
                forall_congr' fun c₁ => forall_congr' fun c₂ => imp_congr_right fun _ =>
                  SeamRel.placeable_iff hd _
              split_ifs with h1 h2 h2
              · exact nodeRel_discParts hd
              · exact absurd ⟨h1.1, hg.1 h1.2⟩ h2
              · exact absurd ⟨h2.1, hg.2 h2.2⟩ h1
              · exact hc

variable (cands : Bool → List Letter)

/-- **The parts of a node other than a map of a rotated form keep the relation**, from related parts of the earlier
nodes. -/
theorem nodeParts_rel' (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    {env' env : ℕ → NodeParts P} (h : ∀ j, NodeRel Cat ws leg (env' j) (env j)) (i : ℕ) (e : ENode)
    (he : ∀ tR tL j k, e ≠ .rotMap tR tL j k) :
    NodeRel Cat ws leg (nodeParts Cat ws leg K legs G env' i e) (nodeParts Cat ws leg K legs G env i e) := by
  cases e with
  | rotMap tR tL j k => exact absurd rfl (he tR tL j k)
  | fixed t s g => exact nodeRel_refl _
  | fixedMap t s g => exact nodeRel_refl _
  | cup p => exact nodeRel_refl _
  | ident p => exact nodeRel_refl _
  | transport p w inv => exact nodeRel_refl _
  | detached t w => exact nodeRel_refl _
  | juxt a b =>
      refine ⟨orel_bind2 (h a).1 (h b).1 fun a' a b' b ha hb => ?_, orel_bind2 (h a).2.1 (h b).2.1
        fun a' a b' b ha hb => BodyRel.append ha hb, rfl⟩
      rw [SeamRel.port ha, SeamRel.port hb]
      exact .local _ _ (.disc ha (.disc hb .nil))
  | mtensor a b =>
      refine ⟨orel_bind2 (h a).1 (h b).1 fun a' a b' b ha hb => ?_, orel_bind2 (h a).2.1 (h b).2.1
        fun a' a b' b ha hb => BodyRel.append ha hb, ?_⟩
      · rw [SeamRel.port ha, SeamRel.port hb]
        exact .local _ _ (.disc ha (.disc hb .nil))
      · simp only [nodeParts, (h a).2.2, (h b).2.2]
  | placeCup p a n =>
      simp only [nodeParts]
      cases (legs a).bind fun la => splitItems ws n la.2 with
      | none => exact nodeRel_none
      | some c =>
          refine ⟨orel_map (h a).1 fun _ _ hd => SeamRel.insertCups hd _ _,
            orel_map (h a).1 fun _ _ hd => .disc (SeamRel.insertCups hd _ _) .nil, ?_⟩
          simp only [(h a).2.2]
  | rotate a k =>
      simp only [nodeParts]
      rcases orel_elim (h a).1 with ⟨h1, h2⟩ | ⟨Δ', Δ, h1, h2, hd⟩
      · simp only [h1, h2]; exact nodeRel_none
      · simp only [h1, h2]
        cases (legs a).bind fun la => splitItems ws k la.2 with
        | none => exact nodeRel_none
        | some c => exact nodeRel_discParts (.pairing _ _ _ _ (wrapItems_rel _ hd))
  | close a n p =>
      simp only [nodeParts]
      rcases orel_elim (h a).1 with ⟨h1, h2⟩ | ⟨Δ', Δ, h1, h2, hd⟩
      · simp only [h1, h2]; exact nodeRel_none
      · simp only [h1, h2]
        cases (legs a).bind fun la => (splitItems ws n la.2).bind fun c =>
            (splitItems ws (2 * (ws.word p).length) c.2).map fun d => (c, d) with
        | none => exact nodeRel_none
        | some cd => exact nodeRel_discParts (.pairing _ _ _ _ hd)
  | apply m a => exact compParts_rel (h a) (h m)
  | mcomp a b => exact regroupParts_rel (h a) (h b) _
  | scalar c a => exact h a
  | bend a n =>
      simp only [nodeParts]
      rcases orel_elim (h a).1 with ⟨h1, h2⟩ | ⟨Δ', Δ, h1, h2, hd⟩
      · simp only [h1, h2]; exact nodeRel_none
      · simp only [h1, h2]
        cases (legs a).bind fun la => splitItems ws n la.1 with
        | none => exact nodeRel_none
        | some c => exact nodeRel_discParts (.local _ _ (.leg _ (.disc hd .nil)))

/-- **The parts of a node keep the relation**: from related parts of the earlier nodes, and, at a map of a rotated form,
a rule `rmd` that relates the discs of the maps of rotated forms from related discs of the maps of their forms, the
parts of the node with the rule are related to its parts. -/
theorem nodeParts_rel (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P)))
    (hrmd : ∀ dJ' dJ, Option.Rel (SeamRelP Cat ws leg) dJ' dJ → ∀ i tR tL j k,
      Option.Rel (SeamRelP Cat ws leg) (rmd dJ' i tR tL j k) (rotMapDisc Cat ws leg K legs dJ i tR tL j k))
    {env' env : ℕ → NodeParts P} (h : ∀ j, NodeRel Cat ws leg (env' j) (env j)) (i : ℕ) (e : ENode) :
    NodeRel Cat ws leg (nodePartsWith Cat ws leg K legs G rmd env' i e) (nodeParts Cat ws leg K legs G env i e) := by
  by_cases hr : ∀ tR tL j k, e ≠ .rotMap tR tL j k
  · rw [nodePartsWith_of_ne Cat ws leg K legs G rmd env' i e hr]
    exact nodeParts_rel' K legs G h i e hr
  simp only [not_forall, not_not] at hr
  obtain ⟨tR, tL, j, k, rfl⟩ := hr
  rw [nodePartsWith_rotMap]
  simp only [nodeParts]
  rcases orel_elim (hrmd _ _ (h j).1 i tR tL j k) with ⟨h1, h2⟩ | ⟨Δ', Δ, h1, h2, hd⟩
  · simp only [h1, h2]; exact nodeRel_none
  · simp only [h1, h2]; exact nodeRel_discParts hd

/-- **The family with a rule keeps the relation**, from related earlier parts. -/
theorem partsFromWith_rel (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P)))
    (hrmd : ∀ dJ' dJ, Option.Rel (SeamRelP Cat ws leg) dJ' dJ → ∀ i tR tL j k,
      Option.Rel (SeamRelP Cat ws leg) (rmd dJ' i tR tL j k) (rotMapDisc Cat ws leg K legs dJ i tR tL j k)) :
    ∀ (i : ℕ) {acc' acc : List (NodeParts P)} (es : List ENode), List.Forall₂ (NodeRel Cat ws leg) acc' acc →
      List.Forall₂ (NodeRel Cat ws leg) (partsFromWith Cat ws leg K legs G rmd i acc' es)
        (partsFrom Cat ws leg K legs G i acc es)
  | _, _, _, [], h => h
  | i, acc', acc, e :: rest, h => by
      rw [partsFromWith, partsFrom]
      refine partsFromWith_rel K legs G rmd hrmd (i + 1) rest (List.rel_append h (.cons ?_ .nil))
      refine nodeParts_rel K legs G rmd hrmd (fun j => ?_) i e
      rcases Nat.lt_or_ge j acc.length with hj | hj
      · rw [List.getD_eq_getElem _ _ (h.length_eq ▸ hj), List.getD_eq_getElem _ _ hj]
        simpa using h.get (i := j) (h.length_eq ▸ hj) hj
      · rw [List.getD_eq_default _ _ (h.length_eq ▸ hj), List.getD_eq_default _ _ hj]
        exact nodeRel_none

/-- **The disc of every node with the seams has the seams inserted into its disc**, and is defined exactly where the
disc is, where the wires of the seams exist. -/
theorem discAt'_rel (K : RecordKit) (r : Record) (hS : SeamWiresExist Cat r.program cands) (i : ℕ) :
    Option.Rel (SeamRelP Cat r.program leg) (Record.discAt' Cat leg cands K r i) (Record.discAt Cat leg K r i) := by
  have hF := partsFromWith_rel (Cat := Cat) (ws := r.program) (leg := leg) K (r.exprLegs K) (Record.gapPlan Cat K r)
    (rotMapDisc' Cat r.program leg cands K (r.exprLegs K))
    (fun dJ' dJ h i tR tL j k => rotMapDisc'_rel Cat r.program leg cands hS K (r.exprLegs K) h i tR tL j k)
    0 r.exprs List.Forall₂.nil
  unfold Record.discAt' Record.discAt
  rcases Nat.lt_or_ge i (partsFrom Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r) 0 [] r.exprs).length
    with hi | hi
  · rw [List.getD_eq_getElem _ _ (hF.length_eq ▸ hi), List.getD_eq_getElem _ _ hi]
    simpa using (hF.get (i := i) (hF.length_eq ▸ hi) hi).1
  · rw [List.getD_eq_default _ _ (hF.length_eq ▸ hi), List.getD_eq_default _ _ hi]
    exact .none

end SymPlGH.Paper.Section14Composite
