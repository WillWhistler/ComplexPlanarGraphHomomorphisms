module

public import SymPlGH.Paper.Section14PlusSeamRotSafe

/-!
# Every pairing of the family with the seams is on old letters (proof of Lemma 14.36)

Every pairing that the construction of the family makes pairs old letters: the pairing of a rotation and of a
closing pairs the letters of nodes of the program, and the pairing of the disc of the map of a rotated form pairs the
dual of the ports of nodes of the program; a detached tree has no pairing, the colour cap of a readout lying inside
its local tensor. So no pairing of the family is a capped pairing of a colour readout: the readout marker is false at
every disc of the family.

* `Disc.OldPairs`, `Body.OldPairs`: every pairing pairs letters satisfying `Q`;
* `Record.partsAtWith_oldPairs`: **the invariant at every node** of the family with a rule for the maps of rotated
  forms that keeps it; `Record.partsAt'_oldPairs`: at the family with the seams;
* `readCapLeaf_eq_false_of_mem_plusDiscList`: every listed disc of a disc with old pairings is unmarked.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

section Generic

variable {W A : Type} (Q : W → Prop)

mutual
/-- **Every pairing of a disc pairs letters satisfying `Q`.** -/
def Disc.OldPairs : Disc W A → Prop
  | .local _ _ b => Body.OldPairs b
  | .wrap _ _ _ d => Disc.OldPairs d
  | .bend _ => True
  | .pairing d _ Y _ _ => Disc.OldPairs d ∧ ∀ a ∈ Y, Q a
  | .bendFront _ d _ => Disc.OldPairs d

/-- The invariant through the discs of a construction (C1). -/
def Body.OldPairs : Body W A → Prop
  | .nil => True
  | .disc d r => Disc.OldPairs d ∧ Body.OldPairs r
  | .leg _ r => Body.OldPairs r
end

theorem Body.oldPairs_append : ∀ a b : Body W A, Body.OldPairs Q a → Body.OldPairs Q b → Body.OldPairs Q (a.append b)
  | .nil, _, _, hb => hb
  | .disc _ r, b, ha, hb => by
    rw [Body.OldPairs] at ha
    rw [Body.append, Body.OldPairs]
    exact ⟨ha.1, Body.oldPairs_append r b ha.2 hb⟩
  | .leg _ r, b, ha, hb => by
    rw [Body.OldPairs] at ha
    rw [Body.append, Body.OldPairs]
    exact Body.oldPairs_append r b ha hb

mutual
/-- **The invariant holds at every disc of the family of a disc.** -/
theorem oldPairs_of_mem_family :
    ∀ (Δ : Disc W A), Δ.OldPairs Q → ∀ e ∈ Δ.family, e.1.OldPairs Q
  | .local p none b, h, e, he => by
      simp only [Disc.family, List.mem_cons] at he
      rcases he with rfl | he
      · exact h
      · exact oldPairs_of_mem_bodyFamily b h e he
  | .local p (some l) b, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact oldPairs_of_mem_bodyFamily b h e' he'
  | .wrap p X chi d, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact oldPairs_of_mem_family d h e' he'
  | .bend x, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact h
  | .pairing d L Y R pp, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact oldPairs_of_mem_family d h.1 e' he'
  | .bendFront q d x, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact oldPairs_of_mem_family d h e' he'

theorem oldPairs_of_mem_bodyFamily :
    ∀ (b : Body W A), b.OldPairs Q → ∀ e ∈ b.family, e.1.OldPairs Q
  | .nil, _, e, he => by simp [Body.family] at he
  | .disc d r, h, e, he => by
      simp only [Body.family, List.mem_append, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
      · exact oldPairs_of_mem_family d h.1 e' he'
      · exact oldPairs_of_mem_bodyFamily r h.2 e' he'
  | .leg w r, h, e, he => by
      simp only [Body.family, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact oldPairs_of_mem_bodyFamily r h e' he'
end

section Leaf

variable [DecidablePred Q]

/-- **A disc with old pairings is not marked by the readout test.** -/
theorem readCapLeaf_eq_false_of_oldPairs {Δ : Disc W A} (h : Δ.OldPairs Q) : readCapLeaf Q Δ = false := by
  cases Δ with
  | pairing d L Y R pp =>
      have hY : ∀ a ∈ Y, Q a := h.2
      simp only [readCapLeaf, Bool.not_eq_false', List.all_eq_true, decide_eq_true_eq]
      exact hY
  | _ => rfl

/-- **Every listed disc of a disc with old pairings is unmarked by the readout test**, at every station. -/
theorem readCapLeaf_eq_false_of_mem_plusDiscList {Ω : Type} {Δ : Disc W A}
    {stations : Disc W A → List Step → List Ω} (h : Δ.OldPairs Q) {leaf : Disc W A → Bool}
    {e : Disc W A × List Step × Ω} (he : e ∈ plusDiscList Δ leaf stations) :
    readCapLeaf Q e.1 = false :=
  readCapLeaf_eq_false_of_oldPairs Q
    (oldPairs_of_mem_family Q Δ h (e.1, e.2.1)
      (mem_family_of_mem_discPruned leaf Δ _ (mem_plusDiscList.mp he).1))

end Leaf

variable (K : Kinds W A)

mutual
/-- Cup insertion keeps the pairings and their letters. -/
theorem Disc.oldPairs_insertCup :
    ∀ (Δ : Disc W A) (n : ℕ) (X : List W), Disc.OldPairs Q Δ → Disc.OldPairs Q (Disc.insertCup K Δ n X)
  | .local p lam b, n, X, h => by
      rw [Disc.OldPairs] at h
      unfold Disc.insertCup
      split_ifs <;> simp only [Disc.OldPairs, Body.OldPairs, true_and, and_true]
      · exact h
      · exact h
      · exact Body.oldPairs_insertCup b n X h
  | .wrap p Y chi d, n, X, h => by
      rw [Disc.OldPairs] at h
      unfold Disc.insertCup
      split_ifs <;> simp only [Disc.OldPairs, Body.OldPairs, true_and, and_true]
      · exact h
      · exact h
      · exact Disc.oldPairs_insertCup d _ X h
  | .bend Y, n, X, _ => by
      unfold Disc.insertCup
      split_ifs <;> simp [Disc.OldPairs, Body.OldPairs]
  | .pairing d L Y R pp, n, X, h => by
      rw [Disc.OldPairs] at h
      unfold Disc.insertCup
      split_ifs <;> simp only [Disc.OldPairs, Body.OldPairs, true_and, and_true]
      · exact h
      · exact h
      · exact ⟨Disc.oldPairs_insertCup d n X h.1, h.2⟩
      · exact ⟨Disc.oldPairs_insertCup d _ X h.1, h.2⟩
  | .bendFront q d Y, n, X, h => by
      rw [Disc.OldPairs] at h
      unfold Disc.insertCup
      split_ifs <;> simp only [Disc.OldPairs, Body.OldPairs, true_and, and_true]
      · exact h
      · exact h
      · exact Disc.oldPairs_insertCup d n X h

/-- Cup insertion keeps the pairings throughout a body. -/
theorem Body.oldPairs_insertCup :
    ∀ (b : Body W A) (n : ℕ) (X : List W), Body.OldPairs Q b → Body.OldPairs Q (Body.insertCup K b n X)
  | .nil, _, X, _ => by simp [Body.insertCup, Body.OldPairs, Disc.OldPairs]
  | .disc d r, n, X, h => by
      rw [Body.OldPairs] at h
      unfold Body.insertCup
      split_ifs <;> rw [Body.OldPairs]
      · exact ⟨Disc.oldPairs_insertCup d n X h.1, h.2⟩
      · exact ⟨h.1, Body.oldPairs_insertCup r _ X h.2⟩
  | .leg w r, n, X, h => by
      rw [Body.OldPairs] at h
      unfold Body.insertCup
      split_ifs <;> simp only [Body.OldPairs, Disc.OldPairs, true_and]
      · exact h
      · exact Body.oldPairs_insertCup r _ X h
end

theorem Disc.oldPairs_insertCups :
    ∀ (Δ : Disc W A) (n : ℕ) (Xs : List (List W)), Disc.OldPairs Q Δ → Disc.OldPairs Q (Disc.insertCups K Δ n Xs)
  | _, _, [], h => h
  | Δ, n, X :: Xs, h => Disc.oldPairs_insertCups _ _ Xs (Disc.oldPairs_insertCup Q K Δ n X h)

end Generic

section Parts

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (Q : Letter → Prop)

theorem oldPairs_wrapItems : ∀ (Δ : Disc Letter (Piece P)) (l : List Item),
    Disc.OldPairs Q Δ → Disc.OldPairs Q (wrapItems Cat ws Δ l)
  | _, [], h => h
  | Δ, _ :: rest, h => oldPairs_wrapItems _ rest (by rw [Disc.OldPairs]; exact h)

/-- The invariant at the parts of a node. -/
def NodeParts.OldPairs (np : NodeParts P) : Prop :=
  (∀ Δ, np.disc = some Δ → Disc.OldPairs Q Δ) ∧ (∀ b, np.body = some b → Body.OldPairs Q b)

variable {Q}

theorem oldPairs_of_disc {np : NodeParts P} {Δ : Disc Letter (Piece P)} (hd : np.disc = some Δ)
    (hb : np.body = some (.disc Δ .nil)) (h : Disc.OldPairs Q Δ) : NodeParts.OldPairs Q np := by
  refine ⟨fun Δ' e => ?_, fun b e => ?_⟩
  · rw [hd] at e
    cases e
    exact h
  · rw [hb] at e
    cases e
    rw [Body.OldPairs, Body.OldPairs]
    exact ⟨h, trivial⟩

variable (Q)

theorem oldPairs_compParts {na nm : NodeParts P} (hm : ∀ b, nm.body = some b → Body.OldPairs Q b) :
    NodeParts.OldPairs Q (compParts Cat ws na nm) := by
  unfold compParts
  split
  · rename_i l b hl hb
    split_ifs
    · apply oldPairs_of_disc rfl rfl
      rw [Disc.OldPairs]
      exact hm b hb
    · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩

theorem oldPairs_regroupParts {na nb : NodeParts P} {Ts : Option (List Item)}
    (ha : ∀ Δ, na.disc = some Δ → Disc.OldPairs Q Δ) (hb : ∀ b, nb.body = some b → Body.OldPairs Q b) :
    NodeParts.OldPairs Q (regroupParts Cat ws na nb Ts) := by
  unfold regroupParts
  rcases hd : na.disc with _ | Δ <;> rcases hp : nb.port with _ | t <;> rcases Ts with _ | Ts <;>
    simp only <;> try exact oldPairs_compParts Cat ws Q hb
  split_ifs
  · exact oldPairs_of_disc rfl rfl (ha Δ hd)
  · exact oldPairs_compParts Cat ws Q hb

theorem oldPairs_crossWraps (s : Bool) :
    ∀ (rs : List (ℕ × Bool)) (Δ : Disc Letter (Piece P)), Disc.OldPairs Q Δ →
      Disc.OldPairs Q (crossWraps Cat ws s rs Δ)
  | [], _, hΔ => hΔ
  | _ :: rs, Δ, hΔ => oldPairs_crossWraps s rs Δ hΔ

/-- A listed readout has no pairing: its colour cap is inside its local tensor. -/
theorem oldPairs_readDisc0 (s : Bool) (k p : ℕ) (e : CExpr P.R.signature) :
    Disc.OldPairs Q (readDisc0 Cat ws s k p e) := by
  simp [readDisc0, Disc.OldPairs, Body.OldPairs]

theorem oldPairs_detRead (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (G : List ℕ) (Δ : Disc Letter (Piece P)), detRead Cat ws leg i s k d p j G = some Δ →
      Disc.OldPairs Q Δ
  | 0, p, j, G, Δ, hΔ => by
      simp only [detRead, Option.map_eq_some_iff] at hΔ
      obtain ⟨e, -, rfl⟩ := hΔ
      exact oldPairs_readDisc0 Cat ws Q s k p e
  | d + 1, p, j, G, Δ, hΔ => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
      obtain ⟨xz, -, D', hD', rfl⟩ := hΔ
      exact oldPairs_crossWraps Cat ws Q s _ _ (oldPairs_detRead leg i s k d xz.2 j _ D' hD')

mutual
/-- A detached subtree has no pairing. -/
theorem oldPairs_detTree (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (Δ : Disc Letter (Piece P)) (j' : ℕ),
      detTree Cat ws leg i s t j G = some (Δ, j') → Disc.OldPairs Q Δ
  | .equality cs, j, G, Δ, j', hΔ => by
      simp only [detTree] at hΔ
      exact oldPairs_detForest leg i s cs j G Δ j' hΔ
  | .crossing _ p inv c, j, G, Δ, j', hΔ => by
      simp only [detTree, Option.map_eq_some_iff] at hΔ
      obtain ⟨dc, hdc, hdd⟩ := hΔ
      obtain ⟨rfl, -⟩ := Prod.mk.inj hdd
      exact oldPairs_crossWraps Cat ws Q s _ _ (oldPairs_detTree leg i s c j _ dc.1 dc.2 hdc)
  | .readout _ k p d, j, G, Δ, j', hΔ => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hΔ
      obtain ⟨D', hD', rfl, -⟩ := hΔ
      exact oldPairs_detRead Cat ws Q leg i s k d p j G D' hD'
  | .corner _, j, G, Δ, j', hΔ => by simp [detTree] at hΔ

theorem oldPairs_detForest (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (Δ : Disc Letter (Piece P)) (j' : ℕ),
      detForest Cat ws leg i s cs j G = some (Δ, j') → Disc.OldPairs Q Δ
  | .nil, j, G, Δ, j', hΔ => by simp [detForest] at hΔ
  | .cons t .nil, j, G, Δ, j', hΔ => by
      simp only [detForest] at hΔ
      exact oldPairs_detTree leg i s t j G Δ j' hΔ
  | .cons t (.cons t' rest), j, G, Δ, j', hΔ => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
      obtain ⟨dup, -, tj, htj, rj, hrj, hDD⟩ := hΔ
      obtain ⟨rfl, -⟩ := Prod.mk.inj hDD
      exact ⟨oldPairs_detForest leg i s (.cons t' rest) tj.2 G rj.1 rj.2 hrj,
        oldPairs_detTree leg i s t (j + 1) _ tj.1 tj.2 htj, trivial⟩
end

/-- **A detached tree has no pairing.** -/
theorem oldPairs_detached (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) {m : Letter}
    {t : RTree} {G : List ℕ} {Δ : Disc Letter (Piece P)} (hΔ : detachedDisc Cat ws leg i m t G = some Δ) :
    Disc.OldPairs Q Δ := by
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
  obtain ⟨incl, -, one, -, dt, hdt, two, -, rfl⟩ := hΔ
  exact ⟨oldPairs_detTree Cat ws Q leg i _ t 2 G dt.1 dt.2 hdt, trivial⟩

theorem oldPairs_layer {p : Word} {t : Term Letter (Piece P)} {Δ : Disc Letter (Piece P)}
    (h : Disc.OldPairs Q Δ) : Disc.OldPairs Q (.local p (some t) (.disc Δ .nil)) :=
  ⟨h, trivial⟩

theorem oldPairs_seamDisc (oR oL : Option (RotSide P)) (ss : Option (RotSide P) × Option (RotSide P))
    {Δ : Disc Letter (Piece P)} (h : Disc.OldPairs Q Δ) : Disc.OldPairs Q (seamDisc Cat oR oL ss Δ) := by
  obtain ⟨sR, sL⟩ := ss
  cases sR <;> cases sL <;>
    simp only [seamDisc, adjL, inclL, seamAdjR, seamInclR, Disc.OldPairs, Body.OldPairs, and_true] <;> exact h

theorem oldPairs_rotWraps' (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} (h : Disc.OldPairs Q Δ) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (L : List (ℕ × Bool)),
      Disc.OldPairs Q (rotWraps' Cat ws oR oL ss L Δ)
  | _, [] => h
  | _, [_] => h
  | ss, _ :: q' :: rest => by
      rw [rotWraps']
      exact oldPairs_seamDisc Cat Q oR oL _ (oldPairs_rotWraps' oR oL h ss.tail (q' :: rest))

/-- **The disc of a rotation with the seams adds one pairing**, on the dual of its initial port word. -/
theorem oldPairs_rotDisc' (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) (dJ : Disc Letter (Piece P)) (hJ : Disc.OldPairs Q dJ)
    (hQ : ∀ a ∈ WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)), Q a) :
    Disc.OldPairs Q (rotDisc' Cat ws oR oL ss c₁ c₂ dJ) := by
  unfold rotDisc'
  refine ⟨?_, hQ⟩
  have hR : Disc.OldPairs Q (adjR Cat oR oL dJ) := by
    cases oR with
    | none => exact hJ
    | some sp => exact oldPairs_layer Q hJ
  have hL : Disc.OldPairs Q (adjL Cat oR oL (adjR Cat oR oL dJ)) := by
    cases oL with
    | none => exact hR
    | some sp => exact oldPairs_layer Q hR
  have hW := oldPairs_rotWraps' Cat ws Q oR oL hL ss (rotPorts Cat ws c₁)
  have hIL : Disc.OldPairs Q (inclL Cat oR oL (rotWraps' Cat ws oR oL ss (rotPorts Cat ws c₁)
      (adjL Cat oR oL (adjR Cat oR oL dJ)))) := by
    cases oL with
    | none => exact hW
    | some sp => exact oldPairs_layer Q hW
  cases oR with
  | none => exact hIL
  | some sp => exact oldPairs_layer Q hIL

/-- **The disc of the map of a rotated form with the seams keeps the invariant**, the node test supplying the
hypothesis on its paired word. -/
theorem rotMap'_oldPairs (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
    {K : RecordKit} {legs : ℕ → Option (List Item × List Item)}
    {dJ : Option (Disc Letter (Piece P))} {i tR tL j k : ℕ} {Δ : Disc Letter (Piece P)}
    (hQ : ∀ c : List Item, c.all (itemIsNode ws) = true →
      ∀ a ∈ WordNode.dualWord (Cat.pws ws (Cat.ports ws c)), Q a)
    (hΔ : rotMapDisc' Cat ws leg cands K legs dJ i tR tL j k = some Δ)
    (hJ : ∀ Δ', dJ = some Δ' → Disc.OldPairs Q Δ') :
    Disc.OldPairs Q Δ := by
  obtain ⟨dJ', lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, ss, rfl, -, -, -, -, -, -, -, -, hn, -, -, -, rfl⟩ :=
    rotMapDisc'_eq_some Cat ws leg cands hΔ
  exact oldPairs_rotDisc' Cat ws Q oR oL ss cJ.1 cJ.2 dJ' (hJ dJ' rfl) (hQ cJ.1 hn)

end Parts

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {K : RecordKit} {r : Record}

set_option maxHeartbeats 1800000 in
/-- **Every pairing of every node of the family with the rule `rmd` is on old letters**, where the rule keeps it. -/
theorem Record.partsAtWith_oldPairs (hw : Cat.WiresOld) (ht : r.WellTyped K) (rmd : RotRule P)
    (hrmd : ∀ (dJ : Option (Disc Letter (Piece P))) (i tR tL j k : ℕ) (Δ : Disc Letter (Piece P)),
      rmd dJ i tR tL j k = some Δ →
      (∀ Δ', dJ = some Δ' → Disc.OldPairs (fun a : Letter => a.1 ∈ Cat.oldNames) Δ') →
      Disc.OldPairs (fun a : Letter => a.1 ∈ Cat.oldNames) Δ) :
    ∀ i, i < r.exprs.length →
      NodeParts.OldPairs (fun a : Letter => a.1 ∈ Cat.oldNames) (Record.partsAtWith Cat leg K r rmd i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  let Q : Letter → Prop := fun a => a.1 ∈ Cat.oldNames
  have env : ∀ a, NodeParts.OldPairs Q
      (if a < i then Record.partsAtWith Cat leg K r rmd a else ⟨none, none, none⟩) := by
    intro a
    split
    · next h => exact ih a h (lt_trans h hi)
    · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  have hnil : NodeParts.OldPairs Q (⟨none, none, none⟩ : NodeParts P) :=
    ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  rw [partsAtWith_eq Cat leg K r rmd i hi]
  generalize r.exprs[i] = e
  cases e with
  | fixed t s g | fixedMap t s g =>
    simp only [nodePartsWith, nodeParts]
    split
    · apply oldPairs_of_disc rfl rfl
      simp [Disc.OldPairs, Body.OldPairs]
    · exact hnil
  | cup p | ident p =>
    simp [nodePartsWith, nodeParts, NodeParts.OldPairs, Disc.OldPairs, Body.OldPairs]
  | scalar _ a => exact env a
  | juxt a b | mtensor a b =>
    refine ⟨fun Δ e => ?_, fun bb e => ?_⟩
    · simp only [nodePartsWith, nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨da, hda, db, hdb, rfl⟩ := e
      simp only [Disc.OldPairs, Body.OldPairs]
      exact ⟨(env a).1 da hda, (env b).1 db hdb, trivial⟩
    · simp only [nodePartsWith, nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨ba, hba, bb', hbb, rfl⟩ := e
      exact Body.oldPairs_append Q ba bb' ((env a).2 ba hba) ((env b).2 bb' hbb)
  | placeCup p a n =>
    simp only [nodePartsWith, nodeParts]
    split
    · refine ⟨fun Δ e => ?_, fun b e => ?_⟩
      · obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp e
        exact Disc.oldPairs_insertCups Q _ _ _ _ ((env a).1 da hda)
      · obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp e
        rw [Body.OldPairs, Body.OldPairs]
        exact ⟨Disc.oldPairs_insertCups Q _ _ _ _ ((env a).1 da hda), trivial⟩
    · exact hnil
  | rotate a k =>
    simp only [nodePartsWith, nodeParts]
    split
    · rename_i da c hda hc
      apply oldPairs_of_disc rfl rfl
      rw [Disc.OldPairs]
      exact ⟨oldPairs_wrapItems Cat r.program Q da c.1 ((env a).1 da hda), p36_old_turn Cat hw ht hc⟩
    · exact hnil
  | close a n p =>
    simp only [nodePartsWith, nodeParts]
    split
    · rename_i da c hda hc
      apply oldPairs_of_disc rfl rfl
      rw [Disc.OldPairs]
      exact ⟨(env a).1 da hda, p36_old_close Cat r.program hw p⟩
    · exact hnil
  | bend a k =>
    simp only [nodePartsWith, nodeParts]
    split
    · rename_i da c hda hc
      apply oldPairs_of_disc rfl rfl
      simp only [Disc.OldPairs, Body.OldPairs]
      exact ⟨(env a).1 da hda, trivial⟩
    · exact hnil
  | apply m a =>
    simp only [nodePartsWith, nodeParts]
    exact oldPairs_compParts Cat r.program Q (env m).2
  | mcomp a m =>
    simp only [nodePartsWith, nodeParts]
    exact oldPairs_regroupParts Cat r.program Q (env a).1 (env m).2
  | transport _ _ _ => exact hnil
  | detached t w =>
    simp only [nodePartsWith, nodeParts]
    split
    · split
      · next Δ hΔ =>
        exact oldPairs_of_disc rfl rfl (oldPairs_detached Cat r.program Q leg i hΔ)
      · exact hnil
    · exact hnil
  | rotMap tR tL j k =>
    simp only [nodePartsWith]
    split
    · next Δ hΔ =>
      exact oldPairs_of_disc rfl rfl (hrmd _ i tR tL j k Δ hΔ (env j).1)
    · exact hnil

/-- **Every pairing of every node of the family with the seams is on old letters.** -/
theorem Record.partsAt'_oldPairs (cands : Bool → List Letter) (hw : Cat.WiresOld) (ht : r.WellTyped K) :
    ∀ i, i < r.exprs.length →
      NodeParts.OldPairs (fun a : Letter => a.1 ∈ Cat.oldNames)
        (Record.partsAtWith Cat leg K r (rotMapDisc' Cat r.program leg cands K (r.exprLegs K)) i) :=
  Record.partsAtWith_oldPairs Cat leg hw ht _ fun _ _ _ _ _ _ _ hΔ hJ =>
    rotMap'_oldPairs Cat r.program _ leg cands (p36_old_rotDisc Cat r.program hw) hΔ hJ

end Record

end SymPlGH.Paper.Section14Composite
