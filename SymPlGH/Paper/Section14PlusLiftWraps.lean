module

public import SymPlGH.Paper.Section14PlusLiftNodes

/-!
# The keyed local tensors under wraps and cups placed in fronts (proof of Lemma 14.36)

A letter and its dual have inverse permutations, so a cup `W W^∨` has the permutation one, and the string of a node of
the program and the string of its leaves have the same permutation when its letters are listed. So:

* a rotation: in the expansion the disc sits left of the identity of the string `Y` of the rotated items, in the disc
  of the node it sits inside the wraps by the duals of the items, each wrap putting the dual of its string to the
  right; both contexts have the permutation of `Y` (`wrapItems_rel`, `liftParts_rotate`);
* a cup placed in a front (`Disc.insertCup`): the disc, its front and its right contexts keep their permutations
  (`ctxEq_insertCup`, `liftParts_placeCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} {Cat : PlusCatalogue P} {ws0 : WordProgram} {X : CompressedExpansion P.R.signature}
  {H : Type} [Group H] {σ : Fin P.R.letters → H} {F : PlusVarKey → Prop}
  {Nt : Fin P.R.signature.coupons → Prop}

set_option quotPrecheck false
set_option hygiene false

/-- The program of the expansion. -/
local notation "𝐖" => Cat.plusProgram ws0
/-- The kinds of the parts. -/
local notation "𝐊" => plusKinds Cat ws0

/-! ## Permutations of strings -/

section Perms

variable (hσ : ∀ a : Letter, σ (X.letterOf (a.1, !a.2)) = (σ (X.letterOf a))⁻¹)
include hσ

/-- **The dual of a string has the inverse permutation.** -/
theorem wordPerm_dualWord : ∀ w : Word,
    wordPerm σ ((WordNode.dualWord w).map X.letterOf) = (wordPerm σ (w.map X.letterOf))⁻¹
  | [] => by simp [WordNode.dualWord, wordPerm]
  | a :: w => by
      rw [dualWord_cons, List.map_append, wordPerm_append, wordPerm_dualWord w]
      simp [wordPerm, hσ, mul_inv_rev]

end Perms

theorem ctgt_identity (p : ℕ × Bool) : CExpr.ctgt X 𝐖 (.identity p) = (portWordAt 𝐖 p).map X.letterOf := rfl

/-- **The output word of the identity of a list of ports** is the string of the ports. -/
theorem ctgt_idPorts : ∀ ps : List (ℕ × Bool),
    CExpr.ctgt X 𝐖 (Cat.idPorts ws0 ps) = (ps.flatMap (portWordAt 𝐖)).map X.letterOf
  | [] => ctgt_idPorts_nil
  | [p] => by simp [PlusCatalogue.idPorts, CExpr.ctgt]
  | p :: q :: ps => by
      have ih := ctgt_idPorts (q :: ps)
      simp only [PlusCatalogue.idPorts] at ih ⊢
      simp only [CExpr.ctgt, ih, List.flatMap_cons, List.map_append]

/-- **A cup of a list of ports has an output word of permutation one.** -/
theorem wordPerm_ctgt_cupPorts (hσ : ∀ a : Letter, σ (X.letterOf (a.1, !a.2)) = (σ (X.letterOf a))⁻¹) :
    ∀ ps : List (ℕ × Bool), wordPerm σ (CExpr.ctgt X 𝐖 (Cat.cupPorts ws0 ps)) = 1
  | [] => by rw [show Cat.cupPorts ws0 [] = Cat.idPorts ws0 [] from rfl, ctgt_idPorts_nil]; rfl
  | [p] => by
      simp only [PlusCatalogue.cupPorts, CExpr.ctgt, List.map_append, wordPerm_append]
      rw [wordPerm_dualWord hσ, inv_mul_cancel]
  | p :: q :: ps => by
      have ih := wordPerm_ctgt_cupPorts hσ (q :: ps)
      simp only [PlusCatalogue.cupPorts] at ih ⊢
      simp only [CExpr.ctgt, wordPerm_append, ih, mul_one]
      rw [portWordAt_flip, wordPerm_dualWord hσ, inv_mul_cancel]

/-- **The output word of the identity of the leaves of a listed string** is the string. -/
theorem ctgt_idPorts_leafPorts {w : Word} (hw : Cat.Listed w) :
    CExpr.ctgt X 𝐖 (Cat.idPorts ws0 (Section14Composite.leafPorts Cat ws0 w)) = w.map X.letterOf := by
  rw [ctgt_idPorts]
  have := pws_leafPorts (Cat := Cat) (ws := ws0) w hw
  unfold PlusCatalogue.pws at this
  rw [this]

theorem discLetters_cons (it : Item) (rest : List Item) :
    discLetters Cat ws0 (it :: rest) = discLetters Cat ws0 [it] ++ discLetters Cat ws0 rest := by
  simp [discLetters, PlusCatalogue.pws, PlusCatalogue.ports, List.flatMap_cons]

/-! ## Rotations -/

/-- **The wraps of a disc by the duals of a list of items**: the keyed local tensors of the disc move by the permutation
of the string of the items. -/
theorem wrapItems_rel {x : CExpr P.R.signature} {k l : List PlusVarKey}
    (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps)) :
    ∀ (its : List Item) (Δ : Disc Letter (Section14Composite.Piece P)) (h : H),
      CtxLiftRel X 𝐖 σ F Nt h x k (flatten Cat ws0 (Disc.term 𝐊 Δ)) l →
        CtxLiftRel X 𝐖 σ F Nt (wordPerm σ ((discLetters Cat ws0 its).map X.letterOf) * h) x k
          (flatten Cat ws0 (Disc.term 𝐊 (wrapItems Cat ws0 Δ its))) l
  | [], Δ, h, H₀ => by simpa [wrapItems, discLetters, PlusCatalogue.pws, PlusCatalogue.ports, wordPerm] using H₀
  | it :: rest, Δ, h, H₀ => by
      have hL : Cat.Listed (discLetters Cat ws0 [it]) := hpws _
      have step : CtxLiftRel X 𝐖 σ F Nt (wordPerm σ ((discLetters Cat ws0 [it]).map X.letterOf) * h) x k
          (flatten Cat ws0 (Disc.term 𝐊 (.wrap [] (WordNode.dualWord (discLetters Cat ws0 [it]))
            (.ident (WordNode.dualWord (discLetters Cat ws0 [it]))) Δ))) l := by
        simp only [Disc.term, flatten]
        refine CtxLiftRel.compD_left (by simp [plusVarCount, pvc_idPorts, pvc_cupPorts, plusKinds])
          (CtxLiftRel.compD_left (by simp [plusVarCount, pvc_idPorts])
            (CtxLiftRel.tensorD_right (pvc_idPorts _) (CtxLiftRel.tensorD_left (pvc_idPorts _) ?_)))
        rw [dualStr_eq, dualWord_dualWord, ctgt_idPorts_leafPorts hL]
        exact H₀.congr (by group)
      have := wrapItems_rel hpws rest _ _ step
      rw [wrapItems, discLetters_cons, List.map_append, wordPerm_append, mul_assoc]
      exact this

/-- A disc as the parts of a node, against an expansion given as an option. -/
theorem liftParts_discParts' {x : Option (CExpr P.R.signature)} {kT ks : List PlusVarKey}
    {Δ : Disc Letter (Section14Composite.Piece P)}
    (h : ∀ x₀, x = some x₀ → CtxLiftRel X 𝐖 σ F Nt 1 x₀ kT (flatten Cat ws0 (Disc.term 𝐊 Δ)) ks) :
    LiftParts Cat ws0 X σ F Nt x kT (discParts Δ) (KeyParts.ofDisc ks) := by
  refine ⟨fun x₀ Δ' hx hΔ => ?_, fun x₀ b hx hb => ?_, fun x₀ t hx ht => by cases ht⟩
  · cases hΔ; exact h x₀ hx
  · cases hb
    simp only [Body.term, flatten, KeyParts.ofDisc]
    exact (h x₀ hx).of_ctxEqD (ctxEq_unitR _)

set_option maxHeartbeats 2000000 in
/-- **A rotation**: the disc of the node inside the wraps by the duals of the rotated items, then the pairing; in the
expansion the node left of the identity of the rotated string, between its cup and its cap. -/
theorem liftParts_rotate {K : RecordKit} {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {legs : ℕ → Option (List Item × List Item)} {G : List ℕ}
    {rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey}
    {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}
    (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps))
    (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i a k : ℕ)
    (ha : LiftParts Cat ws0 X σ F Nt (env a) (envK a) (penv a) (envKP a)) :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.rotate a k))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.rotate a k))
      (nodeParts Cat ws0 legD K legs G penv i (.rotate a k))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.rotate a k)) := by
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodeParts, nodeDiscKeys]
  split
  · rename_i da c hda hc
    refine liftParts_discParts' (fun x₀ hx => ?_)
    obtain ⟨xa, hxa, h1⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨la, hla, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h2
    have e : c' = c := by
      rw [hla] at hc
      simp only [Option.bind_some] at hc
      rw [hc'] at hc
      exact Option.some.inj hc
    subst e
    simp only [Disc.term, flatten]
    refine CtxLiftRel.compT_left (pvc_cupPorts _) (CtxLiftRel.compT_right
      (by simp [plusVarCount, pvc_idPorts, pvc_capPorts]) (CtxLiftRel.tensorT_right (pvc_idPorts _)
        (CtxLiftRel.tensorT_left (pvc_idPorts _) ?_)))
    refine CtxLiftRel.compD_right (by simp [plusVarCount, pvc_idPorts, pvc_capPorts]) ?_
    refine (wrapItems_rel hpws c'.1 da 1 (ha.1 xa da hxa hda)).congr ?_
    rw [ctgt_idPorts, one_mul, mul_one]
    rfl
  · exact liftParts_none _ _ _

/-! ## A cup placed in a front -/

section Insert

variable {W A : Type} (K : Kinds W A)

mutual
/-- **The parts of a disc with a cup placed in its front** are its parts and the cup. -/
theorem parts_insertCup : ∀ (Δ : Disc W A) (n : ℕ) (Xw : List W) (a : A),
    a ∈ (Disc.term K (Δ.insertCup K n Xw)).parts → a ∈ (Disc.term K Δ).parts ∨ a = K.cup Xw
  | .local p lam b, n, Xw, a, h => by
      have ih := parts_body_insertCup b n Xw a
      simp only [Disc.insertCup] at h
      split_ifs at h <;> cases lam <;> simp_all [Disc.term, Body.term, Term.parts] <;> tauto
  | .wrap p Y chi d, n, Xw, a, h => by
      have ih := parts_insertCup d (n - Y.length) Xw a
      simp only [Disc.insertCup] at h
      split_ifs at h <;> simp_all [Disc.term, Body.term, Term.parts] <;> tauto
  | .bend Y, n, Xw, a, h => by
      simp only [Disc.insertCup] at h
      split_ifs at h <;> simp_all [Disc.term, Body.term, Term.parts] <;> tauto
  | .pairing d L Y R pp, n, Xw, a, h => by
      have ih := parts_insertCup d n Xw a
      have ih' := parts_insertCup d (n + 2 * Y.length) Xw a
      simp only [Disc.insertCup] at h
      split_ifs at h <;> simp_all [Disc.term, Body.term, Term.parts] <;> tauto
  | .bendFront q d Y, n, Xw, a, h => by
      have ih := parts_insertCup d n Xw a
      simp only [Disc.insertCup] at h
      split_ifs at h <;> simp_all [Disc.term, Body.term, Term.parts] <;> tauto

/-- The parts of a construction (C1) with a cup placed in its front are its parts and the cup. -/
theorem parts_body_insertCup : ∀ (b : Body W A) (n : ℕ) (Xw : List W) (a : A),
    a ∈ (Body.term K (b.insertCup K n Xw)).parts → a ∈ (Body.term K b).parts ∨ a = K.cup Xw
  | .nil, n, Xw, a, h => by simp_all [Body.insertCup, Body.term, Disc.term, Term.parts]
  | .disc d r, n, Xw, a, h => by
      have ih := parts_insertCup d n Xw a
      have ih' := parts_body_insertCup r (n - (Disc.front K d).length) Xw a
      simp only [Body.insertCup] at h
      split_ifs at h <;> simp_all [Body.term, Term.parts] <;> tauto
  | .leg w r, n, Xw, a, h => by
      have ih := parts_body_insertCup r (n - w.length) Xw a
      simp only [Body.insertCup] at h
      split_ifs at h <;> simp_all [Body.term, Disc.term, Term.parts] <;> tauto
end

end Insert

section InsertPlus

/-- **The targets of the parts of a composite are listed.** -/
def TgtsListed (Cat : PlusCatalogue P) (t : Term Letter (Section14Composite.Piece P)) : Prop :=
  ∀ a ∈ t.parts, Cat.Listed a.tgt

theorem TgtsListed.sub {t t' : Term Letter (Section14Composite.Piece P)} (h : TgtsListed Cat t)
    (hs : ∀ a ∈ t'.parts, a ∈ t.parts) : TgtsListed Cat t' := fun a ha => h a (hs a ha)

theorem ctxEq_noVars {y y' : CExpr P.R.signature} (h : plusVarCount y = 0) (h' : plusVarCount y' = 0)
    (hw : wordPerm σ (CExpr.ctgt X 𝐖 y) = wordPerm σ (CExpr.ctgt X 𝐖 y')) : CtxEq X 𝐖 σ y y' := by
  exact ⟨hw, by rw [leaves_nil_of_pvc h, leaves_nil_of_pvc h'], fun m hm => absurd hm (by omega)⟩

theorem ctgt_idPorts_leaf_append (u v : Word) :
    CExpr.ctgt X 𝐖 (Cat.idPorts ws0 (Section14Composite.leafPorts Cat ws0 (u ++ v))) =
      CExpr.ctgt X 𝐖 (Cat.idPorts ws0 (Section14Composite.leafPorts Cat ws0 u)) ++
        CExpr.ctgt X 𝐖 (Cat.idPorts ws0 (Section14Composite.leafPorts Cat ws0 v)) := by
  simp only [ctgt_idPorts, Section14Composite.leafPorts, List.map_append, List.flatMap_append]

variable (hσ : ∀ a : Letter, σ (X.letterOf (a.1, !a.2)) = (σ (X.letterOf a))⁻¹)
include hσ

theorem wordPerm_cup_listed {Xw : Word} (hX : Cat.Listed Xw) (hXd : Cat.Listed (WordNode.dualWord Xw)) :
    wordPerm σ (CExpr.ctgt X 𝐖 (Cat.idPorts ws0 (Section14Composite.leafPorts Cat ws0
      (Xw ++ dualStr 𝐊 Xw)))) = 1 := by
  rw [dualStr_eq, ctgt_idPorts_leaf_append, ctgt_idPorts_leafPorts hX, ctgt_idPorts_leafPorts hXd, wordPerm_append,
    wordPerm_dualWord hσ, inv_mul_cancel]

theorem ctxEq_cupBefore (Xw q : Word) (Δ : Disc Letter (Section14Composite.Piece P)) :
    CtxEq X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 (.local q none (.disc (.bend Xw) (.disc Δ .nil)))))
      (flatten Cat ws0 (Disc.term 𝐊 Δ)) := by
  show CtxEq X 𝐖 σ (.tensor (Cat.cupPorts ws0 (Section14Composite.leafPorts Cat ws0 Xw))
    (.tensor (flatten Cat ws0 (Disc.term 𝐊 Δ)) (Cat.idPorts ws0 []))) _
  exact (CtxEq.unit_left (pvc_cupPorts _) (wordPerm_ctgt_cupPorts hσ _) _).trans
    (CtxEq.unit_right (pvc_idPorts []) (by rw [ctgt_idPorts_nil]; rfl) _)

theorem ctxEq_cupAfter (Xw q : Word) (Δ : Disc Letter (Section14Composite.Piece P)) :
    CtxEq X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 (.local q none (.disc Δ (.disc (.bend Xw) .nil)))))
      (flatten Cat ws0 (Disc.term 𝐊 Δ)) := by
  show CtxEq X 𝐖 σ (.tensor (flatten Cat ws0 (Disc.term 𝐊 Δ))
    (.tensor (Cat.cupPorts ws0 (Section14Composite.leafPorts Cat ws0 Xw)) (Cat.idPorts ws0 []))) _
  refine CtxEq.unit_right (by simp [plusVarCount, pvc_cupPorts, pvc_idPorts]) ?_ _
  simp [CExpr.ctgt, wordPerm_append, ctgt_idPorts_nil, wordPerm_ctgt_cupPorts hσ, wordPerm]

mutual
/-- **A cup placed in the front of a disc keeps its right contexts** and the permutation of its front. -/
theorem ctxEq_insertCup {Xw : Word} (hX : Cat.Listed Xw) (hXd : Cat.Listed (WordNode.dualWord Xw)) :
    ∀ (Δ : Disc Letter (Section14Composite.Piece P)) (n : ℕ), TgtsListed Cat (Disc.term 𝐊 Δ) →
      CtxEq X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 (Δ.insertCup 𝐊 n Xw))) (flatten Cat ws0 (Disc.term 𝐊 Δ))
  | .local p lam b, n, hL => by
      simp only [Disc.insertCup]
      split_ifs
      · exact ctxEq_cupBefore hσ _ _ _
      · exact ctxEq_cupAfter hσ _ _ _
      · cases lam with
        | none =>
            exact ctxEq_body_insertCup hX hXd b n (hL.sub fun a ha => by simpa [Disc.term] using ha)
        | some l =>
            show CtxEq X 𝐖 σ (.comp (flatten Cat ws0 l) (flatten Cat ws0 (Body.term 𝐊 (b.insertCup 𝐊 n Xw))))
              (.comp (flatten Cat ws0 l) (flatten Cat ws0 (Body.term 𝐊 b)))
            exact CtxEq.comp (CtxEq.refl _) (ctxEq_body_insertCup hX hXd b n
              (hL.sub fun a ha => by simp [Disc.term, Term.parts, ha]))
  | .wrap p Y chi d, n, hL => by
      simp only [Disc.insertCup]
      split_ifs
      · exact ctxEq_cupBefore hσ _ _ _
      · exact ctxEq_cupAfter hσ _ _ _
      · simp only [Disc.term, flatten]
        exact CtxEq.comp (CtxEq.refl _) (CtxEq.comp (CtxEq.refl _) (CtxEq.tensor (CtxEq.refl _)
          (CtxEq.tensor (ctxEq_insertCup hX hXd d _ (hL.sub fun a ha => by simp [Disc.term, Term.parts, ha]))
            (CtxEq.refl _))))
  | .bend Y, n, hL => by
      simp only [Disc.insertCup]
      split_ifs
      · exact ctxEq_cupBefore hσ _ _ _
      · exact ctxEq_cupAfter hσ _ _ _
      · have hY : Cat.Listed (Y ++ WordNode.dualWord Y) := by
          have := hL (𝐊.cup Y) (by simp [Disc.term, Term.parts])
          simpa [plusKinds] using this
        have hY1 : Cat.Listed Y := fun a ha => hY a (List.mem_append_left _ ha)
        have hY2 : Cat.Listed (WordNode.dualWord Y) := fun a ha => hY a (List.mem_append_right _ ha)
        simp only [Disc.term, flatten]
        rw [dualStr_eq]
        refine ctxEq_noVars (by simp [plusVarCount, pvc_idPorts, pvc_cupPorts, plusKinds])
          (by simp [pvc_cupPorts, plusKinds]) ?_
        simp only [CExpr.ctgt, wordPerm_append]
        rw [ctgt_idPorts_leafPorts hY1, ctgt_idPorts_leafPorts hY2, wordPerm_dualWord hσ]
        simp only [plusKinds, wordPerm_ctgt_cupPorts hσ]
        group
  | .pairing d L Y R pp, n, hL => by
      simp only [Disc.insertCup]
      have hd : TgtsListed Cat (Disc.term 𝐊 d) := hL.sub fun a ha => by
        simp only [Disc.term, Term.parts, List.mem_append]; exact Or.inl ha
      split_ifs
      · exact ctxEq_cupBefore hσ _ _ _
      · exact ctxEq_cupAfter hσ _ _ _
      · simp only [Disc.term, flatten]
        refine CtxEq.comp (ctxEq_insertCup hX hXd d _ hd) (CtxEq.tensor ?_ (CtxEq.refl _))
        refine ctxEq_noVars (pvc_idPorts _) (pvc_idPorts _) ?_
        have e : L = L.take n ++ L.drop n := (List.take_append_drop n L).symm
        conv_rhs => rw [e]
        rw [List.append_assoc, ctgt_idPorts_leaf_append (L.take n), ctgt_idPorts_leaf_append (Xw ++ dualStr 𝐊 Xw),
          ctgt_idPorts_leaf_append (L.take n), wordPerm_append, wordPerm_append, wordPerm_append,
          wordPerm_cup_listed hσ hX hXd]
        group
      · simp only [Disc.term, flatten]
        refine CtxEq.comp (ctxEq_insertCup hX hXd d _ hd) (CtxEq.tensor (CtxEq.refl _) (CtxEq.tensor
          (CtxEq.refl _) ?_))
        refine ctxEq_noVars (pvc_idPorts _) (pvc_idPorts _) ?_
        have e : R = R.take (n - L.length) ++ R.drop (n - L.length) := (List.take_append_drop _ R).symm
        conv_rhs => rw [e]
        rw [List.append_assoc, ctgt_idPorts_leaf_append (R.take (n - L.length)),
          ctgt_idPorts_leaf_append (Xw ++ dualStr 𝐊 Xw), ctgt_idPorts_leaf_append (R.take (n - L.length)),
          wordPerm_append, wordPerm_append, wordPerm_append, wordPerm_cup_listed hσ hX hXd]
        group
  | .bendFront q d Y, n, hL => by
      simp only [Disc.insertCup]
      split_ifs
      · exact ctxEq_cupBefore hσ _ _ _
      · exact ctxEq_cupAfter hσ _ _ _
      · simp only [Disc.term, flatten]
        exact CtxEq.comp (CtxEq.refl _) (CtxEq.tensor
          (ctxEq_insertCup hX hXd d _ (hL.sub fun a ha => by simp [Disc.term, Term.parts, ha])) (CtxEq.refl _))

/-- **A cup placed in the front of a construction (C1) keeps its right contexts.** -/
theorem ctxEq_body_insertCup {Xw : Word} (hX : Cat.Listed Xw) (hXd : Cat.Listed (WordNode.dualWord Xw)) :
    ∀ (b : Body Letter (Section14Composite.Piece P)) (n : ℕ), TgtsListed Cat (Body.term 𝐊 b) →
      CtxEq X 𝐖 σ (flatten Cat ws0 (Body.term 𝐊 (b.insertCup 𝐊 n Xw))) (flatten Cat ws0 (Body.term 𝐊 b))
  | .nil, n, _ => by
      simp only [Body.insertCup, Body.term, Disc.term, flatten]
      refine ctxEq_noVars (by simp [plusVarCount, pvc_idPorts, pvc_cupPorts, plusKinds]) (pvc_idPorts _) ?_
      simp only [CExpr.ctgt, wordPerm_append, plusKinds, wordPerm_ctgt_cupPorts hσ]
      simp [ctgt_idPorts, Section14Composite.leafPorts, PlusCatalogue.idPorts, CExpr.ctgt, portWordAt_emptyAddr]
  | .disc d r, n, hL => by
      simp only [Body.insertCup]
      split_ifs
      · simp only [Body.term, flatten]
        exact CtxEq.tensor (ctxEq_insertCup hX hXd d n (hL.sub fun a ha => by simp [Body.term, Term.parts, ha]))
          (CtxEq.refl _)
      · simp only [Body.term, flatten]
        exact CtxEq.tensor (CtxEq.refl _)
          (ctxEq_body_insertCup hX hXd r _ (hL.sub fun a ha => by simp [Body.term, Term.parts, ha]))
  | .leg w r, n, hL => by
      simp only [Body.insertCup]
      split_ifs
      · simp only [Body.term, Disc.term, flatten]
        refine (CtxEq.tensor (CtxEq.refl _) (CtxEq.assoc _ _ _).symm).trans ((CtxEq.assoc _ _ _).symm.trans
          (CtxEq.tensor ?_ (CtxEq.refl _)))
        refine ctxEq_noVars (by simp [plusVarCount, pvc_idPorts, pvc_cupPorts, plusKinds]) (pvc_idPorts _) ?_
        have e : w = w.take n ++ w.drop n := (List.take_append_drop n w).symm
        conv_rhs => rw [e]
        simp only [CExpr.ctgt, wordPerm_append, plusKinds, wordPerm_ctgt_cupPorts hσ]
        rw [ctgt_idPorts_leaf_append, wordPerm_append]
        group
      · simp only [Body.term, flatten]
        exact CtxEq.tensor (CtxEq.refl _)
          (ctxEq_body_insertCup hX hXd r _ (hL.sub fun a ha => by simp [Body.term, Term.parts, ha]))
end

/-- **The cups of the blocks of a string placed in a front keep the right contexts**, the targets of the parts and the
blocks being listed. -/
theorem ctxEq_insertCups : ∀ (Xs : List Word) (Δ : Disc Letter (Section14Composite.Piece P)) (n : ℕ),
    (∀ Xw ∈ Xs, Cat.Listed Xw ∧ Cat.Listed (WordNode.dualWord Xw)) → TgtsListed Cat (Disc.term 𝐊 Δ) →
      CtxEq X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 (Δ.insertCups 𝐊 n Xs))) (flatten Cat ws0 (Disc.term 𝐊 Δ))
  | [], Δ, n, _, _ => CtxEq.refl _
  | Xw :: Xs, Δ, n, hXs, hL => by
      simp only [Disc.insertCups]
      obtain ⟨hX, hXd⟩ := hXs Xw List.mem_cons_self
      have hL' : TgtsListed Cat (Disc.term 𝐊 (Δ.insertCup 𝐊 n Xw)) := by
        intro a ha
        rcases parts_insertCup 𝐊 Δ n Xw a ha with h | rfl
        · exact hL a h
        · intro b hb
          simp only [plusKinds] at hb
          rcases List.mem_append.mp hb with hb | hb
          · exact hX b hb
          · exact hXd b hb
      exact (ctxEq_insertCups Xs _ _ (fun Y hY => hXs Y (List.mem_cons_of_mem _ hY)) hL').trans
        (ctxEq_insertCup hσ hX hXd Δ n hL)

end InsertPlus

set_option maxHeartbeats 2000000 in
/-- **A cup placed in the target of a node**: in the disc of the node the cups of the blocks of its string placed in the
front, which keep the right contexts; in the expansion the node followed by the cup beside identities. -/
theorem liftParts_placeCup {K : RecordKit} {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {legs : ℕ → Option (List Item × List Item)} {G : List ℕ}
    {rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey}
    {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}
    (hσ : ∀ a : Letter, σ (X.letterOf (a.1, !a.2)) = (σ (X.letterOf a))⁻¹)
    (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i p a n : ℕ)
    (ha : LiftParts Cat ws0 X σ F Nt (env a) (envK a) (penv a) (envKP a))
    (hblocks : ∀ Xw ∈ cupBlocks Cat ws0 p G, Cat.Listed Xw ∧ Cat.Listed (WordNode.dualWord Xw))
    (hTL : ∀ da, (penv a).disc = some da → TgtsListed Cat (Disc.term 𝐊 da)) :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.placeCup p a n))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.placeCup p a n))
      (nodeParts Cat ws0 legD K legs G penv i (.placeCup p a n))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.placeCup p a n)) := by
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodeParts, nodeDiscKeys]
  split
  · rename_i c hc
    refine ⟨fun x₀ Δ hx hΔ => ?_, fun x₀ bd hx hbd => ?_, fun x₀ t hx ht => ?_⟩
    · obtain ⟨xa, hxa, h1⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨la, -, h2⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨c', -, rfl⟩ := Option.map_eq_some_iff.mp h2
      obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp hΔ
      refine CtxLiftRel.compT_right (by simp [plusVarCount, pvc_idPorts]) ?_
      exact (ha.1 xa da hxa hda).of_ctxEqD (ctxEq_insertCups hσ _ da _ hblocks (hTL da hda)).symm
    · obtain ⟨xa, hxa, h1⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨la, -, h2⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨c', -, rfl⟩ := Option.map_eq_some_iff.mp h2
      obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp hbd
      refine CtxLiftRel.compT_right (by simp [plusVarCount, pvc_idPorts]) ?_
      simp only [Body.term, flatten]
      exact ((ha.1 xa da hxa hda).of_ctxEqD (ctxEq_insertCups hσ _ da _ hblocks (hTL da hda)).symm).of_ctxEqD
        (ctxEq_unitR _)
    · obtain ⟨t0, -, ht'⟩ := Option.bind_eq_some_iff.mp ht
      cases t0 with
      | ident w =>
          simp only [portCup, Option.some.injEq] at ht'
          subst ht'
          exact CtxLiftRel.of_count_zero (by simp [flatten, plusVarCount, pvc_idPorts, pvc_cupPorts, plusKinds])
      | _ => simp [portCup] at ht'
  · exact liftParts_none _ _ _

end SymPlGH.Paper.Section14Record
