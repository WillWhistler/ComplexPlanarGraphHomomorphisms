module

public import SymPlGH.Paper.Section14PlusReadLiftNodes
public import SymPlGH.Paper.Section14PlusLiftWraps

/-!
# The keyed readers under wraps and cups placed in fronts (proof of Lemma 14.36)

As for the keyed local tensors (`LiftWraps`): under the wraps of a rotation both contexts have the permutation of the
string `Y` of the rotated items (`readWrapItems_rel`, `readParts_rotate`), and a cup placed in a front keeps the right
contexts (`readParts_placeCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} {Cat : PlusCatalogue P} {ws0 : WordProgram} {X : CompressedExpansion P.R.signature}
  {H : Type} [Group H] {σ : Fin P.R.letters → H} {F : PlusVarKey → Prop}

set_option quotPrecheck false
set_option hygiene false

/-- The program of the expansion. -/
local notation "𝐖" => Cat.plusProgram ws0
/-- The kinds of the parts. -/
local notation "𝐊" => plusKinds Cat ws0


/-- **The wraps of a disc by the duals of a list of items**: the keyed readers of the disc move by the permutation
of the string of the items. -/
theorem readWrapItems_rel {x : CExpr P.R.signature} {k l : List PlusVarKey}
    (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps)) :
    ∀ (its : List Item) (Δ : Disc Letter (Section14Composite.Piece P)) (h : H),
      CtxReadRel X 𝐖 σ F h x k (flatten Cat ws0 (Disc.term 𝐊 Δ)) l →
        CtxReadRel X 𝐖 σ F (wordPerm σ ((discLetters Cat ws0 its).map X.letterOf) * h) x k
          (flatten Cat ws0 (Disc.term 𝐊 (wrapItems Cat ws0 Δ its))) l
  | [], Δ, h, H₀ => by simpa [wrapItems, discLetters, PlusCatalogue.pws, PlusCatalogue.ports, wordPerm] using H₀
  | it :: rest, Δ, h, H₀ => by
      have hL : Cat.Listed (discLetters Cat ws0 [it]) := hpws _
      have step : CtxReadRel X 𝐖 σ F (wordPerm σ ((discLetters Cat ws0 [it]).map X.letterOf) * h) x k
          (flatten Cat ws0 (Disc.term 𝐊 (.wrap [] (WordNode.dualWord (discLetters Cat ws0 [it]))
            (.ident (WordNode.dualWord (discLetters Cat ws0 [it]))) Δ))) l := by
        simp only [Disc.term, flatten]
        refine CtxReadRel.compD_left (by simp [plusVarCount, pvc_idPorts, pvc_cupPorts, plusKinds])
          (CtxReadRel.compD_left (by simp [plusVarCount, pvc_idPorts])
            (CtxReadRel.tensorD_right (pvc_idPorts _) (CtxReadRel.tensorD_left (pvc_idPorts _) ?_)))
        rw [dualStr_eq, dualWord_dualWord, ctgt_idPorts_leafPorts hL]
        exact H₀.congr (by group)
      have := readWrapItems_rel hpws rest _ _ step
      rw [wrapItems, discLetters_cons, List.map_append, wordPerm_append, mul_assoc]
      exact this

/-- A disc as the parts of a node, against an expansion given as an option. -/
theorem readParts_discParts' {x : Option (CExpr P.R.signature)} {kT ks : List PlusVarKey}
    {Δ : Disc Letter (Section14Composite.Piece P)}
    (h : ∀ x₀, x = some x₀ → CtxReadRel X 𝐖 σ F 1 x₀ kT (flatten Cat ws0 (Disc.term 𝐊 Δ)) ks) :
    ReadParts Cat ws0 X σ F x kT (discParts Δ) (KeyParts.ofDisc ks) := by
  refine ⟨fun x₀ Δ' hx hΔ => ?_, fun x₀ b hx hb => ?_, fun x₀ t hx ht => by cases ht⟩
  · cases hΔ; exact h x₀ hx
  · cases hb
    simp only [Body.term, flatten, KeyParts.ofDisc]
    exact (h x₀ hx).of_ctxEqD (ctxEq_unitR _)

set_option maxHeartbeats 2000000 in
/-- **A rotation**: the disc of the node inside the wraps by the duals of the rotated items, then the pairing; in the
expansion the node left of the identity of the rotated string, between its cup and its cap. -/
theorem readParts_rotate {K : RecordKit} {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {legs : ℕ → Option (List Item × List Item)} {G : List ℕ}
    {rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey}
    {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}
    (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps))
    (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i a k : ℕ)
    (ha : ReadParts Cat ws0 X σ F (env a) (envK a) (penv a) (envKP a)) :
    ReadParts Cat ws0 X σ F (Cat.nodePlus ws0 legT K legs env i (.rotate a k))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.rotate a k))
      (nodeParts Cat ws0 legD K legs G penv i (.rotate a k))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.rotate a k)) := by
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodeParts, nodeDiscKeys]
  split
  · rename_i da c hda hc
    refine readParts_discParts' (fun x₀ hx => ?_)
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
    refine CtxReadRel.compT_left (pvc_cupPorts _) (CtxReadRel.compT_right
      (by simp [plusVarCount, pvc_idPorts, pvc_capPorts]) (CtxReadRel.tensorT_right (pvc_idPorts _)
        (CtxReadRel.tensorT_left (pvc_idPorts _) ?_)))
    refine CtxReadRel.compD_right (by simp [plusVarCount, pvc_idPorts, pvc_capPorts]) ?_
    refine (readWrapItems_rel hpws c'.1 da 1 (ha.1 xa da hxa hda)).congr ?_
    rw [ctgt_idPorts, one_mul, mul_one]
    rfl
  · exact readParts_none _ _ _

/-! ## A cup placed in a front -/



set_option maxHeartbeats 2000000 in
/-- **A cup placed in the target of a node**: in the disc of the node the cups of the blocks of its string placed in the
front, which keep the right contexts; in the expansion the node followed by the cup beside identities. -/
theorem readParts_placeCup {K : RecordKit} {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {legs : ℕ → Option (List Item × List Item)} {G : List ℕ}
    {rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey}
    {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}
    (hσ : ∀ a : Letter, σ (X.letterOf (a.1, !a.2)) = (σ (X.letterOf a))⁻¹)
    (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i p a n : ℕ)
    (ha : ReadParts Cat ws0 X σ F (env a) (envK a) (penv a) (envKP a))
    (hblocks : ∀ Xw ∈ cupBlocks Cat ws0 p G, Cat.Listed Xw ∧ Cat.Listed (WordNode.dualWord Xw))
    (hTL : ∀ da, (penv a).disc = some da → TgtsListed Cat (Disc.term 𝐊 da)) :
    ReadParts Cat ws0 X σ F (Cat.nodePlus ws0 legT K legs env i (.placeCup p a n))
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
      refine CtxReadRel.compT_right (by simp [plusVarCount, pvc_idPorts]) ?_
      exact (ha.1 xa da hxa hda).of_ctxEqD (ctxEq_insertCups hσ _ da _ hblocks (hTL da hda)).symm
    · obtain ⟨xa, hxa, h1⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨la, -, h2⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨c', -, rfl⟩ := Option.map_eq_some_iff.mp h2
      obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp hbd
      refine CtxReadRel.compT_right (by simp [plusVarCount, pvc_idPorts]) ?_
      simp only [Body.term, flatten]
      exact ((ha.1 xa da hxa hda).of_ctxEqD (ctxEq_insertCups hσ _ da _ hblocks (hTL da hda)).symm).of_ctxEqD
        (ctxEq_unitR _)
    · obtain ⟨t0, -, ht'⟩ := Option.bind_eq_some_iff.mp ht
      cases t0 with
      | ident w =>
          simp only [portCup, Option.some.injEq] at ht'
          subst ht'
          exact CtxReadRel.of_count_zero (by simp [flatten, plusVarCount, pvc_idPorts, pvc_cupPorts, plusKinds])
      | _ => simp [portCup] at ht'
  · exact readParts_none _ _ _

end SymPlGH.Paper.Section14Record
