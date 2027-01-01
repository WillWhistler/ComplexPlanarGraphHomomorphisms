module

public import SymPlGH.Paper.Section14PlusLiftProfiles
public import SymPlGH.Paper.Section14PlusRootInduction
public import SymPlGH.Paper.Section14PlusRotLeaves
public import SymPlGH.Paper.Section14PlusTextKeysNodup

/-!
# The keyed local tensors of the expansion and of the parts of a node at corresponding lifts (proof of Lemma 14.36)

The parts of a node of the family of discs (its disc, the discs and legs of its construction (C1), the local tensor in
its port) are related to its expansion when their keyed local tensors sit at the same lifts (`LiftParts`). The step of
the induction holds at the nodes that put the parts of earlier nodes side by side or one after the other: a local
tensor with its legs, a juxtaposition, a tensor product of maps, a composite, a closing, a bend, a fixed scalar, and the
nodes without local tensors. The left arm of a tensor product sits past the output word of the right arm on both sides,
and these words have the same permutation (`WordsOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws0 : WordProgram) (X : CompressedExpansion P.R.signature)
  {H : Type} [Group H] (σ : Fin P.R.letters → H) (F : PlusVarKey → Prop)
  (Nt : Fin P.R.signature.coupons → Prop)

set_option quotPrecheck false
set_option hygiene false

/-- The program of the expansion. -/
local notation "𝐖" => Cat.plusProgram ws0
/-- The kinds of the parts. -/
local notation "𝐊" => plusKinds Cat ws0

/-- **The parts of a node with their keys at the lifts of its expansion**: the disc, the construction (C1) and the
local tensor in the port each related to the expansion at `h = 1`. -/
def LiftParts (x : Option (CExpr P.R.signature)) (kT : List PlusVarKey) (np : NodeParts P) (kp : KeyParts) : Prop :=
  (∀ x₀ Δ, x = some x₀ → np.disc = some Δ → CtxLiftRel X 𝐖 σ F Nt 1 x₀ kT (flatten Cat ws0 (Disc.term 𝐊 Δ)) kp.disc) ∧
  (∀ x₀ b, x = some x₀ → np.body = some b → CtxLiftRel X 𝐖 σ F Nt 1 x₀ kT (flatten Cat ws0 (Body.term 𝐊 b)) kp.body) ∧
  (∀ x₀ t, x = some x₀ → np.port = some t → CtxLiftRel X 𝐖 σ F Nt 1 x₀ kT (flatten Cat ws0 t) kp.port)

/-- **The output words of the parts of a node have the permutation of the output word of its expansion**, where they
expand. -/
def WordsOK (x : Option (CExpr P.R.signature)) (np : NodeParts P) : Prop :=
  (∀ x₀ Δ, x = some x₀ → np.disc = some Δ →
    wordPerm σ (CExpr.ctgt X 𝐖 x₀) = wordPerm σ (CExpr.ctgt X 𝐖 (flatten Cat ws0 (Disc.term 𝐊 Δ)))) ∧
  (∀ x₀ b, x = some x₀ → np.body = some b →
    wordPerm σ (CExpr.ctgt X 𝐖 x₀) = wordPerm σ (CExpr.ctgt X 𝐖 (flatten Cat ws0 (Body.term 𝐊 b)))) ∧
  (∀ x₀ t, x = some x₀ → np.port = some t →
    wordPerm σ (CExpr.ctgt X 𝐖 x₀) = wordPerm σ (CExpr.ctgt X 𝐖 (flatten Cat ws0 t)))

/-- The keys of the parts of a node. -/
def KeyParts.all (kp : KeyParts) : List PlusVarKey := kp.disc ++ kp.body ++ kp.port

variable {Cat ws0 X σ F Nt}

/-! ## Identities of ports -/

theorem pvc_idPorts (ps : List (ℕ × Bool)) : plusVarCount (Cat.idPorts ws0 ps) = 0 := by
  rw [plusVarCount_eq_length, leaves_idPorts]; rfl

theorem pvc_cupPorts (ps : List (ℕ × Bool)) : plusVarCount (Cat.cupPorts ws0 ps) = 0 := by
  rw [plusVarCount_eq_length, leaves_cupPorts]; rfl

theorem pvc_capPorts (ps : List (ℕ × Bool)) : plusVarCount (Cat.capPorts ws0 ps) = 0 := by
  rw [plusVarCount_eq_length, leaves_capPorts]; rfl

theorem cexpands_idPorts (ps : List (ℕ × Bool)) : CExpands X 𝐖 (Cat.idPorts ws0 ps) :=
  expandVars_idPorts_isSome Cat ws0 X 𝐖 ps

theorem ctgt_idPorts_nil : CExpr.ctgt X 𝐖 (Cat.idPorts ws0 []) = [] := by
  simp [PlusCatalogue.idPorts, CExpr.ctgt, portWordAt_emptyAddr]

theorem ctxEq_unitR (y : CExpr P.R.signature) :
    CtxEq X 𝐖 σ y (.tensor y (Cat.idPorts ws0 [])) :=
  (CtxEq.unit_right (pvc_idPorts []) (by rw [ctgt_idPorts_nil]; rfl) y).symm

/-! ## The discs and legs of a construction (C1) followed by those of another -/

/-- **The discs and legs of one construction followed by those of another** have the right contexts of the tensor
product of the two constructions. -/
theorem ctxEq_body_append : ∀ (ba bb : Body Letter (Section14Composite.Piece P)),
    CtxEq X 𝐖 σ (.tensor (flatten Cat ws0 (Body.term 𝐊 ba)) (flatten Cat ws0 (Body.term 𝐊 bb)))
      (flatten Cat ws0 (Body.term 𝐊 (ba.append bb)))
  | .nil, bb => by
      simp only [Body.append, Body.term, flatten]
      exact CtxEq.unit_left (pvc_idPorts []) (by rw [ctgt_idPorts_nil]; rfl) _
  | .disc d r, bb => by
      simp only [Body.append, Body.term, flatten]
      exact (CtxEq.assoc _ _ _).trans (CtxEq.tensor (CtxEq.refl _) (ctxEq_body_append r bb))
  | .leg w r, bb => by
      simp only [Body.append, Body.term, flatten]
      exact (CtxEq.assoc _ _ _).trans (CtxEq.tensor (CtxEq.refl _) (ctxEq_body_append r bb))

/-! ## Local tensors -/

/-- **A local tensor with its legs** as the parts of a node (`localParts`), its keys listing its variables once each. -/
theorem liftParts_localParts (x : CExpr P.R.signature) (U V : Word) {ks : List PlusVarKey} (hnd : ks.Nodup) :
    LiftParts Cat ws0 X σ F Nt (some x) ks (localParts x U V) ⟨ks, ks, ks⟩ := by
  refine ⟨fun x₀ Δ hx hΔ => ?_, fun x₀ b hx hb => ?_, fun x₀ t hx ht => ?_⟩
  · cases hx; cases hΔ
    simp only [Disc.term, Body.term, flatten, localPiece]
    exact CtxLiftRel.compD_right (by simp [plusVarCount, pvc_idPorts]) (CtxLiftRel.refl hnd)
  · cases hx; cases hb
    simp only [Disc.term, Body.term, flatten, localPiece]
    refine CtxLiftRel.tensorD_left (pvc_idPorts []) ?_
    rw [show Section14Composite.leafPorts Cat ws0 [] = [] from rfl, ctgt_idPorts_nil]
    exact CtxLiftRel.congr (by simp) (CtxLiftRel.compD_right (by simp [plusVarCount, pvc_idPorts])
      (CtxLiftRel.refl hnd))
  · cases hx; cases ht
    exact CtxLiftRel.refl hnd

theorem liftParts_none (x : Option (CExpr P.R.signature)) (kT : List PlusVarKey) (kp : KeyParts) :
    LiftParts Cat ws0 X σ F Nt x kT ⟨none, none, none⟩ kp :=
  ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

/-! ## A disc as the parts of a node -/

/-- **A disc that is no local tensor in a port** as the parts of a node (`discParts`). -/
theorem liftParts_discParts {x : CExpr P.R.signature} {kT ks : List PlusVarKey} {Δ : Disc Letter (Section14Composite.Piece P)}
    (h : CtxLiftRel X 𝐖 σ F Nt 1 x kT (flatten Cat ws0 (Disc.term 𝐊 Δ)) ks) :
    LiftParts Cat ws0 X σ F Nt (some x) kT (discParts Δ) (KeyParts.ofDisc ks) := by
  refine ⟨fun x₀ Δ' hx hΔ => ?_, fun x₀ b hx hb => ?_, fun x₀ t hx ht => by cases ht⟩
  · cases hx; cases hΔ; exact h
  · cases hx; cases hb
    simp only [Body.term, flatten, KeyParts.ofDisc]
    exact h.of_ctxEqD (ctxEq_unitR _)

/-! ## The nodes putting earlier parts together -/

section Nodes

variable (K : RecordKit) (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
  (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)

variable (Cat ws0 X σ F Nt) in
/-- **The facts of an earlier node**: its parts at the lifts of its expansion, their output words, and the counts of
their keys. -/
structure ChildFacts (x : Option (CExpr P.R.signature)) (kT : List PlusVarKey) (np : NodeParts P) (kp : KeyParts) :
    Prop where
  lift : LiftParts Cat ws0 X σ F Nt x kT np kp
  words : WordsOK Cat ws0 X σ x np
  count : PartsCount Cat ws0 X x kT np kp

variable {K legT legD legs G rotT rotD}

theorem apart_left {A B A' B' : List PlusVarKey} (hd : ∀ k ∈ A, ∀ k' ∈ B, k ≠ k') (hA : A' ⊆ A) (hB : B' ⊆ B) :
    ∀ key ∈ A', key ∈ B' → F key := fun key h1 h2 => absurd rfl (hd key (hA h1) key (hB h2))

theorem wordsOK_tensorE {x₀ y : CExpr P.R.signature}
    (h : wordPerm σ (CExpr.ctgt X 𝐖 x₀) = wordPerm σ (CExpr.ctgt X 𝐖 y)) :
    wordPerm σ (CExpr.ctgt X 𝐖 x₀) = wordPerm σ (CExpr.ctgt X 𝐖 (.tensor y (Cat.idPorts ws0 []))) := by
  rw [h]
  simp [CExpr.ctgt, ctgt_idPorts_nil]

set_option maxHeartbeats 1000000 in
/-- **A juxtaposition**: the discs of the two nodes side by side, and their constructions (C1) one after the other. -/
theorem liftParts_juxt (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i a b : ℕ)
    (ha : ChildFacts Cat ws0 X σ F Nt (env a) (envK a) (penv a) (envKP a))
    (hb : ChildFacts Cat ws0 X σ F Nt (env b) (envK b) (penv b) (envKP b))
    (hd : ∀ k ∈ envK a ++ (envKP a).all, ∀ k' ∈ envK b ++ (envKP b).all, k ≠ k') :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.juxt a b))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.juxt a b))
      (nodeParts Cat ws0 legD K legs G penv i (.juxt a b))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.juxt a b)) := by
  have hd' : ∀ k ∈ envK b ++ (envKP b).all, ∀ k' ∈ envK a ++ (envKP a).all, k ≠ k' :=
    fun k hk k' hk' e => hd k' hk' k hk e.symm
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodeParts, nodeDiscKeys]
  refine ⟨fun x₀ Δ hx hΔ => ?_, fun x₀ bd hx hbd => ?_, fun x₀ t hx ht => by cases ht⟩
  · obtain ⟨xa, hxa, hx'⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.mp hx'
    obtain ⟨da, hda, hΔ'⟩ := Option.bind_eq_some_iff.mp hΔ
    obtain ⟨db, hdb, rfl⟩ := Option.map_eq_some_iff.mp hΔ'
    simp only [Disc.term, Body.term, flatten]
    refine CtxLiftRel.tensor_one (ha.lift.1 xa da hxa hda)
      ((hb.lift.1 xb db hxb hdb).of_ctxEqD (ctxEq_unitR _))
      (wordsOK_tensorE (hb.words.1 xb db hxb hdb)) (ha.count.1 xa hxa).symm (ha.count.2.1 da hda).symm
      (apart_left hd (fun x hx => by simp [KeyParts.all, hx]) (by simp)) (apart_left hd' (fun x hx => by simp [KeyParts.all, hx]) (by simp))
  · obtain ⟨xa, hxa, hx'⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.mp hx'
    obtain ⟨ba, hba, hbd'⟩ := Option.bind_eq_some_iff.mp hbd
    obtain ⟨bb, hbb, rfl⟩ := Option.map_eq_some_iff.mp hbd'
    refine CtxLiftRel.of_ctxEqD ?_ (ctxEq_body_append ba bb)
    exact CtxLiftRel.tensor_one (ha.lift.2.1 xa ba hxa hba) (hb.lift.2.1 xb bb hxb hbb)
      (hb.words.2.1 xb bb hxb hbb) (ha.count.1 xa hxa).symm (ha.count.2.2.1 ba hba).symm
      (apart_left hd (fun x hx => by simp [KeyParts.all, hx]) (by simp)) (apart_left hd' (fun x hx => by simp [KeyParts.all, hx]) (by simp))

set_option maxHeartbeats 1000000 in
/-- **A tensor product of maps**: as a juxtaposition, with the local tensors in the ports side by side. -/
theorem liftParts_mtensor (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i a b : ℕ)
    (ha : ChildFacts Cat ws0 X σ F Nt (env a) (envK a) (penv a) (envKP a))
    (hb : ChildFacts Cat ws0 X σ F Nt (env b) (envK b) (penv b) (envKP b))
    (hd : ∀ k ∈ envK a ++ (envKP a).all, ∀ k' ∈ envK b ++ (envKP b).all, k ≠ k') :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.mtensor a b))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.mtensor a b))
      (nodeParts Cat ws0 legD K legs G penv i (.mtensor a b))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.mtensor a b)) := by
  have hd' : ∀ k ∈ envK b ++ (envKP b).all, ∀ k' ∈ envK a ++ (envKP a).all, k ≠ k' :=
    fun k hk k' hk' e => hd k' hk' k hk e.symm
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodeParts, nodeDiscKeys]
  refine ⟨fun x₀ Δ hx hΔ => ?_, fun x₀ bd hx hbd => ?_, fun x₀ t hx ht => ?_⟩
  · obtain ⟨xa, hxa, hx'⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.mp hx'
    obtain ⟨da, hda, hΔ'⟩ := Option.bind_eq_some_iff.mp hΔ
    obtain ⟨db, hdb, rfl⟩ := Option.map_eq_some_iff.mp hΔ'
    simp only [Disc.term, Body.term, flatten]
    refine CtxLiftRel.tensor_one (ha.lift.1 xa da hxa hda)
      ((hb.lift.1 xb db hxb hdb).of_ctxEqD (ctxEq_unitR _))
      (wordsOK_tensorE (hb.words.1 xb db hxb hdb)) (ha.count.1 xa hxa).symm (ha.count.2.1 da hda).symm
      (apart_left hd (fun x hx => by simp [KeyParts.all, hx]) (by simp)) (apart_left hd' (fun x hx => by simp [KeyParts.all, hx]) (by simp))
  · obtain ⟨xa, hxa, hx'⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.mp hx'
    obtain ⟨ba, hba, hbd'⟩ := Option.bind_eq_some_iff.mp hbd
    obtain ⟨bb, hbb, rfl⟩ := Option.map_eq_some_iff.mp hbd'
    refine CtxLiftRel.of_ctxEqD ?_ (ctxEq_body_append ba bb)
    exact CtxLiftRel.tensor_one (ha.lift.2.1 xa ba hxa hba) (hb.lift.2.1 xb bb hxb hbb)
      (hb.words.2.1 xb bb hxb hbb) (ha.count.1 xa hxa).symm (ha.count.2.2.1 ba hba).symm
      (apart_left hd (fun x hx => by simp [KeyParts.all, hx]) (by simp)) (apart_left hd' (fun x hx => by simp [KeyParts.all, hx]) (by simp))
  · obtain ⟨xa, hxa, hx'⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.mp hx'
    obtain ⟨pa, hpa, ht'⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨pb, hpb, rfl⟩ := Option.map_eq_some_iff.mp ht'
    simp only [flatten]
    exact CtxLiftRel.tensor_one (ha.lift.2.2 xa pa hxa hpa) (hb.lift.2.2 xb pb hxb hpb)
      (hb.words.2.2 xb pb hxb hpb) (ha.count.1 xa hxa).symm (ha.count.2.2.2.1 pa hpa).symm
      (apart_left hd (fun x hx => by simp [KeyParts.all, hx]) (by simp)) (apart_left hd' (fun x hx => by simp [KeyParts.all, hx]) (by simp))

/-- **A composite of two nodes** (`compParts`): the local tensor of the first in its port, then the discs and legs of
the second. -/
theorem liftParts_compParts {xa xm : CExpr P.R.signature} {ka km : List PlusVarKey} {pa pm : NodeParts P}
    {kpa kpm : KeyParts}
    (ha : ChildFacts Cat ws0 X σ F Nt (some xa) ka pa kpa) (hm : ChildFacts Cat ws0 X σ F Nt (some xm) km pm kpm)
    (hd : ∀ k ∈ ka ++ kpa.all, ∀ k' ∈ km ++ kpm.all, k ≠ k') :
    LiftParts Cat ws0 X σ F Nt (some (.comp xa xm)) (ka ++ km) (compParts Cat ws0 pa pm) (KeyParts.comp kpa kpm) := by
  have hd' : ∀ k ∈ km ++ kpm.all, ∀ k' ∈ ka ++ kpa.all, k ≠ k' := fun k hk k' hk' e => hd k' hk' k hk e.symm
  unfold compParts
  split
  · rename_i l bb hl hbb
    split_ifs
    · refine liftParts_discParts ?_
      simp only [Disc.term, flatten]
      exact CtxLiftRel.comp (ha.lift.2.2 xa l rfl hl) (hm.lift.2.1 xm bb rfl hbb) (ha.count.1 xa rfl).symm
        (ha.count.2.2.2.1 l hl).symm (apart_left hd (fun x hx => by simp [KeyParts.all, hx]) (by simp))
        (apart_left hd' (fun x hx => by simp [KeyParts.all, hx]) (by simp))
    · exact liftParts_none _ _ _
  · exact liftParts_none _ _ _

end Nodes

section Nodes2

variable {K : RecordKit} {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
  {legs : ℕ → Option (List Item × List Item)} {G : List ℕ}
  {rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey}
  {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}

theorem legKeysAt_congr_lift {leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i j : ℕ}
    (h : leg i j = leg' i j) : ∀ (off : ℕ) (w : Word), legKeysAt leg i j off w = legKeysAt leg' i j off w
  | _, [] => rfl
  | off, a :: w => by
      simp only [legKeysAt, h, legKeysAt_congr_lift h (off + 1) w]

theorem occKeys_congr_lift {leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i j : ℕ}
    (h : leg i j = leg' i j) (u v : Word) : occKeys leg i j u v = occKeys leg' i j u v := by
  simp only [occKeys, legKeysAt_congr_lift h]

/-- **A fixed tensor with its legs**, the legs of the expansion and of the discs agreeing at the node. -/
theorem liftParts_fixed (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i : ℕ) (t : ℕ) (sw gw : List ℕ)
    (hleg : ∀ j o a, legT i j o a = legD i j o a) :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.fixed t sw gw))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.fixed t sw gw))
      (nodeParts Cat ws0 legD K legs G penv i (.fixed t sw gw))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.fixed t sw gw)) := by
  have e0 : legT i 0 = legD i 0 := funext fun o => funext fun a => hleg 0 o a
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodeParts, nodeDiscKeys, PlusCatalogue.occSelAt,
    PlusCatalogue.occAt, e0, occKeys_congr_lift e0]
  cases Cat.fixed t (legWord ws0 sw) (legWord ws0 gw) with
  | none => exact liftParts_none _ _ _
  | some k => exact liftParts_localParts _ _ _ (occKeys_nodup legD i 0 _ _)

/-- **A fixed map with its legs.** -/
theorem liftParts_fixedMap (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i : ℕ) (t : ℕ) (sw gw : List ℕ)
    (hleg : ∀ j o a, legT i j o a = legD i j o a) :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.fixedMap t sw gw))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.fixedMap t sw gw))
      (nodeParts Cat ws0 legD K legs G penv i (.fixedMap t sw gw))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.fixedMap t sw gw)) := by
  have e0 : legT i 0 = legD i 0 := funext fun o => funext fun a => hleg 0 o a
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodeParts, nodeDiscKeys, PlusCatalogue.occSelAt,
    PlusCatalogue.occAt, e0, occKeys_congr_lift e0]
  cases Cat.fixed t (legWord ws0 sw) (legWord ws0 gw) with
  | none => exact liftParts_none _ _ _
  | some k => exact liftParts_localParts _ _ _ (occKeys_nodup legD i 0 _ _)

/-- **A cup**: no variables in its parts. -/
theorem liftParts_cup (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i p : ℕ) :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.cup p))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.cup p))
      (nodeParts Cat ws0 legD K legs G penv i (.cup p))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.cup p)) := by
  simp only [nodeParts]
  refine ⟨fun x₀ Δ _ hΔ => ?_, fun x₀ b _ hb => ?_, fun x₀ t _ ht => ?_⟩
  · cases hΔ
    exact CtxLiftRel.of_count_zero (pvc_cupPorts _)
  · cases hb
    exact CtxLiftRel.of_count_zero (by simp [Body.term, Disc.term, flatten, plusVarCount, plusKinds, pvc_cupPorts,
      pvc_idPorts])
  · cases ht
    exact CtxLiftRel.of_count_zero (pvc_cupPorts _)

/-- **An identity**: no variables in its parts. -/
theorem liftParts_ident (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i p : ℕ) :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.ident p))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.ident p))
      (nodeParts Cat ws0 legD K legs G penv i (.ident p))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.ident p)) := by
  simp only [nodeParts]
  refine ⟨fun x₀ Δ _ hΔ => (by cases hΔ), fun x₀ b _ hb => ?_, fun x₀ t _ ht => ?_⟩
  · cases hb
    exact CtxLiftRel.of_count_zero (by simp [Body.term, flatten, plusVarCount, pvc_idPorts])
  · cases ht
    exact CtxLiftRel.of_count_zero (pvc_idPorts _)

/-- **A transport**: no parts. -/
theorem liftParts_transport (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i p w : ℕ) (inv : Bool) :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.transport p w inv))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.transport p w inv))
      (nodeParts Cat ws0 legD K legs G penv i (.transport p w inv))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.transport p w inv)) :=
  liftParts_none _ _ _

/-- **A fixed scalar times a node**: the node. -/
theorem liftParts_scalar (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i c a : ℕ)
    (ha : LiftParts Cat ws0 X σ F Nt (env a) (envK a) (penv a) (envKP a)) :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.scalar c a))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.scalar c a))
      (nodeParts Cat ws0 legD K legs G penv i (.scalar c a))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.scalar c a)) := ha

/-- **A map applied to a node** (a composite). -/
theorem liftParts_apply (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i m a : ℕ)
    (ha : ChildFacts Cat ws0 X σ F Nt (env a) (envK a) (penv a) (envKP a))
    (hm : ChildFacts Cat ws0 X σ F Nt (env m) (envK m) (penv m) (envKP m))
    (hd : ∀ k ∈ envK a ++ (envKP a).all, ∀ k' ∈ envK m ++ (envKP m).all, k ≠ k') :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.apply m a))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.apply m a))
      (nodeParts Cat ws0 legD K legs G penv i (.apply m a))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.apply m a)) := by
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodeParts, nodeDiscKeys]
  cases hxa : env a with
  | none => exact ⟨fun _ _ h _ => (by cases h), fun _ _ h _ => (by cases h), fun _ _ h _ => (by cases h)⟩
  | some xa =>
    cases hxm : env m with
    | none => exact ⟨fun _ _ h _ => (by cases h), fun _ _ h _ => (by cases h), fun _ _ h _ => (by cases h)⟩
    | some xm =>
      rw [hxa] at ha; rw [hxm] at hm
      exact liftParts_compParts ha hm hd

end Nodes2

section Nodes3

variable {K : RecordKit} {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
  {legs : ℕ → Option (List Item × List Item)} {G : List ℕ}
  {rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey}
  {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}

set_option maxHeartbeats 1000000 in
/-- **A composite of maps**: the disc of the first node kept when the second is a juxtaposition of identities, the
composite of the two nodes otherwise. -/
theorem liftParts_mcomp (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i a b : ℕ)
    (ha : ChildFacts Cat ws0 X σ F Nt (env a) (envK a) (penv a) (envKP a))
    (hb : ChildFacts Cat ws0 X σ F Nt (env b) (envK b) (penv b) (envKP b))
    (hd : ∀ k ∈ envK a ++ (envKP a).all, ∀ k' ∈ envK b ++ (envKP b).all, k ≠ k') :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.mcomp a b))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.mcomp a b))
      (nodeParts Cat ws0 legD K legs G penv i (.mcomp a b))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.mcomp a b)) := by
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodeParts, nodeDiscKeys, regroupParts]
  cases hxa : env a with
  | none => exact ⟨fun _ _ h _ => (by cases h), fun _ _ h _ => (by cases h), fun _ _ h _ => (by cases h)⟩
  | some xa =>
    cases hxb : env b with
    | none => exact ⟨fun _ _ h _ => (by cases h), fun _ _ h _ => (by cases h), fun _ _ h _ => (by cases h)⟩
    | some xb =>
      rw [hxa] at ha; rw [hxb] at hb
      simp only [Option.bind_some, Option.map_some]
      cases hΔ : (penv a).disc with
      | none => exact liftParts_compParts ha hb hd
      | some Δ =>
        cases ht : (penv b).port with
        | none => exact liftParts_compParts ha hb hd
        | some t =>
          cases hT : (legs b).map Prod.snd with
          | none => exact liftParts_compParts ha hb hd
          | some T =>
            simp only
            split_ifs with hc
            · refine liftParts_discParts (CtxLiftRel.compT_extra (ha.lift.1 xa Δ rfl hΔ) (ha.count.1 xa rfl).symm
                (apart_left hd (fun x hx => by simp [KeyParts.all, hx]) (fun x hx => by simp [hx])))
            · exact liftParts_compParts ha hb hd

set_option maxHeartbeats 1000000 in
/-- **A closing**: the disc of the node followed by the pairing of the cap. -/
theorem liftParts_close (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i a n p : ℕ)
    (ha : LiftParts Cat ws0 X σ F Nt (env a) (envK a) (penv a) (envKP a)) :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.close a n p))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.close a n p))
      (nodeParts Cat ws0 legD K legs G penv i (.close a n p))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.close a n p)) := by
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodeParts, nodeDiscKeys]
  split
  · rename_i da cd hda hcd
    have h0 : ∀ x₀, (env a).bind (fun x => (legs a).bind fun la => (splitItems ws0 n la.2).bind fun c =>
        (splitItems ws0 (2 * (ws0.word p).length) c.2).map fun d =>
          CExpr.comp x (.tensor (Cat.idPorts ws0 (Cat.ports ws0 c.1))
            (.tensor (.cap (Cat.flatAddr ws0 p, true)) (Cat.idPorts ws0 (Cat.ports ws0 d.2))))) = some x₀ →
        CtxLiftRel X 𝐖 σ F Nt 1 x₀ (envK a) (flatten Cat ws0 (Disc.term 𝐊 da)) (envKP a).disc := by
      intro x₀ hx
      obtain ⟨xa, hxa, h1⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨la, -, h2⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨c, -, h3⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h3
      exact CtxLiftRel.compT_right (by simp [plusVarCount, pvc_idPorts]) (ha.1 xa da hxa hda)
    refine ⟨fun x₀ Δ hx hΔ => ?_, fun x₀ bd hx hbd => ?_, fun x₀ t hx ht => by cases ht⟩
    · cases hΔ
      simp only [Disc.term, flatten, KeyParts.ofDisc]
      exact CtxLiftRel.compD_right (by simp [plusVarCount, pvc_idPorts]) (h0 x₀ hx)
    · cases hbd
      simp only [Body.term, Disc.term, flatten, KeyParts.ofDisc]
      exact (CtxLiftRel.compD_right (by simp [plusVarCount, pvc_idPorts]) (h0 x₀ hx)).of_ctxEqD (ctxEq_unitR _)
  · exact liftParts_none _ _ _

set_option maxHeartbeats 1000000 in
/-- **A bend**: the cup of the bent string beside the identities, then the bent string beside the disc of the node. -/
theorem liftParts_bend (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i a n : ℕ)
    (ha : LiftParts Cat ws0 X σ F Nt (env a) (envK a) (penv a) (envKP a)) :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.bend a n))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.bend a n))
      (nodeParts Cat ws0 legD K legs G penv i (.bend a n))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.bend a n)) := by
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodeParts, nodeDiscKeys]
  split
  · rename_i da c hda hc
    have h0 : ∀ x₀, (env a).bind (fun x => (legs a).bind fun la => (splitItems ws0 n la.1).map fun c =>
        CExpr.comp (.tensor (Cat.cupPorts ws0 (dualPorts (Cat.ports ws0 c.1))) (Cat.idPorts ws0 (Cat.ports ws0 c.2)))
          (.tensor (Cat.idPorts ws0 (dualPorts (Cat.ports ws0 c.1))) x)) = some x₀ →
        CtxLiftRel X 𝐖 σ F Nt 1 x₀ (envK a)
          (flatten Cat ws0 (Disc.term 𝐊 (.local (discLetters Cat ws0 c.2)
            (some (.tensor (.atom (𝐊.cup (discLetters Cat ws0 (dualItems c.1)))) (.ident (discLetters Cat ws0 c.2))))
            (.leg (discLetters Cat ws0 (dualItems c.1)) (.disc da .nil))))) (envKP a).disc := by
      intro x₀ hx
      obtain ⟨xa, hxa, h1⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨la, -, h2⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨c', -, rfl⟩ := Option.map_eq_some_iff.mp h2
      simp only [Disc.term, Body.term, flatten]
      refine CtxLiftRel.compT_left (by simp [plusVarCount, pvc_idPorts, pvc_cupPorts])
        (CtxLiftRel.tensorT_right (pvc_idPorts _) ?_)
      refine CtxLiftRel.compD_left (by simp [plusVarCount, pvc_idPorts, pvc_cupPorts, plusKinds])
        (CtxLiftRel.tensorD_right (pvc_idPorts _) ((ha.1 xa da hxa hda).of_ctxEqD (ctxEq_unitR _)))
    refine ⟨fun x₀ Δ hx hΔ => ?_, fun x₀ bd hx hbd => ?_, fun x₀ t hx ht => by cases ht⟩
    · cases hΔ; exact h0 x₀ hx
    · cases hbd
      simp only [Body.term, flatten, KeyParts.ofDisc]
      exact (h0 x₀ hx).of_ctxEqD (ctxEq_unitR _)
  · exact liftParts_none _ _ _

end Nodes3

end SymPlGH.Paper.Section14Record
