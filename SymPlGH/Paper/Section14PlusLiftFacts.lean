module

public import SymPlGH.Paper.Section14PlusLiftInstance
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamFacts
public import SymPlGH.Paper.Section14PlusExpandAt
public import SymPlGH.Paper.Section14RecordPlusValue

/-!
# The facts of the family for the lifts at the keyed local tensors (proof of Lemma 14.36)

* `oflat_listed`: the string of a node of the program, and its dual, are listed;
* `noRot_textKeys`: no key of the expansion is the key of a local tensor of a map of a rotated form in the disc;
* `noOcc_trans_discKeys`: no variable of a disc with the key of a reader after a port is a local tensor;
* `tgtsListed_partsEnv'`: the targets of the parts of the discs of the family with seams are listed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Exist

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (cands : Bool → List Letter)

/-- **The string of a node of the program and its dual are listed**, when the strings of all ports are. -/
theorem oflat_listed (ws : WordProgram) (hpws : ∀ ps, Cat.Listed (Cat.pws ws ps)) (q : ℕ) (b : Bool) :
    Cat.Listed (oflat Cat ws q b) ∧ Cat.Listed (WordNode.dualWord (oflat Cat ws q b)) := by
  by_cases hq : q < ws.length
  · have h1 := hpws [(Cat.flatAddr ws q, b)]
    have h2 := hpws [(Cat.flatAddr ws q, !b)]
    simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1 h2
    rw [portWordAt_flatAddr Cat ws hq] at h1
    have hf := portWordAt_flip (Cat.plusProgram ws) (Cat.flatAddr ws q, b)
    simp only at hf
    rw [hf, portWordAt_flatAddr Cat ws hq] at h2
    exact ⟨h1, h2⟩
  · have hw : ws.word q = [] := List.getD_eq_default _ _ (by rw [WordProgram.reads_length]; omega)
    have : oflat Cat ws q b = [] := by cases b <;> simp [oflat, hw, PlusCatalogue.flatW, WordNode.dualWord]
    rw [this]
    exact ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp [WordNode.dualWord])⟩

/-- **The blocks of the string of a node for a cup placed in a front are listed**, with their duals. -/
theorem cupBlocks_listed (ws : WordProgram) (hpws : ∀ ps, Cat.Listed (Cat.pws ws ps)) (p : ℕ) (G : List ℕ) :
    ∀ Xw ∈ cupBlocks Cat ws p G, Cat.Listed Xw ∧ Cat.Listed (WordNode.dualWord Xw) := by
  intro Xw hX
  simp only [cupBlocks, List.mem_map] at hX
  obtain ⟨q, -, rfl⟩ := hX
  exact oflat_listed Cat ws hpws q.1 q.2

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **No key of the expansion of a node is the key of a local tensor of a map of a rotated form in the disc.** -/
theorem noRot_textKeys (j : ℕ) (x : CExpr P.R.signature)
    (hx : (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD j none = some x) :
    ∀ key ∈ (textKeysFrom Cat r.program leg K (rotTextKeys Cat r.program (r.exprLegs K)) 0 [] r.exprs).getD j [],
      ∀ a b c, key ≠ .rot a b c := by
  have hF := (transRel_plusFrom (Cat := Cat) (K := K) (r := r) leg r.exprs 0 [] [] rfl
    ⟨rfl, fun j x hx => by simp at hx⟩).2 j x hx
  intro key hk a b c e
  subst e
  obtain ⟨i, hi, hki⟩ := List.getElem_of_mem hk
  have hi' : i < (plusVarLeaves x).length := hF.length_eq ▸ hi
  have := (List.forall₂_iff_get.mp hF).2 i hi hi'
  simp only [List.get_eq_getElem, hki] at this
  exact this

/-- **The variables of the disc of every node of the family with the seams are keyed with their currents**
(`DLeaf`, node after node). -/
theorem partsRel_dleaf_all (j : ℕ) :
    PartsRel Cat r (DLeaf Cat K r) (Record.partsEnv' Cat K cands r j)
      ((discKeysFrom Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K)
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI)
        (Record.partsEnv' Cat K cands r) 0 [] r.exprs).getD j ⟨[], [], []⟩) :=
  partsRel_partsFromWith (Record.gapPlan Cat K r)
    (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K))
    (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI)
    (fun key x h ha => ⟨h, by cases key <;> trivial⟩)
    (fun i tR tL j k => by unfold rotMapDisc'; rfl)
    (fun i tR tL j k Δj Δ ksJ hi hJ hΔ => rotDiscKeysS_dleaf Cat K r cands i tR tL j k Δj Δ ksJ hi hJ hΔ)
    _ r.exprs 0 [] [] rfl rfl rfl rfl (fun j => by simpa using partsRel_none _) j

/-- **No variable of a disc of the family with the seams with the key of a reader after a port is a local tensor.** -/
theorem noOcc_trans_discKeys (j : ℕ) (Δ : Disc Letter (Section14Composite.Piece P))
    (hΔ : (Record.partsEnv' Cat K cands r j).disc = some Δ) (m : ℕ) (a : ℕ) (s : Bool) (m₀ : ℕ)
    (hk : ((discKeysFrom Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K)
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI)
        (Record.partsEnv' Cat K cands r) 0 [] r.exprs).getD j ⟨[], [], []⟩).disc[m]? = some (.trans a s m₀)) :
    (CExpr.cocc (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)))[m]? ≠ some true := by
  have hF := (partsRel_dleaf_all Cat K r cands j).1 Δ hΔ
  have hmk : m < _ := (List.getElem?_eq_some_iff.mp hk).1
  have hml : m < (plusVarLeaves (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ))).length :=
    hF.length_eq ▸ hmk
  have hD := (List.forall₂_iff_get.mp hF).2 m hmk hml
  simp only [List.get_eq_getElem] at hD
  rw [List.getElem?_eq_getElem hmk] at hk
  rw [Option.some.inj hk] at hD
  obtain ⟨⟨b, hb, -⟩, -⟩ := hD
  rw [cocc_eq_leaves, List.getElem?_map, List.getElem?_eq_getElem hml, hb]
  simp [isOccLeaf]

variable {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}

/-- **The targets of the parts of the discs of the family with the seams are listed.** -/
theorem tgtsListed_partsEnv' (H : ValueHyps Cat dimE K wk m (Record.discLeg Cat K r) r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) (j : ℕ)
    (da : Disc Letter (Section14Composite.Piece P)) (h : (Record.partsEnv' Cat K cands r j).disc = some da) :
    TgtsListed Cat (Disc.term (plusKinds Cat r.program) da) := by
  by_cases hj : j < r.exprs.length
  · have hd := discAt'_partsDen H hnc hrot hS hj (Δ' := da) h
    exact fun a ha => (hd.1 a ha).2.2
  · have : Record.partsEnv' Cat K cands r j = ⟨none, none, none⟩ := List.getD_eq_default _ _ (by
      rw [partsFromWith_length]; simp; omega)
    rw [this] at h
    cases h

section KeysBelow

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (cands : Bool → List Letter)

theorem rotDiscKeysS_node (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (legs : ℕ → Option (List Item × List Item))
    (i tR tL j k : ℕ) (dk : List PlusVarKey) :
    ∀ key ∈ rotDiscKeysS Cat r.program leg K legs seamCtrA seamCtrI i tR tL j k dk, key.node = i ∨ key ∈ dk := by
  intro key hk
  have hrt : key.RotOrTrans i → key.node = i := by
    intro h; cases key <;> first | exact h | exact h.elim
  unfold rotDiscKeysS at hk
  split at hk
  · split at hk
    · split_ifs at hk
      · split at hk
        · simp only [List.mem_append] at hk
          rcases hk with ((((h | h) | h) | h) | h) | h
          · exact Or.inl (hrt (rotSideInclKeys_rotAt leg i 0 true _ _ key h))
          · exact Or.inl (hrt (rotSideInclKeys_rotAt leg i 1 false _ _ key h))
          · exact Or.inl (hrt (seamKeys_rotAt _ i seamCtrA seamCtrI key h))
          · exact Or.inl (hrt (rotSideAdjKeys_rotAt leg i 2 _ key h))
          · exact Or.inl (hrt (rotSideAdjKeys_rotAt leg i 3 _ key h))
          · exact Or.inr h
        · cases hk
      · cases hk
    · cases hk
  · cases hk

set_option maxHeartbeats 4000000 in
/-- **The keys of the parts of a node of the family with the seams lie at nodes below it**, at a record whose nodes
refer to earlier nodes only. -/
theorem discKeys_below (hB : r.ExprsBackward) : ∀ u f, u < f →
    ∀ key ∈ ((discKeysFrom Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K)
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI)
        (Record.partsEnv' Cat K cands r) 0 [] r.exprs).getD u ⟨[], [], []⟩).all, key.node ∈ r.below f u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro f huf
  obtain ⟨-, hg⟩ := fold_getD ⟨[], [], []⟩
    (fun env i e => nodeDiscKeys Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K)
      (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI)
      (Record.partsEnv' Cat K cands r) env i e)
    (fun i acc es => discKeysFrom Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K)
      (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI)
      (Record.partsEnv' Cat K cands r) i acc es) (fun _ _ => rfl) (fun _ _ _ _ => rfl) r.exprs 0 [] rfl
  by_cases hu : u < r.exprs.length
  swap
  · rw [List.getD_eq_default _ _ (by
      have := (discKeysFrom_getD Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K)
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI)
        (Record.partsEnv' Cat K cands r) r.exprs 0 [] rfl).1
      omega)]
    simp [KeyParts.all]
  obtain ⟨env, henv, hk⟩ := hg u hu
  simp only [Nat.zero_add] at henv hk
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hbel := below_succ_of_lt r (f := f') hu
  have hch : ∀ c ∈ (r.exprs[u]).refs, ∀ key ∈ (env c).all, key.node ∈ r.below (f' + 1) u := by
    intro c hc key hkey
    have hcu := hB u hu c hc
    rw [henv c hcu] at hkey
    have := ih c hcu f' (by omega) key hkey
    rw [hbel]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, this⟩)
  have hself : ∀ key : PlusVarKey, key.node = u → key.node ∈ r.below (f' + 1) u := by
    intro key h; rw [hbel, h]; exact List.mem_cons_self
  rw [hk]
  revert hch
  generalize r.exprs[u] = e
  intro hch key hkey
  have hmem : ∀ (c : ℕ) (kp : KeyParts), c ∈ e.refs → kp = env c → ∀ k ∈ kp.disc ++ kp.body ++ kp.port,
      k.node ∈ r.below (f' + 1) u := fun c kp hc hkp k hk => by
    subst hkp; exact hch c hc k (by simpa [KeyParts.all] using hk)
  cases e with
  | fixed t s g =>
      simp only [nodeDiscKeys, KeyParts.all, List.mem_append, or_self] at hkey
      exact hself key (mem_occKeys _ u 0 _ _ hkey).node
  | fixedMap t s g =>
      simp only [nodeDiscKeys, KeyParts.all, List.mem_append, or_self] at hkey
      exact hself key (mem_occKeys _ u 0 _ _ hkey).node
  | cup p => simp [nodeDiscKeys, KeyParts.all] at hkey
  | ident p => simp [nodeDiscKeys, KeyParts.all] at hkey
  | transport p w inv => simp [nodeDiscKeys, KeyParts.all] at hkey
  | juxt a b =>
      simp only [nodeDiscKeys, KeyParts.all, List.mem_append, List.not_mem_nil, or_false] at hkey
      have ha := hmem a _ (by simp [ENode.refs]) rfl key
      have hb := hmem b _ (by simp [ENode.refs]) rfl key
      simp only [List.mem_append] at ha hb
      tauto
  | mtensor a b =>
      simp only [nodeDiscKeys, KeyParts.all, List.mem_append] at hkey
      have ha := hmem a _ (by simp [ENode.refs]) rfl key
      have hb := hmem b _ (by simp [ENode.refs]) rfl key
      simp only [List.mem_append] at ha hb
      tauto
  | placeCup p a n =>
      simp only [nodeDiscKeys, KeyParts.all, List.mem_append] at hkey
      have ha := hmem a _ (by simp [ENode.refs]) rfl key
      simp only [List.mem_append] at ha
      tauto
  | rotate a k =>
      simp only [nodeDiscKeys, KeyParts.all, KeyParts.ofDisc, List.mem_append, List.not_mem_nil, or_false,
        or_self] at hkey
      have ha := hmem a _ (by simp [ENode.refs]) rfl key
      simp only [List.mem_append] at ha
      tauto
  | close a n p =>
      simp only [nodeDiscKeys, KeyParts.all, KeyParts.ofDisc, List.mem_append, List.not_mem_nil, or_false,
        or_self] at hkey
      have ha := hmem a _ (by simp [ENode.refs]) rfl key
      simp only [List.mem_append] at ha
      tauto
  | bend a n =>
      simp only [nodeDiscKeys, KeyParts.all, KeyParts.ofDisc, List.mem_append, List.not_mem_nil, or_false,
        or_self] at hkey
      have ha := hmem a _ (by simp [ENode.refs]) rfl key
      simp only [List.mem_append] at ha
      tauto
  | scalar c a =>
      simp only [nodeDiscKeys] at hkey
      exact hmem a _ (by simp [ENode.refs]) rfl key hkey
  | apply m' a =>
      simp only [nodeDiscKeys, KeyParts.comp, KeyParts.all, KeyParts.ofDisc, List.mem_append, List.not_mem_nil,
        or_false, or_self] at hkey
      have ha := hmem a _ (by simp [ENode.refs]) rfl key
      have hm := hmem m' _ (by simp [ENode.refs]) rfl key
      simp only [List.mem_append] at ha hm
      tauto
  | mcomp a b =>
      have ha := hmem a _ (by simp [ENode.refs]) rfl key
      have hb := hmem b _ (by simp [ENode.refs]) rfl key
      simp only [List.mem_append] at ha hb
      simp only [nodeDiscKeys] at hkey
      split at hkey
      · split_ifs at hkey
        · simp only [KeyParts.all, KeyParts.ofDisc, List.mem_append, List.not_mem_nil, or_false, or_self] at hkey
          tauto
        · simp only [KeyParts.comp, KeyParts.all, KeyParts.ofDisc, List.mem_append, List.not_mem_nil, or_false,
            or_self] at hkey
          tauto
      · simp only [KeyParts.comp, KeyParts.all, KeyParts.ofDisc, List.mem_append, List.not_mem_nil, or_false,
          or_self] at hkey
        tauto
  | detached t w =>
      simp only [nodeDiscKeys] at hkey
      split at hkey
      · rename_i m hm
        simp only [KeyParts.all, KeyParts.ofDisc, List.mem_append, List.not_mem_nil, or_false, or_self] at hkey
        refine hself key ((detKeys_ok Cat (Record.discLeg Cat K r) u m t).2 key ?_)
        simp only [List.mem_append]
        tauto
      · simp [KeyParts.all] at hkey
  | rotMap tR tL j k =>
      simp only [nodeDiscKeys, KeyParts.all, KeyParts.ofDisc, List.mem_append, List.not_mem_nil, or_false,
        or_self] at hkey
      rcases rotDiscKeysS_node Cat K r _ _ u tR tL j k _ key hkey with h | h
      · exact hself key h
      · exact hmem j _ (by simp [ENode.refs]) rfl key (by simp [h])

end KeysBelow

section Words

variable {P : PlusData} {Cat : PlusCatalogue P} {ws0 : WordProgram} {H : Type} [Group H] {σ : Fin P.R.letters → H}
  {Q : Term Letter (Section14Composite.Piece P) → Prop}

mutual
/-- **A disc with seams inserted has the output word of the disc.** -/
theorem ctgt_seamRel {X : CompressedExpansion P.R.signature} :
    ∀ {d' d : Disc Letter (Section14Composite.Piece P)}, SeamRel (plusKinds Cat ws0) Q d' d →
      CExpr.ctgt X (Cat.plusProgram ws0) (flatten Cat ws0 (Disc.term (plusKinds Cat ws0) d')) =
        CExpr.ctgt X (Cat.plusProgram ws0) (flatten Cat ws0 (Disc.term (plusKinds Cat ws0) d))
  | _, _, .local p lam hb => by
      cases lam with
      | none => exact ctgt_bodyRel hb
      | some l =>
          simp only [Disc.term, flatten, CExpr.ctgt]
          exact ctgt_bodyRel hb
  | _, _, .wrap p Xw chi h => by
      simp only [Disc.term, flatten, CExpr.ctgt]
      rw [ctgt_seamRel h]
  | _, _, .bend Xw => rfl
  | _, _, .pairing L Y R pp h => rfl
  | _, _, .bendFront p Xw h => by
      simp only [Disc.term, flatten, CExpr.ctgt]
      rw [ctgt_seamRel h]
  | _, _, .seam p p₁ l₁ l₂ h hl => by
      simp only [Disc.term, Body.term, flatten, CExpr.ctgt]
      rw [ctgt_seamRel h, show Section14Composite.leafPorts Cat ws0 [] = [] from rfl, ctgt_idPorts_nil]
      simp

/-- A construction (C1) with seams inserted has the output word of the construction. -/
theorem ctgt_bodyRel {X : CompressedExpansion P.R.signature} :
    ∀ {b' b : Body Letter (Section14Composite.Piece P)}, BodyRel (plusKinds Cat ws0) Q b' b →
      CExpr.ctgt X (Cat.plusProgram ws0) (flatten Cat ws0 (Body.term (plusKinds Cat ws0) b')) =
        CExpr.ctgt X (Cat.plusProgram ws0) (flatten Cat ws0 (Body.term (plusKinds Cat ws0) b))
  | _, _, .nil => rfl
  | _, _, .disc h r => by
      simp only [Body.term, flatten, CExpr.ctgt]
      rw [ctgt_seamRel h, ctgt_bodyRel r]
  | _, _, .leg w r => by
      simp only [Body.term, flatten, CExpr.ctgt]
      rw [ctgt_bodyRel r]
end

end Words

section WordsRecord

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (cands : Bool → List Letter)
  {H : Type} [Group H] (σ : Fin P.R.letters → H) {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}

/-- The output word of a typed composite of parts denoting its value is the expansion of the value's target. -/
theorem ctgt_of_valOK (hP : PieceHyps Cat r.program dimE) {t : Term Letter (Section14Composite.Piece P)} {V : NVal}
    {s : ℂ} (hv : ValOK Cat r.program dimE wk t V s) :
    CExpr.ctgt P.X (Cat.plusProgram r.program) (flatten Cat r.program t) = (expandW wk V.tgt).map P.X.letterOf := by
  obtain ⟨pd, ty, rd⟩ := hv
  have hK := kindsVal_pieceVal (pw := Cat.plusProgram r.program) Cat r.program
  obtain ⟨e, ps, he⟩ := expandVars_at_parts hP pd ty rfl rfl
  rw [← (expandVars_ctx P.X (Cat.plusProgram r.program) (H := Equiv.Perm (Fin 1)) (fun _ => 1) _ he).1]
  rw [← Term.val_tgt hK t, rd.2.1]

set_option maxHeartbeats 4000000 in
/-- **The output words of the parts of every node of the family with the seams are those of its expansion**, under
the hypotheses of the values of the expansion and of the discs. -/
theorem wordsOK_all (Hv : ValueHyps Cat dimE K wk m (Record.discLeg Cat K r) r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) (j : ℕ) :
    WordsOK Cat r.program P.X σ
      ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
        (r.exprLegs K) 0 [] r.exprs).getD j none) (Record.partsEnv' Cat K cands r j) := by
  by_cases hj : j < r.exprs.length
  swap
  · have : (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
        (r.exprLegs K) 0 [] r.exprs).getD j none = none := List.getD_eq_default _ _ (by
      rw [plusFrom_length]; simp; omega)
    rw [this]
    exact ⟨fun _ _ h _ => (by cases h), fun _ _ h _ => (by cases h), fun _ _ h _ => (by cases h)⟩
  have HT : ValueHyps Cat dimE K wk m (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r :=
    { Hv with legs := legsRead_stdLegS _ _ }
  have hT : ∀ x₀, (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD j none = some x₀ →
      CExpr.ctgt P.X (Cat.plusProgram r.program) x₀ = (expandW wk (nodeValue K r j).tgt).map P.X.letterOf := by
    intro x₀ hx
    obtain ⟨N, hN, hR⟩ := node_den HT j hj x₀ hx
    obtain ⟨e, ps, he, -⟩ := hN
    rw [← (expandVars_ctx P.X (Cat.plusProgram r.program) σ _ he).1, hR.2.1]
  have hD := nodes_val Hv hnc hrot j hj
  have hR := nodeRel_partsEnv' (Cat := Cat) (K := K) (r := r) (cands := cands) hS j
  refine ⟨fun x₀ Δ hx hΔ => ?_, fun x₀ b hx hb => ?_, fun x₀ t hx ht => ?_⟩
  · rw [hT x₀ hx]
    rcases orel_elim hR.1 with ⟨h1, -⟩ | ⟨a', a, h1, h2, h3⟩
    · rw [h1] at hΔ; cases hΔ
    · rw [h1] at hΔ; cases hΔ
      rw [ctgt_seamRel h3, ctgt_of_valOK Cat r Hv.pieces (hD.1 a h2)]
  · rw [hT x₀ hx]
    rcases orel_elim hR.2.1 with ⟨h1, -⟩ | ⟨a', a, h1, h2, h3⟩
    · rw [h1] at hb; cases hb
    · rw [h1] at hb; cases hb
      rw [ctgt_bodyRel h3, ctgt_of_valOK Cat r Hv.pieces (hD.2.1 a h2)]
  · rw [hT x₀ hx]
    rw [hR.2.2] at ht
    rw [ctgt_of_valOK Cat r Hv.pieces (hD.2.2 t ht)]

end WordsRecord

end SymPlGH.Paper.Section14Record
