module

public import SymPlGH.Paper.Section14PlusNodeSimInv
public import SymPlGH.Paper.Section14PlusDiscLeavesKeyedSeam
public import SymPlGH.Paper.Section14PlusTextDiscPrime
public import SymPlGH.Paper.Section14PlusTextDiscKeysCount

/-!
# The simulation at the root, node after node (proof of Lemma 14.36, with Lemma 14.43)

Along the expressions of a record, the expansion (`PlusCatalogue.plusFrom`) and its keys (`textKeysFrom`), the parts of
the family of discs with seams (`partsFromWith` with `rotMapDisc'`) and their keys (`discKeysFrom`) are written node
after node. When the step of the induction holds at every node (`NodeSimStepCI'`), the parts of every node simulate its
expansion (`partsSim_from`): the step at a node reads only the nodes written before it, whose discs have the facts
`DiscInv`, whose local tensors in their ports have typed parts, and whose keys count their variables (`PartsCount`).

* `partsCount_from`: the keys of every node and of its parts count their variables, and a local tensor in its port
  without parts expands (it is a product of identities, `PortFree`);
* `partsSim_root`, `rootSim_of_partsSim`: at the root of a record the parts simulate the expansion, and the root clause
  of the simulation holds at the lift `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

/-! ## Lists written after a prefix -/

section Prefix

theorem getD_of_isPrefix {α : Type} {l L : List α} (h : l <+: L) {j : ℕ} (hj : j < l.length) (x : α) :
    l.getD j x = L.getD j x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hj]

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (legs : ℕ → Option (List Item × List Item))

theorem plusFrom_isPrefix : ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
    acc <+: Cat.plusFrom ws leg K legs i acc es
  | _, _, [] => List.prefix_refl _
  | i, acc, e :: rest => by
      rw [PlusCatalogue.plusFrom]
      exact (List.prefix_append acc _).trans (plusFrom_isPrefix (i + 1) _ rest)

theorem textKeysFrom_isPrefix (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey) :
    ∀ (i : ℕ) (acc : List (List PlusVarKey)) (es : List ENode), acc <+: textKeysFrom Cat ws leg K rotT i acc es
  | _, _, [] => List.prefix_refl _
  | i, acc, e :: rest => by
      rw [textKeysFrom]
      exact (List.prefix_append acc _).trans (textKeysFrom_isPrefix rotT (i + 1) _ rest)

theorem partsFromWith_isPrefix (G : List ℕ)
    (rmd : Option (Disc Letter (Section14Composite.Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ →
      Option (Disc Letter (Section14Composite.Piece P))) :
    ∀ (i : ℕ) (acc : List (NodeParts P)) (es : List ENode), acc <+: partsFromWith Cat ws leg K legs G rmd i acc es
  | _, _, [] => List.prefix_refl _
  | i, acc, e :: rest => by
      rw [partsFromWith]
      exact (List.prefix_append acc _).trans (partsFromWith_isPrefix G rmd (i + 1) _ rest)

theorem discKeysFrom_isPrefix (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (penv : ℕ → NodeParts P) :
    ∀ (i : ℕ) (acc : List KeyParts) (es : List ENode), acc <+: discKeysFrom Cat ws leg K legs rotD penv i acc es
  | _, _, [] => List.prefix_refl _
  | i, acc, e :: rest => by
      rw [discKeysFrom]
      exact (List.prefix_append acc _).trans (discKeysFrom_isPrefix rotD penv (i + 1) _ rest)

/-- **The keys of the parts of a node read the parts of the earlier nodes only at the arms of a composite.** -/
theorem nodeDiscKeys_penv_congr (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    {penv penv' : ℕ → NodeParts P} (env : ℕ → KeyParts) (i : ℕ) (e : ENode)
    (h : ∀ a b, e = .mcomp a b → penv a = penv' a ∧ penv b = penv' b) :
    nodeDiscKeys Cat ws leg K legs rotD penv env i e = nodeDiscKeys Cat ws leg K legs rotD penv' env i e := by
  cases e with
  | mcomp a b =>
      obtain ⟨h1, h2⟩ := h a b rfl
      simp only [nodeDiscKeys, h1, h2]
  | _ => rfl

end Prefix

/-! ## The nodes without expansion -/

section None

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ}

theorem partsSim_of_none (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)
    (A : Set (PlusVarKey → Option (Fin d))) (kT : List PlusVarKey) (np : NodeParts P) (kp : KeyParts) :
    PartsSim Cat ws Dt X A none kT np kp :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem partsCount_of_none (X : CompressedExpansion P.R.signature) (kT : List PlusVarKey) (kp : KeyParts) :
    PartsCount Cat ws X none kT ⟨none, none, none⟩ kp :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => (by cases h)⟩

end None

/-! ## The local tensors in the ports -/

section Ports

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
  (rmd : Option (Disc Letter (Section14Composite.Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ →
    Option (Disc Letter (Section14Composite.Piece P)))

/-- **A local tensor in a port without composites**: parts and identities put side by side. -/
def PortFree : Term Letter (Section14Composite.Piece P) → Prop
  | .atom _ => True
  | .ident _ => True
  | .comp _ _ => False
  | .tensor f g => PortFree f ∧ PortFree g

theorem expandVars_idPorts_isSome (X : CompressedExpansion P.R.signature) (ws' : WordProgram) :
    ∀ ps : List (ℕ × Bool), (CExpr.expandVars X ws' (Cat.idPorts ws ps)).isSome
  | [] => rfl
  | [_] => rfl
  | p :: q :: ps => by
      have ih := expandVars_idPorts_isSome X ws' (q :: ps)
      obtain ⟨⟨⟨u, v, e⟩, pg⟩, hg⟩ := Option.isSome_iff_exists.mp ih
      simp only [PlusCatalogue.idPorts] at hg ⊢
      simp [CExpr.expandVars, hg]

/-- **A local tensor in a port without composites and without parts expands**: it is a product of identities. -/
theorem expandVars_flatten_isSome_of_portFree (X : CompressedExpansion P.R.signature) (ws' : WordProgram) :
    ∀ t : Term Letter (Section14Composite.Piece P), PortFree t → t.atoms = 0 →
      (CExpr.expandVars X ws' (flatten Cat ws t)).isSome
  | .atom _, _, h => by simp [Term.atoms] at h
  | .ident w, _, _ => expandVars_idPorts_isSome Cat ws X ws' _
  | .comp _ _, h, _ => h.elim
  | .tensor f g, h, ha => by
      simp only [Term.atoms] at ha
      have hf := expandVars_flatten_isSome_of_portFree X ws' f h.1 (by omega)
      have hg := expandVars_flatten_isSome_of_portFree X ws' g h.2 (by omega)
      obtain ⟨⟨⟨u, v, e⟩, pf⟩, hf'⟩ := Option.isSome_iff_exists.mp hf
      obtain ⟨⟨⟨u', v', e'⟩, pg⟩, hg'⟩ := Option.isSome_iff_exists.mp hg
      simp [flatten, CExpr.expandVars, hf', hg']

set_option maxHeartbeats 1000000 in
/-- **The local tensor in the port of a node has no composites** when those of the earlier nodes have none. -/
theorem portFree_nodePartsWith (env : ℕ → NodeParts P)
    (henv : ∀ j t, (env j).port = some t → PortFree t) (i : ℕ) (e : ENode) :
    ∀ t, (nodePartsWith Cat ws leg K legs G rmd env i e).port = some t → PortFree t := by
  intro t ht
  cases e with
  | rotMap tR tL j k =>
      rw [nodePartsWith_rotMap] at ht
      split at ht <;> simp [discParts] at ht
  | fixed tt s g =>
      simp only [nodePartsWith, nodeParts] at ht
      split at ht
      · simp only [localParts, Option.some.injEq] at ht; subst ht; trivial
      · cases ht
  | fixedMap tt s g =>
      simp only [nodePartsWith, nodeParts] at ht
      split at ht
      · simp only [localParts, Option.some.injEq] at ht; subst ht; trivial
      · cases ht
  | cup p =>
      simp only [nodePartsWith, nodeParts, Option.some.injEq] at ht; subst ht; trivial
  | ident p =>
      simp only [nodePartsWith, nodeParts, Option.some.injEq] at ht; subst ht; trivial
  | juxt a b => simp [nodePartsWith, nodeParts] at ht
  | mtensor a b =>
      simp only [nodePartsWith, nodeParts] at ht
      obtain ⟨pa, hpa, hb⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨pb, hpb, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact ⟨henv a pa hpa, henv b pb hpb⟩
  | placeCup p a n =>
      simp only [nodePartsWith, nodeParts] at ht
      split at ht
      · obtain ⟨pa, hpa, hc⟩ := Option.bind_eq_some_iff.mp ht
        cases pa with
        | ident w =>
            simp only [portCup, Option.some.injEq] at hc; subst hc
            exact ⟨trivial, trivial, trivial⟩
        | _ => simp [portCup] at hc
      · cases ht
  | rotate a k =>
      simp only [nodePartsWith, nodeParts] at ht
      split at ht <;> simp [discParts] at ht
  | close a n p =>
      simp only [nodePartsWith, nodeParts] at ht
      split at ht <;> simp [discParts] at ht
  | apply m a =>
      simp only [nodePartsWith, nodeParts, compParts] at ht
      split at ht
      · split_ifs at ht; simp [discParts] at ht
      · cases ht
  | mcomp a b =>
      simp only [nodePartsWith, nodeParts, regroupParts, compParts] at ht
      split at ht
      · split_ifs at ht
        · simp [discParts] at ht
        · split at ht
          · split_ifs at ht; simp [discParts] at ht
          · cases ht
      · split at ht
        · split_ifs at ht; simp [discParts] at ht
        · cases ht
  | scalar c a =>
      simp only [nodePartsWith, nodeParts] at ht
      exact henv a t ht
  | bend a n =>
      simp only [nodePartsWith, nodeParts] at ht
      split at ht <;> simp [discParts] at ht
  | transport p w inv => simp [nodePartsWith, nodeParts] at ht
  | detached tt w =>
      simp only [nodePartsWith, nodeParts] at ht
      split at ht
      · split at ht <;> simp [discParts] at ht
      · cases ht

/-- **The local tensors in the ports of the family have no composites.** -/
theorem portFree_partsFromWith :
    ∀ (i : ℕ) (acc : List (NodeParts P)) (es : List ENode),
      (∀ j t, (acc.getD j ⟨none, none, none⟩).port = some t → PortFree t) →
      ∀ j t, ((partsFromWith Cat ws leg K legs G rmd i acc es).getD j ⟨none, none, none⟩).port = some t →
        PortFree t
  | _, _, [], h => h
  | i, acc, e :: rest, h => by
      rw [partsFromWith]
      refine portFree_partsFromWith (i + 1) _ rest fun j t ht => ?_
      rcases Nat.lt_or_ge j acc.length with hj | hj
      · rw [List.getD_append _ _ _ _ hj] at ht
        exact h j t ht
      · rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self] at ht
          exact portFree_nodePartsWith Cat K ws leg legs G rmd _ h i e t (by simpa using ht)
        · rw [List.getD_eq_default _ _ (by simp; omega)] at ht
          cases ht

end Ports

/-! ## The counts of the keys along a record -/

section Counts

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (cands : Bool → List Letter)
  (legT : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

set_option maxHeartbeats 1000000 in
/-- **The keys of every node and of its parts count their variables** (`PartsCount`), along the expressions of a
record, with the family of discs with seams and the legs of the discs: where the maps of rotated forms of the expansion
count their variables by `rotT` and the maps of rotated forms of the discs are keyed by `rotD`. -/
theorem partsCount_from (X : CompressedExpansion P.R.signature)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (hrotT : RotTextKeysOK Cat r.program legT K rotT (r.exprLegs K))
    (hrotD : RotDiscLeavesOK' Cat K cands r rotD) (j : ℕ) :
    PartsCount Cat r.program X ((Cat.plusFrom r.program legT K (r.exprLegs K) 0 [] r.exprs).getD j none)
      ((textKeysFrom Cat r.program legT K rotT 0 [] r.exprs).getD j [])
      (Record.partsEnv' Cat K cands r j)
      ((discKeysFrom Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) rotD (Record.partsEnv' Cat K cands r)
        0 [] r.exprs).getD j ⟨[], [], []⟩) := by
  have hT := (keysCount_plusFrom Cat r.program legT K rotT (r.exprLegs K) hrotT r.exprs 0 [] []
    ⟨rfl, fun j x hx => by simp at hx⟩).2 j
  have hnone : ∀ i tR tL j k, rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) none i tR tL
      j k = none := fun _ _ _ _ _ => rfl
  have hK := partsKeyed_partsFromBy (Record.gapPlan Cat K r)
    (fun env i e => nodePartsWith Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) (Record.gapPlan Cat K r)
      (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K)) env i e)
    (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K)) rotD
    (fun env i e he => nodePartsWith_of_ne Cat r.program _ K (r.exprLegs K) _ _ env i e he)
    (fun env i tR tL j k => by
      rw [nodePartsWith_rotMap]
      cases rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (env j).disc i tR tL j k <;> rfl)
    hnone hrotD _ r.exprs 0 [] [] rfl rfl rfl rfl (fun j => by simpa using partsKeyed_none _) j
  rw [← partsFromWith_eq_partsFromBy] at hK
  have hPF := portFree_partsFromWith Cat K r.program (Record.discLeg Cat K r) (r.exprLegs K) (Record.gapPlan Cat K r)
    (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K)) 0 [] r.exprs
    (fun j t ht => by simp at ht) j
  refine ⟨hT, fun Δ hΔ => ?_, fun b hb => ?_, fun t ht => ?_, fun t ht h0 => ?_⟩
  · rw [← length_plusVarLeaves]; exact (hK.1 Δ hΔ).length_eq.symm
  · rw [← length_plusVarLeaves]; exact (hK.2.1 b hb).length_eq.symm
  · rw [← length_plusVarLeaves]; exact (hK.2.2 t ht).length_eq.symm
  · exact expandVars_flatten_isSome_of_portFree Cat r.program X _ t (hPF t ht) h0

end Counts

/-! ## The induction along the expressions -/

section Induction

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram) {d : ℕ}
  (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature) (A : Set (PlusVarKey → Option (Fin d)))
  (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
  (cands : Bool → List Letter) (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (es : List ENode)

set_option maxHeartbeats 1000000 in
/-- **The induction along the expressions**: written after a prefix whose nodes simulate their expansions, with the
steps at the nodes, the facts of the discs and of the ports of the finished family `FP` and the counts of the finished
lists, every node of the finished lists simulates its expansion. -/
theorem partsSim_fold
    (hstep : ∀ i e, es[i]? = some e → NodeSimStepCI' Cat K ws Dt X A legT legD legs G cands rotT rotD i e)
    (hleg : ∀ i e, es[i]? = some e → (∀ tR tL j k, e ≠ .rotMap tR tL j k) → ∀ j o a, legT i j o a = legD i j o a)
    (FT : List (Option (CExpr P.R.signature))) (FK : List (List PlusVarKey)) (FP : List (NodeParts P))
    (FKP : List KeyParts)
    (hinv : ∀ j Δ, (FP.getD j ⟨none, none, none⟩).disc = some Δ → DiscInv Cat ws X legs j Δ)
    (hport : ∀ j t, (FP.getD j ⟨none, none, none⟩).port = some t → PiecesTyped Cat ws X t)
    (hcnt : ∀ j, PartsCount Cat ws X (FT.getD j none) (FK.getD j []) (FP.getD j ⟨none, none, none⟩)
      (FKP.getD j ⟨[], [], []⟩)) :
    ∀ (rest : List ENode) (i : ℕ) (accT : List (Option (CExpr P.R.signature))) (accK : List (List PlusVarKey))
      (accP : List (NodeParts P)) (accKP : List KeyParts),
      accT.length = i → accK.length = i → accP.length = i → accKP.length = i → es.drop i = rest →
      Cat.plusFrom ws legT K legs i accT rest = FT → textKeysFrom Cat ws legT K rotT i accK rest = FK →
      partsFromWith Cat ws legD K legs G (rotMapDisc' Cat ws legD cands K legs) i accP rest = FP →
      discKeysFrom Cat ws legD K legs rotD (fun j => FP.getD j ⟨none, none, none⟩) i accKP rest = FKP →
      (∀ j, PartsSim Cat ws Dt X A (accT.getD j none) (accK.getD j []) (accP.getD j ⟨none, none, none⟩)
        (accKP.getD j ⟨[], [], []⟩)) →
      ∀ j, PartsSim Cat ws Dt X A (FT.getD j none) (FK.getD j []) (FP.getD j ⟨none, none, none⟩)
        (FKP.getD j ⟨[], [], []⟩)
  | [], i, accT, accK, accP, accKP, _, _, _, _, _, hT, hK, hP, hKP, h => by
      rw [PlusCatalogue.plusFrom] at hT
      rw [textKeysFrom] at hK
      rw [partsFromWith] at hP
      rw [discKeysFrom] at hKP
      subst hT hK hP hKP
      exact h
  | e :: rest, i, accT, accK, accP, accKP, hiT, hiK, hiP, hiKP, hd, hT, hK, hP, hKP, h => by
      have he : es[i]? = some e := by
        have := congrArg (fun l => l[0]?) hd
        simpa [List.getElem?_drop] using this
      have pT := plusFrom_isPrefix Cat K ws legT legs i accT (e :: rest)
      have pK := textKeysFrom_isPrefix Cat K ws legT rotT i accK (e :: rest)
      have pP := partsFromWith_isPrefix Cat K ws legD legs G (rotMapDisc' Cat ws legD cands K legs) i accP (e :: rest)
      have pKP := discKeysFrom_isPrefix Cat K ws legD legs rotD (fun j => FP.getD j ⟨none, none, none⟩) i accKP
        (e :: rest)
      rw [hT] at pT; rw [hK] at pK; rw [hP] at pP; rw [hKP] at pKP
      have hPi : ∀ j < i, accP.getD j ⟨none, none, none⟩ = FP.getD j ⟨none, none, none⟩ := fun j hj =>
        getD_of_isPrefix pP (hiP ▸ hj) _
      have hPn : ∀ j, i ≤ j → accP.getD j ⟨none, none, none⟩ = ⟨none, none, none⟩ := fun j hj =>
        List.getD_eq_default _ _ (by omega)
      have hTn : ∀ j, i ≤ j → accT.getD j none = none := fun j hj => List.getD_eq_default _ _ (by omega)
      have hinvA : ∀ j Δ, (accP.getD j ⟨none, none, none⟩).disc = some Δ → DiscInv Cat ws X legs j Δ := by
        intro j Δ hΔ
        by_cases hj : j < i
        · rw [hPi j hj] at hΔ; exact hinv j Δ hΔ
        · rw [hPn j (by omega)] at hΔ; cases hΔ
      have hportA : ∀ j t, (accP.getD j ⟨none, none, none⟩).port = some t → PiecesTyped Cat ws X t := by
        intro j t ht
        by_cases hj : j < i
        · rw [hPi j hj] at ht; exact hport j t ht
        · rw [hPn j (by omega)] at ht; cases ht
      have hcntA : ∀ j, PartsCount Cat ws X (accT.getD j none) (accK.getD j []) (accP.getD j ⟨none, none, none⟩)
          (accKP.getD j ⟨[], [], []⟩) := by
        intro j
        by_cases hj : j < i
        · rw [getD_of_isPrefix pT (hiT ▸ hj), getD_of_isPrefix pK (hiK ▸ hj), hPi j hj,
            getD_of_isPrefix pKP (hiKP ▸ hj)]
          exact hcnt j
        · rw [hTn j (by omega), hPn j (by omega)]
          exact partsCount_of_none Cat ws X _ _
      have hs := hstep i e he (hleg i e he) (fun j => accT.getD j none) (fun j => accP.getD j ⟨none, none, none⟩)
        (fun j => accK.getD j []) (fun j => accKP.getD j ⟨[], [], []⟩) hinvA hportA hcntA h
      have hn : PartsSim Cat ws Dt X A (Cat.nodePlus ws legT K legs (fun j => accT.getD j none) i e)
          (nodeTextKeys Cat ws legT K rotT (fun j => accK.getD j []) i e)
          (nodePartsWith Cat ws legD K legs G (rotMapDisc' Cat ws legD cands K legs)
            (fun j => accP.getD j ⟨none, none, none⟩) i e)
          (nodeDiscKeys Cat ws legD K legs rotD (fun j => FP.getD j ⟨none, none, none⟩)
            (fun j => accKP.getD j ⟨[], [], []⟩) i e) := by
        by_cases hab : ∀ a b, e = .mcomp a b → a < i ∧ b < i
        · rw [← nodeDiscKeys_penv_congr Cat K ws legD legs rotD (penv := fun j => accP.getD j ⟨none, none, none⟩)
            _ i e (fun a b hm => ⟨hPi a (hab a b hm).1, hPi b (hab a b hm).2⟩)]
          exact hs
        · push Not at hab
          obtain ⟨a, b, rfl, hab⟩ := hab
          have hnone : Cat.nodePlus ws legT K legs (fun j => accT.getD j none) i (.mcomp a b) = none := by
            by_cases ha : a < i
            · simp only [PlusCatalogue.nodePlus, hTn b (hab ha), Option.map_none]
              cases accT.getD a none <;> rfl
            · simp only [PlusCatalogue.nodePlus, hTn a (by omega), Option.bind_none]
          rw [hnone]
          exact partsSim_of_none Cat ws Dt X A _ _ _
      rw [PlusCatalogue.plusFrom] at hT
      rw [textKeysFrom] at hK
      rw [partsFromWith] at hP
      rw [discKeysFrom] at hKP
      refine partsSim_fold hstep hleg FT FK FP FKP hinv hport hcnt rest (i + 1) _ _ _ _ (by simp [hiT])
        (by simp [hiK]) (by simp [hiP]) (by simp [hiKP]) ?_ hT hK hP hKP ?_
      · rw [← List.drop_drop, hd]; rfl
      · intro j
        rcases Nat.lt_trichotomy j i with hj | rfl | hj
        · rw [List.getD_append _ _ _ _ (hiT ▸ hj), List.getD_append _ _ _ _ (hiK ▸ hj),
            List.getD_append _ _ _ _ (hiP ▸ hj), List.getD_append _ _ _ _ (hiKP ▸ hj)]
          exact h j
        · rw [List.getD_append_right _ _ _ _ (hiT ▸ le_refl _), List.getD_append_right _ _ _ _ (hiK ▸ le_refl _),
            List.getD_append_right _ _ _ _ (hiP ▸ le_refl _), List.getD_append_right _ _ _ _ (hiKP ▸ le_refl _),
            hiT, hiK, hiP, hiKP, Nat.sub_self]
          exact hn
        · rw [List.getD_eq_default _ _ (by simp; omega)]
          exact partsSim_of_none Cat ws Dt X A _ _ _

/-- **The parts of every node simulate its expansion** (Lemma 14.36, with Lemma 14.43): with the step of the induction
at every node, the legs of the expansion and of the discs agreeing off the maps of rotated forms, the facts of the
discs and of the ports of the family, and the counts of the keys. -/
theorem partsSim_from
    (hstep : ∀ i e, es[i]? = some e → NodeSimStepCI' Cat K ws Dt X A legT legD legs G cands rotT rotD i e)
    (hleg : ∀ i e, es[i]? = some e → (∀ tR tL j k, e ≠ .rotMap tR tL j k) → ∀ j o a, legT i j o a = legD i j o a)
    (hinv : ∀ j Δ, ((partsFromWith Cat ws legD K legs G (rotMapDisc' Cat ws legD cands K legs) 0 [] es).getD j
      ⟨none, none, none⟩).disc = some Δ → DiscInv Cat ws X legs j Δ)
    (hport : ∀ j t, ((partsFromWith Cat ws legD K legs G (rotMapDisc' Cat ws legD cands K legs) 0 [] es).getD j
      ⟨none, none, none⟩).port = some t → PiecesTyped Cat ws X t)
    (hcnt : ∀ j, PartsCount Cat ws X ((Cat.plusFrom ws legT K legs 0 [] es).getD j none)
      ((textKeysFrom Cat ws legT K rotT 0 [] es).getD j [])
      ((partsFromWith Cat ws legD K legs G (rotMapDisc' Cat ws legD cands K legs) 0 [] es).getD j ⟨none, none, none⟩)
      ((discKeysFrom Cat ws legD K legs rotD (fun j =>
        (partsFromWith Cat ws legD K legs G (rotMapDisc' Cat ws legD cands K legs) 0 [] es).getD j
          ⟨none, none, none⟩) 0 [] es).getD j ⟨[], [], []⟩)) (j : ℕ) :
    PartsSim Cat ws Dt X A ((Cat.plusFrom ws legT K legs 0 [] es).getD j none)
      ((textKeysFrom Cat ws legT K rotT 0 [] es).getD j [])
      ((partsFromWith Cat ws legD K legs G (rotMapDisc' Cat ws legD cands K legs) 0 [] es).getD j ⟨none, none, none⟩)
      ((discKeysFrom Cat ws legD K legs rotD (fun j =>
        (partsFromWith Cat ws legD K legs G (rotMapDisc' Cat ws legD cands K legs) 0 [] es).getD j
          ⟨none, none, none⟩) 0 [] es).getD j ⟨[], [], []⟩) :=
  partsSim_fold Cat K ws Dt X A legT legD legs G cands rotT rotD es hstep hleg _ _ _ _ hinv hport hcnt es 0 [] [] [] []
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun j => by simpa using partsSim_of_none Cat ws Dt X A _ _ _) j

end Induction

/-! ## At a record -/

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (cands : Bool → List Letter) {d : ℕ}
  (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature) (A : Set (PlusVarKey → Option (Fin d)))
  (legT : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)

/-- **The parts of every node of a record simulate its expansion** (Lemma 14.36, with Lemma 14.43): the family of discs
with seams with the legs of the discs, the step of the induction at every node, the legs agreeing off the maps of
rotated forms, the facts of the discs and of the ports of the family, and the keys of the maps of rotated forms. -/
theorem partsSim_record
    (hstep : ∀ i e, r.exprs[i]? = some e → NodeSimStepCI' Cat K r.program Dt X A legT (Record.discLeg Cat K r)
      (r.exprLegs K) (Record.gapPlan Cat K r) cands rotT rotD i e)
    (hleg : ∀ i e, r.exprs[i]? = some e → (∀ tR tL j k, e ≠ .rotMap tR tL j k) →
      ∀ j o a, legT i j o a = Record.discLeg Cat K r i j o a)
    (hinv : ∀ j Δ, Record.discAt' Cat (Record.discLeg Cat K r) cands K r j = some Δ →
      DiscInv Cat r.program X (r.exprLegs K) j Δ)
    (hport : ∀ j t, (Record.partsEnv' Cat K cands r j).port = some t → PiecesTyped Cat r.program X t)
    (hrotT : RotTextKeysOK Cat r.program legT K rotT (r.exprLegs K))
    (hrotD : RotDiscLeavesOK' Cat K cands r rotD) (j : ℕ) :
    PartsSim Cat r.program Dt X A ((Cat.plusFrom r.program legT K (r.exprLegs K) 0 [] r.exprs).getD j none)
      ((textKeysFrom Cat r.program legT K rotT 0 [] r.exprs).getD j [])
      (Record.partsEnv' Cat K cands r j)
      ((discKeysFrom Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) rotD (Record.partsEnv' Cat K cands r)
        0 [] r.exprs).getD j ⟨[], [], []⟩) :=
  partsSim_from Cat K r.program Dt X A legT (Record.discLeg Cat K r) (r.exprLegs K) (Record.gapPlan Cat K r) cands
    rotT rotD r.exprs hstep hleg hinv hport (partsCount_from Cat K r cands legT X rotT rotD hrotT hrotD) j

/-- **At the root of a record the expansion is simulated by the disc of the root of the family with seams**, each with
its keys (Lemma 14.36, with Lemma 14.43), where the root has an expansion. -/
theorem ptSim_root
    (hstep : ∀ i e, r.exprs[i]? = some e → NodeSimStepCI' Cat K r.program Dt X A
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) (Record.discLeg Cat K r)
      (r.exprLegs K) (Record.gapPlan Cat K r) cands rotT rotD i e)
    (hleg : ∀ i e, r.exprs[i]? = some e → (∀ tR tL j k, e ≠ .rotMap tR tL j k) →
      ∀ j o a, Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a =
        Record.discLeg Cat K r i j o a)
    (hinv : ∀ j Δ, Record.discAt' Cat (Record.discLeg Cat K r) cands K r j = some Δ →
      DiscInv Cat r.program X (r.exprLegs K) j Δ)
    (hport : ∀ j t, (Record.partsEnv' Cat K cands r j).port = some t → PiecesTyped Cat r.program X t)
    (hrotT : RotTextKeysOK Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      rotT (r.exprLegs K))
    (hrotD : RotDiscLeavesOK' Cat K cands r rotD) {x : CExpr P.R.signature}
    (hx : (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some x)
    {Δ : Disc Letter (Section14Composite.Piece P)}
    (hΔ : Record.discAt' Cat (Record.discLeg Cat K r) cands K r r.rootNode = some Δ) :
    PTSim Dt X (Cat.plusProgram r.program) A x (Record.textKeys Cat K rotT r)
      (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)) (Record.discKeys' Cat K cands r rotD r.rootNode) :=
  (partsSim_record Cat K r cands Dt X A _ rotT rotD hstep hleg hinv hport hrotT hrotD r.rootNode).1 x Δ hx hΔ

end Record

end SymPlGH.Paper.Section14Record
