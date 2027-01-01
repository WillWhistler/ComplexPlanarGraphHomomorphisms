module

public import SymPlGH.Paper.Section14RecordPlusEntryPropagationTransfer
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesRefine

/-!
# The sites of the comparison with readers on the added legs (Lemma 14.37)

With readers on more legs of `D⁺` (every leg carrying a variable still carrying one), the sites of the comparison of
`D⁺` with the evaluation expression refine (`SiteRef`) the sites with fewer readers, node by node along the
expressions of a record (`jointFrom_ref`): a fixed tensor whose outputs all carry a variable keeps every read of its
reader layer (`fixedPairSites_ref`), the other nodes are built from the sites of earlier nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {d : ℕ}

/-- **Refinement along some map of the public variables.** -/
def SiteRefE (s sp : List (Option ℕ) × List (Option (Fin d))) : Prop := ∃ emb, SiteRef s sp emb

theorem SiteRefE.cat {a ap b bp : List (Option ℕ) × List (Option (Fin d))} (ha : SiteRefE a ap)
    (hb : SiteRefE b bp) : SiteRefE (catSites a b) (catSites ap bp) := by
  obtain ⟨ea, ha⟩ := ha
  obtain ⟨eb, hb⟩ := hb
  exact ⟨_, SiteRef.cat ha hb⟩

theorem SiteRefE.reflN (n : ℕ) : SiteRefE (d := d) (reflN n) (reflN n) :=
  ⟨id, SiteRef.ofAllKept _ (fun j i h => by
      simp only [SymPlGH.Paper.Section14Record.reflN, List.length_replicate] at h ⊢
      have hm := List.mem_of_getElem? h
      simp only [List.mem_map, List.mem_range] at hm
      obtain ⟨_, h1, h2⟩ := hm
      cases h2; exact h1)
    (fun o ho => by simp [SymPlGH.Paper.Section14Record.reflN] at ho; obtain ⟨_, _, rfl⟩ := ho; simp)⟩

theorem SiteRefE.nil : SiteRefE (d := d) ([], []) ([], []) := by
  simpa [SymPlGH.Paper.Section14Record.reflN] using SiteRefE.reflN (d := d) 0

/-! ## Chains of legs -/

/-- The flags of a chain of legs. -/
def legFlagsOf (mk : ℕ → Letter → Bool) : ℕ → Word → List Bool
  | _, [] => []
  | o, a :: rest => mk o a :: legFlagsOf mk (o + 1) rest

theorem length_legFlagsOf (mk : ℕ → Letter → Bool) : ∀ (o : ℕ) (w : Word), (legFlagsOf mk o w).length = w.length
  | _, [] => rfl
  | o, a :: rest => by simp [legFlagsOf, length_legFlagsOf mk (o + 1) rest]

theorem srcChain_eq_flagSrc (mk : ℕ → Letter → Bool) : ∀ (o : ℕ) (w : Word),
    srcChain mk o w = flagSrc (legFlagsOf mk o w)
  | _, [] => rfl
  | o, a :: rest => by
      simp only [srcChain, legFlagsOf, flagSrc, srcChain_eq_flagSrc mk (o + 1) rest]

theorem forcedChain_eq (mk : ℕ → Letter → Bool) : ∀ (o : ℕ) (w : Word),
    forcedChain (d := d) mk o w = List.replicate ((legFlagsOf mk o w).count true) none
  | _, [] => rfl
  | o, a :: rest => by
      simp only [forcedChain, legFlagsOf, forcedChain_eq mk (o + 1) rest]
      cases mk o a <;> simp [List.count_cons, List.replicate_succ]

theorem legFlagsOf_getD_true {mk : ℕ → Letter → Bool} :
    ∀ (o : ℕ) (w : Word), (∀ k a, k < w.length → mk (o + k) a = true) →
      ∀ k, k < w.length → (legFlagsOf mk o w).getD k false = true
  | _, [], _, _, hk => by simp at hk
  | o, a :: rest, h, 0, _ => by simpa [legFlagsOf] using h 0 a (by simp)
  | o, a :: rest, h, k + 1, hk => by
      simp only [legFlagsOf, List.getD_cons_succ]
      exact legFlagsOf_getD_true (o + 1) rest (fun k' b hk' => by
        have := h (k' + 1) b (by simp; omega)
        rwa [show o + (k' + 1) = o + 1 + k' by omega] at this) k (by simpa using hk)

variable {P : PlusData} (Cat : PlusCatalogue P)

theorem chainSrc_readsAt (ws : WordProgram) (lg : ℕ → Letter → CExpr P.R.signature) (o : ℕ) (w : Word) :
    chainSrc (Cat.readsAt ws lg o w) = flagSrc (legFlagsOf (fun o a => isReadLeg (lg o a)) o w) := by
  rw [readsAt_eq_legChain, chainSrc_legChain _ _ (fun f g h => by cases h), srcChain_eq_flagSrc]

theorem chainForced_readsAt (ws : WordProgram) (lg : ℕ → Letter → CExpr P.R.signature) (o : ℕ) (w : Word) :
    chainForced (d := d) (Cat.readsAt ws lg o w) =
      List.replicate ((legFlagsOf (fun o a => isReadLeg (lg o a)) o w).count true) none := by
  rw [readsAt_eq_legChain, chainForced_legChain _ _ (fun f g h => by cases h), forcedChain_eq]

/-- **A chain of legs read by one reader layer refines** along legs carrying more variables, where the larger chain
carries a variable on every leg. -/
theorem chain_ref (ws : WordProgram) (lg lg' : ℕ → Letter → CExpr P.R.signature) (o : ℕ) (w : Word)
    (hall : ∀ k a, k < w.length → isReadLeg (lg' (o + k) a) = true) :
    SiteRefE (d := d) (chainSrc (Cat.readsAt ws lg o w), chainForced (Cat.readsAt ws lg o w))
      (chainSrc (Cat.readsAt ws lg' o w), chainForced (Cat.readsAt ws lg' o w)) := by
  rw [chainSrc_readsAt, chainSrc_readsAt, chainForced_readsAt, chainForced_readsAt]
  set f := legFlagsOf (fun o a => isReadLeg (lg o a)) o w
  set g := legFlagsOf (fun o a => isReadLeg (lg' o a)) o w
  have hf : f.length = w.length := length_legFlagsOf _ o w
  have hg : g.length = w.length := length_legFlagsOf _ o w
  have gt : ∀ k, k < f.length → g.getD k false = true := fun k hk =>
    legFlagsOf_getD_true (mk := fun o a => isReadLeg (lg' o a)) o w hall k (by omega)
  obtain ⟨e, he⟩ := flag_ref (d := d) f g f.length 0 0 (by omega)
    (fun k hk => gt k (by
      by_contra hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hk
      cases hk)) le_rfl gt le_rfl
  rw [List.take_length, show f.length = g.length by omega, List.take_length] at he
  simp only [Nat.add_zero] at he
  exact ⟨e, he⟩

/-! ## The nodes -/

variable (Ev : EvalData (P := P)) (K : RecordKit)

/-- **The sites of a fixed tensor refine** along legs equal on its source and carrying a variable on every output. -/
theorem fixedPairSites_ref (ws : WordProgram) (leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ)
    (u v : Word) (hsrc : ∀ o a, o < u.length → leg i 0 o a = leg' i 0 o a)
    (hall : ∀ k a, k < v.length → isReadLeg (leg' i 0 (u.length + k) a) = true) :
    SiteRefE (d := d) (fixedPairSites Cat leg ws i u v) (fixedPairSites Cat leg' ws i u v) := by
  unfold fixedPairSites
  rw [readsAt_congr Cat ws 0 u fun o a _ h => hsrc o a (by omega)]
  exact SiteRefE.cat (SiteRefE.reflN _) (SiteRefE.cat (SiteRefE.reflN 1) (chain_ref Cat ws _ _ _ v (hall)))

theorem rotSideSites_ref (ws : WordProgram) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item)
    {o o' : Option (List (Option ℕ) × List (Option (Fin d)))} (h : OptRel SiteRefE o o') :
    OptRel SiteRefE (rotSideSites Cat ws D ok wires tgtWires o) (rotSideSites Cat ws D ok wires tgtWires o') := by
  unfold rotSideSites
  split
  · exact SiteRefE.reflN _
  · exact h

/-- **The sites of the comparison at one node refine** when those of the earlier nodes refine, a fixed tensor has
legs equal on its source and a variable on every output, and the island sites of a detached tree refine. -/
theorem pairNodeSites_ref (ws : WordProgram) (leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (legs : ℕ → Option (List Item × List Item))
    (envS envS' : ℕ → Option (List (Option ℕ) × List (Option (Fin d))))
    (henv : ∀ j, OptRel SiteRefE (envS j) (envS' j)) (pubE pubE' privE : Option (CExpr P.R.signature)) (i : ℕ)
    (e : ENode)
    (hfix : ∀ t s g, (e = .fixed t s g ∨ e = .fixedMap t s g) →
      (Cat.fixed t (legWord ws s) (legWord ws g)).isSome →
      (∀ o a, o < (Cat.flatW (legWord ws s)).length → leg i 0 o a = leg' i 0 o a) ∧
      ∀ k a, k < (Cat.flatW (legWord ws g)).length →
        isReadLeg (leg' i 0 ((Cat.flatW (legWord ws s)).length + k) a) = true)
    (hdet : ∀ t w, e = .detached t w →
      OptRel SiteRefE (pubE.bind fun c => privE.map fun c' => isl c c')
        (pubE'.bind fun c => privE.map fun c' => isl c c')) :
    OptRel SiteRefE (pairNodeSites Cat leg ws isl legs envS pubE privE i e)
      (pairNodeSites Cat leg' ws isl legs envS' pubE' privE i e) := by
  cases e with
  | fixed t s g =>
      simp only [pairNodeSites]
      cases hk : Cat.fixed t (legWord ws s) (legWord ws g) with
      | none => trivial
      | some k =>
          obtain ⟨h1, h2⟩ := hfix t s g (Or.inl rfl) (by rw [hk]; rfl)
          exact fixedPairSites_ref Cat ws leg leg' i _ _ h1 h2
  | fixedMap t s g =>
      simp only [pairNodeSites]
      cases hk : Cat.fixed t (legWord ws s) (legWord ws g) with
      | none => trivial
      | some k =>
          obtain ⟨h1, h2⟩ := hfix t s g (Or.inr rfl) (by rw [hk]; rfl)
          exact fixedPairSites_ref Cat ws leg leg' i _ _ h1 h2
  | detached t w => exact hdet t w rfl
  | cup _ => exact SiteRefE.nil
  | ident _ => exact SiteRefE.nil
  | transport _ _ _ => exact SiteRefE.reflN 1
  | rotMap tR tL j k =>
      simp only [pairNodeSites]
      refine OptRel.bind_same _ fun lR => OptRel.bind_same _ fun lL => OptRel.bind_same _ fun lJ =>
        OptRel.bind_same _ fun cJ => OptRel.bind_same _ fun cR => OptRel.bind_same _ fun cL =>
          OptRel.bind_same _ fun cLt => OptRel.bind_same _ fun cRt => ?_
      refine OptRel.bind (rotSideSites_ref Cat ws _ _ _ _ (henv tL)) fun xL xL' hL =>
        OptRel.bind (rotSideSites_ref Cat ws _ _ _ _ (henv tR)) fun xR xR' hR =>
          OptRel.map (henv j) fun xJ xJ' hJ => SiteRefE.cat (SiteRefE.cat hL hR) hJ
  | juxt a b => exact OptRel.bind (henv a) fun x x' hx => OptRel.map (henv b) fun y y' hy => SiteRefE.cat hx hy
  | mtensor a b => exact OptRel.bind (henv a) fun x x' hx => OptRel.map (henv b) fun y y' hy => SiteRefE.cat hx hy
  | placeCup _ a _ => exact henv a
  | rotate a _ => exact henv a
  | close a _ _ => exact henv a
  | apply m a => exact OptRel.bind (henv a) fun x x' hx => OptRel.map (henv m) fun y y' hy => SiteRefE.cat hx hy
  | mcomp a b => exact OptRel.bind (henv a) fun x x' hx => OptRel.map (henv b) fun y y' hy => SiteRefE.cat hx hy
  | scalar _ a => exact henv a
  | bend a _ => exact henv a

theorem optRel_getD_of_forall₂ {α β : Type} {R : α → β → Prop} {l : List (Option α)} {l' : List (Option β)}
    (h : List.Forall₂ (OptRel R) l l') (j : ℕ) : OptRel R (l.getD j none) (l'.getD j none) := by
  induction h generalizing j with
  | nil => trivial
  | cons hab _ ih =>
      cases j with
      | zero => exact hab
      | succ j => exact ih j

/-- **The sites of the comparison along the expressions of a record refine**, the evaluation expressions being the
same, when every node satisfies the hypotheses of `pairNodeSites_ref`. -/
theorem jointFrom_ref (r : Record) (leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (legs : ℕ → Option (List Item × List Item))
    (heval : ∀ i env, evalNode Cat Ev K leg r legs env i (r.exprs.getD i (.cup 0)) =
      evalNode Cat Ev K leg' r legs env i (r.exprs.getD i (.cup 0)))
    (hfix : ∀ i t s g, (r.exprs.getD i (.cup 0) = .fixed t s g ∨ r.exprs.getD i (.cup 0) = .fixedMap t s g) →
      (Cat.fixed t (legWord r.program s) (legWord r.program g)).isSome →
      (∀ o a, o < (Cat.flatW (legWord r.program s)).length → leg i 0 o a = leg' i 0 o a) ∧
      ∀ k a, k < (Cat.flatW (legWord r.program g)).length →
        isReadLeg (leg' i 0 ((Cat.flatW (legWord r.program s)).length + k) a) = true)
    (hdet : ∀ i t w env env', r.exprs.getD i (.cup 0) = .detached t w →
      OptRel SiteRefE ((Cat.nodePlus r.program leg K legs env i (.detached t w)).bind fun c =>
          (evalIsland Cat Ev K leg r i t w).map fun c' => isl c c')
        ((Cat.nodePlus r.program leg' K legs env' i (.detached t w)).bind fun c =>
          (evalIsland Cat Ev K leg r i t w).map fun c' => isl c c')) :
    ∀ (es : List ENode) (i : ℕ) acc acc', es = r.exprs.drop i → acc.2.1 = acc'.2.1 →
      List.Forall₂ (OptRel SiteRefE) acc.2.2 acc'.2.2 →
      (jointFrom Cat Ev K leg isl r legs i acc es).2.1 = (jointFrom Cat Ev K leg' isl r legs i acc' es).2.1 ∧
      List.Forall₂ (OptRel SiteRefE) (jointFrom Cat Ev K leg isl r legs i acc es).2.2
        (jointFrom Cat Ev K leg' isl r legs i acc' es).2.2
  | [], _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | e :: rest, i, acc, acc', hl, h1, h2 => by
      have he : r.exprs.getD i (.cup 0) = e := by
        have h0 : (r.exprs.drop i)[0]? = some e := by rw [← hl]; rfl
        rw [List.getElem?_drop, Nat.add_zero] at h0
        simp [List.getD_eq_getElem?_getD, h0]
      have hrest : rest = r.exprs.drop (i + 1) := by rw [← List.drop_drop, ← hl]; rfl
      simp only [jointFrom]
      have hev : evalNode Cat Ev K leg r legs (fun j => acc.2.1.getD j none) i e =
          evalNode Cat Ev K leg' r legs (fun j => acc'.2.1.getD j none) i e := by
        rw [← h1, ← he]; exact heval i _
      refine jointFrom_ref r leg leg' isl legs heval hfix hdet rest (i + 1) _ _ hrest (by simp only; rw [hev, h1])
        (List.rel_append h2 (List.Forall₂.cons ?_ List.Forall₂.nil))
      rw [← hev]
      apply pairNodeSites_ref Cat r.program leg leg' isl legs _ _ (optRel_getD_of_forall₂ h2)
      · intro t s g hts
        exact hfix i t s g (by rw [he]; exact hts)
      · intro t w htw
        subst htw
        exact hdet i t w _ _ he

/-! ## Readers on the added legs -/

variable (r : Record)

theorem stdLegS_addStarts_eq (starts : ℕ → ℕ → ℕ → Bool) {i j o : ℕ} (h : Record.bwdOut Cat K r i j o = false)
    (a : Letter) :
    Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) i j o a =
      Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i j o a := by
  simp only [PlusCatalogue.stdLegS, PlusCatalogue.stdLeg, Record.addStarts, h, Bool.or_false]

/-- **The evaluation of a node does not read the added legs.** -/
theorem evalNode_addStarts (starts : ℕ → ℕ → ℕ → Bool) (legs : ℕ → Option (List Item × List Item)) (i : ℕ)
    (env : ℕ → Option (CExpr P.R.signature)) :
    evalNode Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r legs env i (r.exprs.getD i (.cup 0)) =
      evalNode Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) r legs env i
        (r.exprs.getD i (.cup 0)) := by
  apply evalNode_leg_congr
  · intro t w he o a
    refine (stdLegS_addStarts_eq Cat K r starts ?_ a).symm
    unfold Record.bwdOut
    rw [fwdNode_detached_zero r he, Bool.false_and]
  · intro t s g he o a ho
    exact (stdLegS_addStarts_eq Cat K r starts (bwdOut_fixed_zero Cat K r he ho) a).symm

/-- **Every output of a fixed tensor carries a variable** with readers on the added legs. -/
theorem isReadLeg_addStarts_fixed (starts : ℕ → ℕ → ℕ → Bool) {i t : ℕ} {s g : List ℕ}
    (he : r.exprs.getD i (.cup 0) = .fixed t s g ∨ r.exprs.getD i (.cup 0) = .fixedMap t s g)
    (hk : (Cat.fixed t (legWord r.program s) (legWord r.program g)).isSome) (k : ℕ) (a : Letter)
    (hkl : k < (Cat.flatW (legWord r.program g)).length) :
    isReadLeg (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) i 0
      ((Cat.flatW (legWord r.program s)).length + k) a) = true := by
  have hfn : Record.fwdNode r i 0 = true := by
    unfold Record.fwdNode; rcases he with he | he <;> rw [he]
  have hw : Record.legWords Cat K r i 0 =
      some (Cat.flatW (legWord r.program s), Cat.flatW (legWord r.program g)) := by
    unfold Record.legWords; rcases he with he | he <;> rw [he] <;> simp [hk]
  unfold PlusCatalogue.stdLegS
  cases hsel : Record.fwdOut Cat K r i 0 ((Cat.flatW (legWord r.program s)).length + k)
  · have hb : Record.bwdOut Cat K r i 0 ((Cat.flatW (legWord r.program s)).length + k) = true := by
      unfold Record.fwdOut at hsel
      rw [hfn, hw, Bool.true_and] at hsel
      unfold fwdOutLeg at hsel
      unfold Record.bwdOut
      rw [hfn, hw, Bool.true_and]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hsel
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rcases hsel with (h | h) | h
      · omega
      · omega
      · exact ⟨⟨by omega, by omega⟩, h⟩
    simp only [PlusCatalogue.stdLeg, Record.addStarts, hb, Bool.or_true, ↓reduceIte, Bool.false_eq_true]
    rfl
  · simp only [↓reduceIte]; rfl

/-- **The sites of the comparison of `D⁺` with readers on the added legs refine** the sites of the comparison of
`D⁺`, along the expressions of a record, when the island sites of every detached tree refine. -/
theorem jointFrom_addStarts_ref (starts : ℕ → ℕ → ℕ → Bool)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (legs : ℕ → Option (List Item × List Item))
    (hdet : ∀ i t w env env', r.exprs.getD i (.cup 0) = .detached t w →
      OptRel SiteRefE ((Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K legs env i
          (.detached t w)).bind fun c =>
            (evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w).map fun c' => isl c c')
        ((Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
          legs env' i (.detached t w)).bind fun c =>
            (evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w).map fun c' => isl c c')) :
    (jointFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) isl r legs 0 ([], [], []) r.exprs).2.1 =
      (jointFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) isl r legs
        0 ([], [], []) r.exprs).2.1 ∧
    List.Forall₂ (OptRel SiteRefE)
      (jointFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) isl r legs 0 ([], [], []) r.exprs).2.2
      (jointFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) isl r legs
        0 ([], [], []) r.exprs).2.2 := by
  refine jointFrom_ref Cat Ev K r _ _ isl legs (fun i env => evalNode_addStarts Cat Ev K r starts legs i env) ?_ hdet
    r.exprs 0 _ _ (by simp) rfl List.Forall₂.nil
  intro i t s g he hk
  exact ⟨fun o a ho => (stdLegS_addStarts_eq Cat K r starts (bwdOut_fixed_zero Cat K r he ho) a).symm,
    fun k a hkl => isReadLeg_addStarts_fixed Cat K r starts he hk k a hkl⟩

/-- **The sites of the comparison of `D⁺` with readers on the added legs refine the sites of the comparison of `D⁺`**
at the root of a record, when the island sites of every detached tree refine. -/
theorem siteFrom_addStarts_ref (starts : ℕ → ℕ → ℕ → Bool)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (X : CompressedExpansion P.R.signature) (wsP : WordProgram) (L : ℕ → Prop)
    (legs : ℕ → Option (List Item × List Item))
    (hdet : ∀ i t w env env', r.exprs.getD i (.cup 0) = .detached t w →
      OptRel SiteRefE ((Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K legs env i
          (.detached t w)).bind fun c =>
            (evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w).map fun c' => isl c c')
        ((Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
          legs env' i (.detached t w)).bind fun c =>
            (evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w).map fun c' => isl c c'))
    {c cp c' : CExpr P.R.signature}
    (hc : (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K legs 0 [] r.exprs).getD
      r.rootNode none = some c)
    (hcp : (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts))
      K legs 0 [] r.exprs).getD r.rootNode none = some cp)
    (hc' : (evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r legs 0 [] r.exprs).getD
      r.rootNode none = some c')
    (hE : (CExpr.expandVars X wsP c).isSome) (hEp : (CExpr.expandVars X wsP cp).isSome) :
    SiteRefE (siteFrom X wsP L isl c c') (siteFrom X wsP L isl cp c') := by
  obtain ⟨H1, H2⟩ := jointFrom_addStarts_ref Cat Ev K r starts isl legs hdet
  have hcp' : (evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) r
      legs 0 [] r.exprs).getD r.rootNode none = some c' := by
    rw [← jointFrom_snd Cat Ev K _ isl r legs r.exprs 0 ([], [], []), ← H1, jointFrom_snd]
    exact hc'
  have h1 := siteFrom_root Cat Ev K _ isl X wsP L r legs hc hc' hE
  have h2 := siteFrom_root Cat Ev K _ isl X wsP L r legs hcp hcp' hEp
  have h := optRel_getD_of_forall₂ H2 r.rootNode
  rw [h1, h2] at h
  exact h

end SymPlGH.Paper.Section14Record
