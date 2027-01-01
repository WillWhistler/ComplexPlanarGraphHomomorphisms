module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksIslands
public import SymPlGH.Paper.Section14RecordPlusEntryAddedReadersRecord

/-!
# The island sites of a detached tree with readers on the added legs (Lemma 14.37)

With readers on the added legs, the local tensors of the expansion of a detached tree pair with those of `D⁺` one by
one: equal where no leg is read backwards (the inclusion, the equality tensors), and with the same coupon, the same
source legs and as many target legs at a listed readout. Since the decoders of the island core read every output of
the listed readouts of `D⁺` with readers on the added legs (`ReadsAlignedLen`), the island sites refine along the new
variables of the expansion (`islandSitesB_detached_refF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Pairs

variable {n : ℕ} {S : CouponSignature n}

/-- **Two local tensors with their legs that pair for the island sites**: equal, or a listed readout with the same
coupon, the same source legs and as many target legs. -/
def UnitPair (fc : Fin S.coupons → Bool) (u u' : WrapUnit S) : Prop :=
  u = u' ∨ (u.1 = u'.1 ∧ u.2.1 = u'.2.1 ∧ u.2.2.length = u'.2.2.length ∧ fc u.1 = false)

theorem all_true_of_getD {g : List Bool} (h : ∀ o < g.length, g.getD o false = true) : ∀ b ∈ g, b = true := by
  intro b hb
  obtain ⟨o, ho, rfl⟩ := List.getElem_of_mem hb
  have := h o ho
  rwa [List.getD_eq_getElem _ _ ho] at this

/-- **Paired local tensors are related for the island sites** when the decoders read every output of the listed
readouts of the second, all of which carry a variable. -/
theorem unitsRefX_of_pairs (fc : Fin S.coupons → Bool) {U' : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}
    (hl : ReadsAlignedLen fc U' D) (hall : ∀ u ∈ U', fc u.1 = false → ∀ o < u.2.2.length, u.2.2.getD o false = true) :
    ∀ {U : List (WrapUnit S)}, List.Forall₂ (UnitPair fc) U U' → UnitsRefX fc U U' D := by
  induction hl with
  | nil => intro U hU; cases hU; exact .nil
  | @forced u' U' D hu _ ih =>
      intro U hU
      cases hU with
      | cons hp hU =>
          rcases hp with rfl | ⟨e, -, -, hf⟩
          · exact .forced hu (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hU)
          · rw [e, hu] at hf; cases hf
  | @readout k a g U' D dk m hk hm _ ih =>
      intro U hU
      have hg := all_true_of_getD (hall (k, a, g) List.mem_cons_self hk)
      cases hU with
      | @cons u _ _ _ hp hU =>
          have ih' := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hU
          rcases hp with rfl | ⟨e1, e2, e3, -⟩
          · exact .readout hk rfl hg hm ih'
          · obtain ⟨k', a', f⟩ := u
            simp only at e1 e2 e3
            subst e1 e2
            exact .readout hk e3 hg hm ih'

theorem forall₂_map_pairs {α β : Type} {R : β → β → Prop} (f g : α → β) :
    ∀ (L : List α), (∀ x ∈ L, R (f x) (g x)) → List.Forall₂ R (L.map f) (L.map g)
  | [], _ => .nil
  | x :: L, h => .cons (h x List.mem_cons_self) (forall₂_map_pairs f g L fun y hy => h y (List.mem_cons_of_mem _ hy))

end Pairs

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (K : RecordKit)

/-- **The local tensors of the expansion of a detached tree**: its inclusion, its equality tensor of one leg, those of
its tree and its equality tensor of two legs, each with its legs. -/
theorem wrapUnits_detached {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}
    (hlp : ∀ j o a, legPiece (leg i j o a) = true) (legs : ℕ → Option (List Item × List Item))
    (env : ℕ → Option (CExpr P.R.signature)) {t : RTree} {w : ℕ} {c : CExpr P.R.signature}
    (h : Cat.nodePlus ws leg K legs env i (.detached t w) = some c) :
    ∃ (m : Letter) (ki k₁ k₂ : Fin P.R.signature.coupons) (tm : CExpr P.R.signature × ℕ),
      (K.detached t ws w).src = [m] ∧ Cat.inclusion (Cat.side m) m = some ki ∧ Cat.eqOne (Cat.side m) = some k₁ ∧
      Cat.eqTwo (Cat.side m) = some k₂ ∧ Cat.treeMap ws leg i (Cat.side m) t 2 = some tm ∧
      wrapUnits c = unitAtLeg leg i (0, ki, Cat.wl m, [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]) ::
        unitAtLeg leg i (1, k₁, [], [Cat.colourLetter (Cat.side m) false]) :: (wrapUnits tm.1 ++
          [unitAtLeg leg i (tm.2, k₂, [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false], [])]) := by
  simp only [PlusCatalogue.nodePlus] at h
  split at h
  · rename_i m hm
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, -, rfl⟩ := h
    simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hincl hone htwo
    obtain ⟨ki, hki, rfl⟩ := hincl
    obtain ⟨k₁, hk₁, rfl⟩ := hone
    obtain ⟨k₂, hk₂, rfl⟩ := htwo
    refine ⟨m, ki, k₁, k₂, tm, hm, hki, hk₁, hk₂, htm, ?_⟩
    rw [wrapUnits_wrapOcc_comp Cat ws (leg i 0) (hlp 0),
      wrapUnits_comp_of_not (fun k g e => by cases e), wrapUnits_tensor, wrapUnits_tensor,
      wrapUnits_comp_of_not (treeMap_not_occComp Cat ws _ t 2 tm htm), wrapUnits_wrapOcc Cat ws (leg i 1) (hlp 1),
      wrapUnits_comp_of_not (fun k g e => by cases e), wrapUnits_tensor, wrapUnits_tensor,
      wrapUnits_wrapOcc Cat ws (leg i tm.2) (hlp tm.2), wrapUnits_noOcc (noOccLeaves_crossLeft Cat ws _ _ _),
      wrapUnits_noOcc (noOccLeaves_idPorts Cat ws _), chainFlags_readsAt, chainFlags_readsAt]
    simp [unitAtLeg, show ∀ p : ℕ × Bool, wrapUnits (CExpr.identity (S := P.R.signature) p) = [] from fun _ => rfl]
  · cases h

section Record

variable (Ev : EvalData (P := P)) (r : Record)

theorem stdLegS_addStarts_of_fwdNode (starts : ℕ → ℕ → ℕ → Bool) {i j : ℕ} (h : Record.fwdNode r i j = false) :
    Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i j =
      Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) i j := by
  funext o a
  refine (stdLegS_addStarts_eq Cat K r starts ?_ a).symm
  unfold Record.bwdOut
  rw [h, Bool.false_and]

theorem unitAt_congr {leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}
    (e : ℕ × Fin P.R.signature.coupons × Word × Word) (h : leg i e.1 = leg' i e.1) : unitAtLeg leg i e = unitAtLeg leg' i e := by
  unfold unitAtLeg; rw [h]

/-- **The decoders of an island core pair with the listed readouts of `D⁺` with readers on the added legs.** -/
theorem readsAlignedLen_detached (fc : Fin P.R.signature.coupons → Bool) (starts : ℕ → ℕ → ℕ → Bool)
    (hlen : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr P.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
        (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core))
    {i : ℕ} {t : RTree} {w : ℕ} {env : ℕ → Option (CExpr P.R.signature)} {c' cp : CExpr P.R.signature}
    (hi : r.exprs.getD i (.cup 0) = .detached t w)
    (hc' : evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w = some c')
    (hcp : Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
        (r.exprLegs K) env i (.detached t w) = some cp) :
    ReadsAlignedLen fc (wrapUnits cp).tail (decoderUnits c') := by
  have hcp' := hcp
  simp only [PlusCatalogue.nodePlus] at hcp'
  split at hcp'
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hcp'
    obtain ⟨incl, hincl, one, -, tm, -, two, -, l, -, rfl⟩ := hcp'
    have hc'' := hc'
    simp only [evalIsland, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc''
    obtain ⟨sg, -, c, hcore, rfl⟩ := hc''
    simp only [islandCore, Option.map_eq_some_iff] at hcore
    obtain ⟨e, -, rfl⟩ := hcore
    have hl := hlen env i t w _ _ _ _ _ hi hcp hc'
    have hlp : ∀ o a, legPiece (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) i 0 o a)
        = true := fun o a => legPiece_stdLegS Cat r.program _ _ i 0 o a
    simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hincl
    obtain ⟨ki, -, rfl⟩ := hincl
    rw [wrapUnits_wrapOcc_comp Cat r.program _ hlp, List.tail_cons]
    rw [decoderUnits_island Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i 0)
      (fun o a => legPiece_stdLegS Cat r.program _ _ i 0 o a)]
    exact hl
  · cases hcp'

/-- **The island sites of a detached tree refine along the new variables of its expansion** with readers on the added
legs, when the decoders of its island core pair with the listed readouts in order, the inclusion of a bank wire read
forwards and the equality tensors are forced, no listed readout is forced, and no readout wire has the string of the
two legs of an equality tensor of three legs. -/
theorem islandSitesB_detached_refF {d : ℕ} (fc : Fin P.R.signature.coupons → Bool) (c₁ : Fin d)
    (starts : ℕ → ℕ → ℕ → Bool)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin P.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hfcR : ∀ s k kk, Cat.readout s k = some kk → fc kk = false)
    (hwire : ∀ s k, Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false])
    (hlen : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr P.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
        (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core))
    {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    {env env' : ℕ → Option (CExpr P.R.signature)} {c cp c' : CExpr P.R.signature}
    (hc : Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
      (.detached t w) = some c)
    (hcp : Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
      (r.exprLegs K) env' i (.detached t w) = some cp)
    (hc' : evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w = some c') :
    ∃ emb, SiteRefF (islandSitesB fc c₁ c c') (islandSitesB fc c₁ cp c') emb (varFlags c cp) := by
  have hlp : ∀ j o a, legPiece ((Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) i j o a) = true := fun j o a => legPiece_stdLegS Cat r.program _ _ i j o a
  have hlp' : ∀ j o a, legPiece ((Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) i j o a) = true := fun j o a => legPiece_stdLegS Cat r.program _ _ i j o a
  have hlo : ∀ j o a, LegOne ((Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) i j o a) := fun j o a => legOne_stdLegS Cat r.program _ _ i j o a
  have hlo' : ∀ j o a, LegOne ((Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) i j o a) := fun j o a => legOne_stdLegS Cat r.program _ _ i j o a
  have hflags := detached_tail_flags Cat K (r.exprLegs K) env' fc r starts hfcE hi hcp
  have hal := readsAlignedLen_detached Cat K Ev r fc starts hlen hi hc' hcp
  have e1 : ∀ (lg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (en : ℕ → Option (CExpr P.R.signature)),
      Cat.nodePlus r.program lg K (r.exprLegs K) en i (.detached t w) =
        Cat.nodePlus r.program lg K (r.exprLegs K) (fun _ => none) i (.detached t w) := by
    intro lg en; simp only [PlusCatalogue.nodePlus]
  rw [e1] at hc hcp
  have hrel := nodePlus_legRel Cat r.program (leg₁ := (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts)) (leg₂ := (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts))) K (r.exprLegs K)
    (env₁ := fun _ => none) (env₂ := fun _ => none) (fun _ => .none) i (.detached t w)
  rw [hc, hcp] at hrel
  have hLU : LegRel LegUp c cp := by
    cases hrel with
    | some hr => exact LegRel.mono (fun c d h => by
        obtain ⟨i, j, o, a, rfl, rfl⟩ := h; exact stdLegS_legUp Cat K r starts i j o a) hr
  obtain ⟨hF, -⟩ := varFlags_units hLU (unitsOnly_nodePlus Cat r.program hlo K _ _ hc)
    (unitsOnly_nodePlus Cat r.program hlo' K _ _ hcp)
  rw [hF]
  obtain ⟨m, ki, k₁, k₂, tm, hm, hki, hk₁, hk₂, htm, hw⟩ := wrapUnits_detached Cat r.program K hlp _ _ hc
  obtain ⟨m', ki', k₁', k₂', tm', hm', hki', hk₁', hk₂', htm', hw'⟩ := wrapUnits_detached Cat r.program K hlp' _ _ hcp
  rw [hm] at hm'
  simp only [List.cons.injEq, and_true] at hm'
  subst hm'
  rw [hki] at hki'; cases hki'
  rw [hk₁] at hk₁'; cases hk₁'
  rw [hk₂] at hk₂'; cases hk₂'
  have hs1 := treeMap_snd Cat r.program _ t 2 tm htm
  have hs2 := treeMap_snd Cat r.program _ t 2 tm' htm'
  obtain ⟨L, hL1, hL2, hL3⟩ := treeMap_unitList Cat r.program hlp hlp' _ t 2 tm tm' htm htm'
  have h0 : (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) i 0 = (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) i 0 := stdLegS_addStarts_detached Cat K r starts hi
  have h1 : (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) i 1 = (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) i 1 := by
    refine stdLegS_addStarts_of_fwdNode Cat K r starts ?_
    unfold Record.fwdNode
    rw [hi]
    simp only [List.any_eq_false, beq_iff_eq]
    intro jp hjp h
    have := (le_of_mem_readoutLegs [] t 2).1 jp hjp
    omega
  have h2 : (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) i tm.2 = (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) i tm.2 := by
    refine stdLegS_addStarts_of_fwdNode Cat K r starts ?_
    unfold Record.fwdNode
    rw [hi]
    simp only [List.any_eq_false, beq_iff_eq]
    intro jp hjp h
    obtain ⟨k, hk⟩ := mem_localWords_of_readoutLegs Cat [] (Cat.side m) t 2 jp hjp
    have := ((localWords_spec (Cat := Cat) (Cat.side m) t 2).2.1 _ hk).2
    simp only at this
    omega
  rw [← unitAt_congr _ h0, hL2, hs2, ← hs1] at hw'
  rw [hL1] at hw
  rw [hw'] at hflags hal
  refine islandSitesB_refF fc c₁ hw hw' (hfc m ki (hK _ _ _ _ hm) hki) ?_
  refine unitsRefX_of_pairs fc hal hflags (.cons (Or.inl (unitAt_congr _ h1))
    (List.rel_append (forall₂_map_pairs _ _ L fun e he => ?_) (.cons (Or.inl (unitAt_congr _ h2)) .nil)))
  obtain ⟨hmem, hkind⟩ := hL3 e he
  rcases hkind with ⟨hd, he2⟩ | ⟨k, hk, he2⟩
  · left
    refine unitAt_congr _ (stdLegS_addStarts_of_fwdNode Cat K r starts ?_)
    rw [he2] at hmem
    exact fwdNode_eqDup_detached Cat r hi (hwire _) hmem
  · right
    obtain ⟨e1, e21, e22⟩ := e
    simp only at he2 hmem hk
    subst he2
    have hlw := legWords_of_mem_localWords Cat K r hi hm hmem
    have hb : Record.bwdOut Cat K r i e1 0 = false := by
      unfold Record.bwdOut
      rw [hlw]
      simp
    refine ⟨rfl, ?_, ?_, hfcR _ _ _ hk⟩
    · simp only [unitAtLeg, legFlagsOf]
      rw [stdLegS_addStarts_eq Cat K r starts hb]
    · simp [unitAtLeg, length_legFlagsOf]

end Record

end SymPlGH.Paper.Section14Record
