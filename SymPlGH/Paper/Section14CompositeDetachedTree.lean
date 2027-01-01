module

public import SymPlGH.Paper.Section14CompositeTreeSplit

/-!
# The disc of a detached tree is right (Section 14.10, Lemma 14.43, 'Trees')

By induction over the tree, the disc of every subtree is a disc of the family with the port `A^∨ A A` and the string
of the dual items of the subtree as its front, whose parts denote values and whose term has the value of the bent
loop map of the subtree (`detTree_ok`); a cup can be placed in it at every gap of the dual items (`detTree_place`).
At the top the disc of the tree has the value of the map `φ_ψ` (`detached_ok`, `detached_place`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open scoped BigOperators

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ} {vl : Piece P → NVal}

section Subtrees

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A listed readout with `d` absorbed crossings** is a disc of a subtree that is right, with the string of its
node as its front. -/
theorem detRead_ok {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = SymPlGH.Decision.Even.Exist.wholeWord wk a) (h : PieceHyps Cat ws dimE)
    (hl : LegsRead Cat ws leg) (hB : Backward ws)
    (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)), detRead Cat ws leg i s k d p j G = some D → p < ws.length →
      Cat.ReadSpell ws s k d p → (∀ a ∈ Cat.flatW (ws.word p), ¬ (plusKinds Cat ws).colour a) →
      ∃ v, Cat.readoutV dimE ws s k d p = some v ∧
        Disc.front (plusKinds Cat ws) D = WordNode.dualWord (Cat.flatW (ws.word p)) ∧
        SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s D v
  | 0, p, j, G, D, hD, hp, hsp, hc => by
      simp only [detRead, Option.map_eq_some_iff] at hD
      obtain ⟨e, he, rfl⟩ := hD
      obtain ⟨kk, hk, hd⟩ := cden_occSelAt h hl i j he
        (fun kk e => by
          obtain ⟨h1, h2⟩ := Cat.readout_words s k kk e
          exact ⟨by rw [h1, ← colourLetter_false]; rfl, h2⟩)
        (by simp) (h.wlListed _)
      have hsp' : Cat.wl (Cat.readoutWire s k) = WordNode.dualWord (Cat.flatW (ws.word p)) := hsp
      refine ⟨couponVal kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)),
        by simp [PlusCatalogue.readoutV, hk], by simp [readDisc0, Disc.front, Body.front, hsp'], ?_⟩
      exact read0_ok h hv hvl s hp hd rfl rfl hsp' (by rw [hsp']; exact old_dual (old_flat h _ hc))
  | d + 1, p, j, G, D, hD, hp, hsp, hc => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, hxz, D', hD', rfl⟩ := hD
      obtain ⟨-, hx, hz⟩ := readoutSplit_lt hB hxz
      obtain ⟨hpe, hsp'⟩ := hsp xz hxz
      have hcz : ∀ a ∈ Cat.flatW (ws.word xz.2), ¬ (plusKinds Cat ws).colour a :=
        fun a ha => hc a (by rw [hpe]; simp [ha])
      have hcx : ∀ a ∈ Cat.flatW (ws.word xz.1), ¬ (plusKinds Cat ws).colour a :=
        fun a ha => hc a (by rw [hpe]; simp [ha])
      obtain ⟨v, hv', hfr, hok⟩ := detRead_ok hwl h hl hB hv hvl hPA i s k d xz.2 j _ D' hD' hz hsp' hcz
      obtain ⟨hs1, hs2⟩ := split_ok hwl h hB hv hvl hPA s hx true
        (wrapCuts (oflat Cat ws xz.1 true).length (oflat Cat ws xz.2 true).length G)
        (by simpa [oflat] using old_dual (old_flat h _ hcx)) hok
      refine ⟨_, ?_, ?_, hs1⟩
      · simp [PlusCatalogue.readoutV, hxz, hv', crossTm, oflat, dualWord_dualWord_v]
      · rw [hs2, hfr, hpe]
        simp [oflat, dualWord_dualWord_v]

theorem pws_ports_append (l1 l2 : List Item) :
    Cat.pws ws (Cat.ports ws (l1 ++ l2)) = Cat.pws ws (Cat.ports ws l1) ++ Cat.pws ws (Cat.ports ws l2) := by
  simp [PlusCatalogue.pws, PlusCatalogue.ports]

theorem pws_ports_node {q : ℕ} (hq : q < ws.length) (b : Bool) :
    Cat.pws ws (Cat.ports ws [Item.node q b]) =
      if b then WordNode.dualWord (Cat.flatW (ws.word q)) else Cat.flatW (ws.word q) := by
  simp [PlusCatalogue.pws, PlusCatalogue.ports, PlusCatalogue.itemPorts, port_flat hq]

theorem pws_ports_wrap (x y : Item) (m : List Item) :
    Cat.pws ws (Cat.ports ws (x :: m ++ [y])) =
      Cat.pws ws (Cat.ports ws [x]) ++ (Cat.pws ws (Cat.ports ws m) ++ Cat.pws ws (Cat.ports ws [y])) := by
  simp [PlusCatalogue.pws, PlusCatalogue.ports]

theorem dualItems_wrap (a b : Item) (m : List Item) :
    dualItems (a :: m ++ [b]) = b.dual :: dualItems m ++ [a.dual] := by
  simp [dualItems]

theorem dualItems_append' (l1 l2 : List Item) : dualItems (l1 ++ l2) = dualItems l2 ++ dualItems l1 := by
  simp [dualItems]

theorem not_colour_of_dual {X : Word} (h : ∀ a ∈ WordNode.dualWord X, ¬ (plusKinds Cat ws).colour a) :
    ∀ a ∈ X, ¬ (plusKinds Cat ws).colour a := by
  intro a ha
  have := not_colour_flip' (Cat := Cat) (ws := ws) (h (a.1, !a.2) (by
    simp only [WordNode.dualWord, List.mem_map, List.mem_reverse]; exact ⟨a, ha, rfl⟩))
  simpa using this

mutual
/-- **The disc of a subtree is right** (Section 14.10, Lemma 14.43, 'Trees'), with the string of the dual items of the
subtree as its front. -/
theorem detTree_ok {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = SymPlGH.Decision.Even.Exist.wholeWord wk a) (h : PieceHyps Cat ws dimE)
    (hl : LegsRead Cat ws leg) (hB : Backward ws)
    (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ), detTree Cat ws leg i s t j G = some (D, j') →
      t.NodesBelow ws.length → RTree.SpellsV Cat ws s t → ∀ l, t.items = some l →
      (∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems l)), ¬ (plusKinds Cat ws).colour a) →
      ∃ tm, Cat.treeV dimE ws s t = some tm ∧
        Disc.front (plusKinds Cat ws) D = Cat.pws ws (Cat.ports ws (dualItems l)) ∧
        SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s D tm
  | .equality cs, j, G, D, j', hD, hb, hsp, l, hlt, hc => by
      simp only [detTree] at hD
      simp only [PlusCatalogue.treeV]
      exact detForest_ok hwl h hl hB hv hvl hPA i s cs j G D j' hD hb hsp l hlt hc
  | .crossing _ p inv c, j, G, D, j', hD, hb, hsp, l, hlt, hc => by
      simp only [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨dc, hdc, hdd⟩ := hD
      obtain ⟨hp, hbc⟩ := hb
      simp only [RTree.items, Option.map_eq_some_iff] at hlt
      obtain ⟨lc, hlc, rfl⟩ := hlt
      have hfl := pws_ports_node (Cat := Cat) (ws := ws) hp
      obtain ⟨rfl, -⟩ := Prod.mk.inj hdd
      cases inv
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hc ⊢
        rw [dualItems_wrap, pws_ports_wrap] at hc ⊢
        simp only [Item.dual, Bool.not_true, Bool.not_false, hfl, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        obtain ⟨tm, htm, hfr, hok⟩ := detTree_ok hwl h hl hB hv hvl hPA i s c j _ dc.1 dc.2 hdc hbc hsp lc hlc
          (fun a ha => hc a (by simp [ha]))
        obtain ⟨hs1, hs2⟩ := split_ok hwl h hB hv hvl hPA s hp true _
          (by simpa [oflat] using old_dual (old_flat h _ (not_colour_of_dual (fun a ha => hc a (by simp [ha]))))) hok
        refine ⟨_, ?_, ?_, hs1⟩
        · simp [PlusCatalogue.treeV, htm, crossTm, oflat, dualWord_dualWord_v]
        · rw [hs2, hfr]; simp [oflat, dualWord_dualWord_v]
      · simp only [↓reduceIte, Bool.not_true] at hc ⊢
        rw [dualItems_wrap, pws_ports_wrap] at hc ⊢
        simp only [Item.dual, Bool.not_true, Bool.not_false, hfl, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        obtain ⟨tm, htm, hfr, hok⟩ := detTree_ok hwl h hl hB hv hvl hPA i s c j _ dc.1 dc.2 hdc hbc hsp lc hlc
          (fun a ha => hc a (by simp [ha]))
        obtain ⟨hs1, hs2⟩ := split_ok hwl h hB hv hvl hPA s hp false _
          (by simpa [oflat] using old_flat h _ (fun a ha => hc a (by simp [ha]))) hok
        refine ⟨_, ?_, ?_, hs1⟩
        · simp [PlusCatalogue.treeV, htm, crossTm, oflat]
        · rw [hs2, hfr]; simp [oflat]
  | .readout _ k p d, j, G, D, j', hD, hb, hsp, l, hlt, hc => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hD
      obtain ⟨D', hD', rfl, -⟩ := hD
      simp only [RTree.items, Option.some.injEq] at hlt
      subst hlt
      have hfl := pws_ports_node (Cat := Cat) (ws := ws) hb true
      simp only [dualItems, List.reverse_singleton, List.map_singleton, Item.dual, Bool.not_false, hfl,
        ↓reduceIte] at hc ⊢
      obtain ⟨v, hv', hfr, hok⟩ := detRead_ok leg hwl h hl hB hv hvl hPA i s k d p j G D' hD' hb hsp
        (not_colour_of_dual hc)
      exact ⟨v, hv', hfr, hok⟩
  | .corner _, j, G, D, j', hD, _, _, _, _, _ => by simp [detTree] at hD

/-- **The disc of the further subtrees at an equality tensor is right.** -/
theorem detForest_ok {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = SymPlGH.Decision.Even.Exist.wholeWord wk a) (h : PieceHyps Cat ws dimE)
    (hl : LegsRead Cat ws leg) (hB : Backward ws)
    (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ), detForest Cat ws leg i s cs j G = some (D, j') →
      cs.NodesBelow ws.length → RForest.SpellsV Cat ws s cs → ∀ l, cs.items = some l →
      (∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems l)), ¬ (plusKinds Cat ws).colour a) →
      ∃ tm, Cat.forestV dimE ws s cs = some tm ∧
        Disc.front (plusKinds Cat ws) D = Cat.pws ws (Cat.ports ws (dualItems l)) ∧
        SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s D tm
  | .nil, j, G, D, j', hD, _, _, _, _, _ => by simp [detForest] at hD
  | .cons t .nil, j, G, D, j', hD, hb, hsp, l, hlt, hc => by
      simp only [detForest] at hD
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hlt
      obtain ⟨lt, hlt', l0, hl0, rfl⟩ := hlt
      simp only [RForest.items, Option.some.injEq] at hl0
      subst hl0
      simp only [List.append_nil] at hc ⊢
      simp only [PlusCatalogue.forestV]
      exact detTree_ok hwl h hl hB hv hvl hPA i s t j G D j' hD hb.1 hsp.1 lt hlt' hc
  | .cons t (.cons t' rest), j, G, D, j', hD, hb, hsp, l, hlt, hc => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨dup, hdup, tj, htj, rj, hrj, hDD⟩ := hD
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hlt
      obtain ⟨lt, hlt', lr, hlr, rfl⟩ := hlt
      rw [dualItems_append', pws_ports_append] at hc ⊢
      obtain ⟨vt, hvt, hft, okt⟩ := detTree_ok hwl h hl hB hv hvl hPA i s t (j + 1) _ tj.1 tj.2 htj hb.1 hsp.1 lt hlt'
        (fun a ha => hc a (by simp [ha]))
      obtain ⟨vr, hvr, hfr, okr⟩ := detForest_ok hwl h hl hB hv hvl hPA i s (.cons t' rest) tj.2 G rj.1 rj.2 hrj hb.2
        hsp.2 lr (by simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff]; exact hlr)
        (fun a ha => hc a (by simp [ha]))
      obtain ⟨kd, hkd, hdd⟩ := cden_occAt h hl i j hdup
        (fun kk e => by
          obtain ⟨h1, h2⟩ := Cat.eqDup_words s kk e
          exact ⟨by rw [h1, colourLetter_false]; rfl, by rw [h2, colourLetter_false]; rfl⟩)
        (by simp) (by simp)
      simp only [Prod.mk.injEq] at hDD
      obtain ⟨rfl, -⟩ := hDD
      refine ⟨_, by simp [PlusCatalogue.forestV, hkd, hvt, hvr], ?_,
        eq_ok h hv hvl hPA s hdd rfl rfl okr okt⟩
      simp [eqDisc, Disc.front, Body.front, hfr, hft]
end

/-- **The top of a detached tree**: the last local tensor followed by the bent loop map of the tree is the map
`φ_ψ`: the inclusion, the tree hung from the equality tensor of one leg beside the loop, the loop passing the strings,
and the equality tensor of two legs. -/
theorem topPhi_eqOn (A : Letter) (I E1 E2 tm CL CLY : NVal) (U F : Word) (Ys : List Word) (hYs : Ys.flatten = F)
    (hIs : I.src = U) (hIt : I.tgt = [(A.1, !A.2), A]) (hE1s : E1.src = []) (hE1t : E1.tgt = [A])
    (hE2s : E2.src = [(A.1, !A.2), A]) (hE2t : E2.tgt = []) (hts : tm.src = [A]) (htt : tm.tgt = F)
    (hCs : CL.src = F ++ [A]) (hCt : CL.tgt = A :: F) (hCL : NVal.EqOn dimE CL CLY) :
    NVal.EqOn dimE
      (NVal.comp dimE (NVal.comp dimE I (NVal.comp dimE ((NVal.idOn [(A.1, !A.2)]).tensor (E1.tensor (NVal.idOn [A])))
          ((bentOne dimE (A.1, !A.2) A E2).tensor ((NVal.idOn [A]).tensor (NVal.idOn [A])))))
        (bentV dimE (A.1, !A.2) A (NVal.comp dimE (NVal.tensor tm (NVal.idOn [A])) CL) F))
      (NVal.comp dimE I (NVal.comp dimE ((NVal.idOn [(A.1, !A.2)]).tensor
          ((NVal.comp dimE E1 tm).tensor (NVal.idOn [A])))
        (NVal.comp dimE ((NVal.idOn [(A.1, !A.2)]).tensor CLY) (E2.tensor (idPortsV Ys))))) := by
  have hb2 : (bentOne dimE (A.1, !A.2) A E2).src = [(A.1, !A.2)] := bentOne_src _ A E2 hE2s
  have hb2t : (bentOne dimE (A.1, !A.2) A E2).tgt = [(A.1, !A.2)] := bentOne_tgt _ A E2 hE2t
  have Ls : (NVal.comp dimE (NVal.tensor tm (NVal.idOn [A])) CL).src = [A, A] := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, hts]
  have Lt : (NVal.comp dimE (NVal.tensor tm (NVal.idOn [A])) CL).tgt = A :: F := by simp [NVal.comp, hCt]
  have e0 : NVal.EqOn dimE (NVal.comp dimE I (NVal.comp dimE ((NVal.idOn [(A.1, !A.2)]).tensor (E1.tensor (NVal.idOn [A])))
          ((bentOne dimE (A.1, !A.2) A E2).tensor ((NVal.idOn [A]).tensor (NVal.idOn [A])))))
      (NVal.comp dimE I (NVal.comp dimE ((NVal.idOn [(A.1, !A.2)]).tensor (E1.tensor (NVal.idOn [A])))
          ((bentOne dimE (A.1, !A.2) A E2).tensor (NVal.idOn [A, A])))) :=
    NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.comp (NVal.EqOn.refl _)
      (NVal.EqOn.tensor (NVal.EqOn.refl _) (tensor_idOn_eqOn [A] [A])) (by simp [NVal.tensor, NVal.idOn, hE1t, hb2]))
      (by simp [NVal.comp, NVal.tensor, NVal.idOn, hIt, hE1s])
  refine (NVal.EqOn.comp e0 (NVal.EqOn.refl _) (by
    simp [NVal.comp, NVal.tensor, NVal.idOn, bentV, hb2t, hts])).trans ?_
  refine (top_bent_eqOn (A.1, !A.2) A rfl I E1 E2 _ U F hIs hIt hE1s hE1t hE2s hE2t Ls Lt).trans ?_
  refine NVal.EqOn.comp (NVal.EqOn.refl I) ?_ (by simp [NVal.comp, NVal.tensor, NVal.idOn, hIt, hE1s])
  -- the inner composite
  have eL : NVal.EqOn dimE (NVal.comp dimE (E1.tensor (NVal.idOn [A])) (NVal.comp dimE (NVal.tensor tm (NVal.idOn [A])) CL))
      (NVal.comp dimE ((NVal.comp dimE E1 tm).tensor (NVal.idOn [A])) CLY) := by
    refine (NVal.comp_assoc_eqOn _ _ _ (by simp [NVal.tensor, NVal.idOn, hE1t, hts])
      (by simp [NVal.tensor, NVal.idOn, htt, hCs])).symm.trans ?_
    exact NVal.EqOn.comp (tensor_comp_idOn_eqOn E1 tm [A] (by rw [hE1t, hts])).symm hCL
      (by simp [NVal.comp, NVal.tensor, NVal.idOn, htt, hCs])
  refine (NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl _) eL) (NVal.EqOn.tensor (NVal.EqOn.refl E2)
      (by rw [← hYs]; exact (idPortsV_eqOn Ys).symm)) (by simp [NVal.comp, NVal.tensor, NVal.idOn, hCt, hE2s])).trans ?_
  refine (NVal.EqOn.comp (idOn_tensor_comp_eqOn [(A.1, !A.2)] _ CLY (by
      simp [NVal.comp, NVal.tensor, NVal.idOn, hCL.1.symm, hCs, htt])) (NVal.EqOn.refl _)
    (by simp [NVal.comp, NVal.tensor, NVal.idOn, hCL.2.1.symm, hCt, hE2s, idPortsV_src, hYs])).trans ?_
  exact NVal.comp_assoc_eqOn _ _ _ (by simp [NVal.comp, NVal.tensor, NVal.idOn, hCL.1.symm, hCs, htt])
    (by simp [NVal.tensor, NVal.idOn, hCL.2.1.symm, hCt, hE2s, idPortsV_src, hYs])

/-- **The disc of a detached tree is right** (Section 14.10, Lemma 14.43, 'Trees'): a disc of the family with the
string of the wire as its port and the string of the dual items as its front, whose parts denote values, and whose
term has the value of the map `φ_ψ`. -/
theorem detached_ok {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = SymPlGH.Decision.Even.Exist.wholeWord wk a) (h : PieceHyps Cat ws dimE)
    (hl : LegsRead Cat ws leg) (hB : Backward ws)
    (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) {i : ℕ} {m : Letter} {t : RTree}
    {Δ : Disc Letter (Piece P)} {G : List ℕ} (hΔ : detachedDisc Cat ws leg i m t G = some Δ) (hb : t.NodesBelow ws.length)
    (hsp : RTree.SpellsV Cat ws (Cat.side m) t) {l : List Item} (hlt : t.items = some l)
    (hc : ∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems l)), ¬ (plusKinds Cat ws).colour a) :
    ∃ tm, Cat.treeV dimE ws (Cat.side m) t = some tm ∧ (Cat.inclusion (Cat.side m) m).isSome ∧
      Δ.Valid (plusKinds Cat ws) ∧ Δ.port = Cat.wl m ∧
      Disc.front (plusKinds Cat ws) Δ = Cat.pws ws (Cat.ports ws (dualItems l)) ∧
      TermDen (Cat := Cat) (ws := ws) (Disc.term (plusKinds Cat ws) Δ) ∧
      NVal.EqOn dimE (Term.val dimE vl (Disc.term (plusKinds Cat ws) Δ))
        (Cat.phiV dimE m tm ((Cat.ports ws (dualItems l)).map (portWordAt (Cat.plusProgram ws)))) := by
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
  obtain ⟨incl, hincl, one, hone, dt, hdt, two, htwo, rfl⟩ := hΔ
  obtain ⟨tm, htm, hfr, ok⟩ := detTree_ok leg hwl h hl hB hv hvl hPA i (Cat.side m) t 2 G dt.1 dt.2 hdt hb hsp l hlt hc
  obtain ⟨dv, dp, ds, dtt, dd, dold, de⟩ := ok
  have hAv := colourLetter_true_eq Cat (Cat.side m)
  have hwl := fun kk e => Cat.inclusion_words (Cat.side m) m kk e
  obtain ⟨ki, hki, hdi⟩ := cden_occAt h hl i 0 hincl
    (fun kk e => ⟨(hwl kk e).1, by rw [(hwl kk e).2]; simp [PlusCatalogue.colourLetter]⟩) (h.wlListed _)
    (listed_cons_mk (Cat.colourLetter_mem (Cat.side m) true) (listed_colour (Cat.side m) false))
  obtain ⟨ko, hko, hdo⟩ := cden_occAt h hl i 1 hone
    (fun kk e => ⟨(Cat.eqOne_words _ kk e).1, by rw [(Cat.eqOne_words _ kk e).2, colourLetter_false]; rfl⟩)
    (by simp) (listed_colour (Cat.side m) false)
  obtain ⟨kt, hkt, hdt2⟩ := cden_occAt h hl i dt.2 htwo
    (fun kk e => ⟨by rw [(Cat.eqTwo_words _ kk e).1]; simp [PlusCatalogue.colourLetter], (Cat.eqTwo_words _ kk e).2⟩)
    (listed_cons_mk (Cat.colourLetter_mem (Cat.side m) true) (listed_colour (Cat.side m) false)) (by simp)
  have hTD := pieceDen_top (dimE := dimE) h (Cat.side m) hdi hdo hdt2 rfl rfl rfl rfl rfl rfl (h.wlListed m)
  have hF : Disc.front (plusKinds Cat ws) dt.1 =
      ((Cat.ports ws (dualItems l)).map (portWordAt (Cat.plusProgram ws))).flatten := by
    rw [hfr, pws_eq]
  refine ⟨tm, htm, by rw [hki]; rfl, ?_, rfl, ?_, ?_, ?_⟩
  · refine ⟨⟨dv, trivial⟩, .atom _ rfl, trivial, rfl, ?_, .inl (by simp [Term.atoms])⟩
    simp [Term.tgt, Body.src, plusKinds, topPiece, dp]
  · simp [Disc.front, Body.front, hfr]
  · simp only [Disc.term, Body.term]
    exact termDen_comp (termDen_atom hTD) (termDen_tensor dd (termDen_ident (fun a ha => by simp at ha)))
  · simp only [Disc.term, Body.term, Term.val]
    have vt : (Term.val dimE vl (Disc.term (plusKinds Cat ws) dt.1)).src = detPort Cat (Cat.side m) := by
      rw [Term.val_src hv, (Disc.term_typed _ _ dv).2.1, dp]
    refine (NVal.EqOn.comp (hvl _ _ hTD) (NVal.tensor_unit_eqOn _) (by
      rw [hv.tgt]; simp only [NVal.tensor, NVal.idOn, vt, List.append_nil]; rfl)).trans ?_
    simp only [PlusCatalogue.phiV, hki, hko, hkt, optVal]
    rw [hAv]
    refine (NVal.EqOn.comp (NVal.EqOn.refl _) de ?_).trans ?_
    · simp [NVal.comp, NVal.tensor, NVal.idOn, bentOne, bentV, detPort, couponVal, vt, hAv]
    exact topPhi_eqOn _ _ _ _ tm _ _ (Cat.wl m) _ _ hF.symm rfl rfl rfl rfl rfl rfl ds dtt
      (crossLeftV_one_src Cat dimE (Cat.side m) _) (crossLeftV_one_tgt Cat dimE (Cat.side m) _)
      (hPA (Cat.side m) _ _ (by rw [← hF]; simp) (fun a ha => (dold a (by simpa using ha)).1))

theorem placeable_zero'' (Δ : Disc Letter (Piece P)) : Disc.Placeable (plusKinds Cat ws) Δ 0 := by
  cases Δ <;> exact Or.inl rfl

theorem placeable_end'' (Δ : Disc Letter (Piece P)) {n : ℕ} (h : (Disc.front (plusKinds Cat ws) Δ).length ≤ n) :
    Disc.Placeable (plusKinds Cat ws) Δ n := by
  cases Δ <;> exact Or.inr (Or.inl h)

theorem cut_wrap {α : Type} {a b : α} {m c₁ c₂ : List α} (h : a :: (m ++ [b]) = c₁ ++ c₂) :
    c₁ = [] ∨ c₂ = [] ∨ ∃ c₁' c₂', c₁ = a :: c₁' ∧ c₂ = c₂' ++ [b] ∧ m = c₁' ++ c₂' := by
  rcases c₁ with _ | ⟨x, c₁'⟩
  · exact Or.inl rfl
  · simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases List.eq_nil_or_concat c₂ with rfl | ⟨c₂', y, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · simp only [List.concat_eq_append] at h ⊢
      rw [← List.append_assoc] at h
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at h2
      subst h2
      exact Or.inr (Or.inr ⟨c₁', c₂', rfl, rfl, h1⟩)

theorem cut_single {α : Type} {x : α} {c₁ c₂ : List α} (h : [x] = c₁ ++ c₂) : c₁ = [] ∨ c₂ = [] := by
  rcases c₁ with _ | ⟨y, c₁'⟩
  · exact Or.inl rfl
  · simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨-, h⟩ := h
    exact Or.inr (List.append_eq_nil_iff.mp h.symm).2

theorem len_pws_ports (l : List Item) (c₁ c₂ : List Item) (h : l = c₁ ++ c₂) :
    (Cat.pws ws (Cat.ports ws l)).length =
      (Cat.pws ws (Cat.ports ws c₁)).length + (Cat.pws ws (Cat.ports ws c₂)).length := by
  rw [h, pws_ports_append, List.length_append]

mutual
/-- **A cup can be placed in the disc of a subtree at every gap of its dual items.** -/
theorem detTree_place {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = SymPlGH.Decision.Even.Exist.wholeWord wk a) (h : PieceHyps Cat ws dimE)
    (hl : LegsRead Cat ws leg) (hB : Backward ws)
    (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ), detTree Cat ws leg i s t j G = some (D, j') →
      t.NodesBelow ws.length → RTree.SpellsV Cat ws s t → ∀ l, t.items = some l →
      (∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems l)), ¬ (plusKinds Cat ws).colour a) →
      ∀ c₁ c₂, dualItems l = c₁ ++ c₂ → Disc.Placeable (plusKinds Cat ws) D (Cat.pws ws (Cat.ports ws c₁)).length
  | .equality cs, j, G, D, j', hD, hb, hsp, l, hlt, hc => by
      simp only [detTree] at hD
      exact detForest_place hwl h hl hB hv hvl hPA i s cs j G D j' hD hb hsp l hlt hc
  | .crossing key p inv c, j, G, D, j', hD, hb, hsp, l, hlt, hc => by
      obtain ⟨tm, -, hfr, -⟩ := detTree_ok leg hwl h hl hB hv hvl hPA i s (.crossing key p inv c) j G D j' hD hb hsp
        l hlt hc
      have hD' := hD
      simp only [detTree, Option.map_eq_some_iff] at hD'
      obtain ⟨dc, hdc, hdd⟩ := hD'
      obtain ⟨rfl, -⟩ := Prod.mk.inj hdd
      have hlt' := hlt
      simp only [RTree.items, Option.map_eq_some_iff] at hlt'
      obtain ⟨lc, hlc, rfl⟩ := hlt'
      have hcc : ∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems lc)), ¬ (plusKinds Cat ws).colour a := fun a ha => by
        apply hc; split_ifs <;> (rw [dualItems_wrap, pws_ports_wrap]; simp [ha])
      obtain ⟨tc, -, hfc, -⟩ := detTree_ok leg hwl h hl hB hv hvl hPA i s c j _ dc.1 dc.2 hdc hb.2 hsp lc hlc hcc
      have hp := hb.1
      obtain ⟨hsp', hlt''⟩ := refsCut_spell hwl hB (p + 1) p (!inv)
        (wrapCuts (oflat Cat ws p (!inv)).length (dualItemsLen Cat ws c.items) G) hp
      intro c₁ c₂ hcut
      have hd : ∀ (x y : Item), dualItems (x :: (lc ++ [y])) = y.dual :: (dualItems lc ++ [x.dual]) := by
        intro x y; simp [dualItems]
      have gen : ∀ (x y : Item), Cat.pws ws (Cat.ports ws [y.dual]) = oflat Cat ws p (!inv) →
          dualItems (x :: (lc ++ [y])) = c₁ ++ c₂ →
          Disc.front (plusKinds Cat ws) (crossWraps Cat ws s (refsCut Cat ws (p + 1) p (!inv)
            (wrapCuts (oflat Cat ws p (!inv)).length (dualItemsLen Cat ws c.items) G)) dc.1) =
            Cat.pws ws (Cat.ports ws (dualItems (x :: (lc ++ [y])))) →
          Disc.Placeable (plusKinds Cat ws) (crossWraps Cat ws s (refsCut Cat ws (p + 1) p (!inv)
            (wrapCuts (oflat Cat ws p (!inv)).length (dualItemsLen Cat ws c.items) G)) dc.1)
            (Cat.pws ws (Cat.ports ws c₁)).length := by
        intro x y hXp hc' hfr'
        rw [hd] at hc'
        rcases cut_wrap hc' with rfl | rfl | ⟨c₁', c₂', rfl, rfl, hm⟩
        · exact placeable_zero'' _
        · refine placeable_end'' _ ?_
          rw [hfr', hd, hc', List.append_nil]
        · have e1 : Cat.pws ws (Cat.ports ws (y.dual :: c₁')) =
              Cat.pws ws (Cat.ports ws [y.dual]) ++ Cat.pws ws (Cat.ports ws c₁') := by
            rw [show y.dual :: c₁' = [y.dual] ++ c₁' from rfl, pws_ports_append]
          rw [e1, List.length_append, hXp]
          convert placeable_crossWraps (Cat := Cat) s hB _ dc.1 _ hlt'' ?_ ?_ using 2
          · rw [hsp']
          · rw [hfc, hm, pws_ports_append, List.length_append]; omega
          · exact detTree_place hwl h hl hB hv hvl hPA i s c j _ dc.1 dc.2 hdc hb.2 hsp lc hlc hcc c₁' c₂' hm
      cases inv
      · exact gen _ _ (by simp only [Item.dual, Bool.not_false, Bool.not_true]; rw [pws_ports_node hp]; simp [oflat])
          hcut hfr
      · exact gen _ _ (by simp only [Item.dual, Bool.not_false, Bool.not_true]; rw [pws_ports_node hp]; simp [oflat])
          hcut hfr
  | .readout _ k p d, j, G, D, j', hD, hb, hsp, l, hlt, hc => by
      simp only [RTree.items, Option.some.injEq] at hlt
      subst hlt
      obtain ⟨tm, -, hfr, -⟩ := detTree_ok leg hwl h hl hB hv hvl hPA i s (.readout _ k p d) j G D j' hD hb hsp _ rfl hc
      intro c₁ c₂ hcut
      simp only [dualItems, List.reverse_singleton, List.map_singleton] at hcut
      rcases cut_single hcut with rfl | rfl
      · exact placeable_zero'' D
      · simp only [List.append_nil] at hcut
        subst hcut
        refine placeable_end'' D ?_
        rw [hfr]; simp [dualItems]
  | .corner _, j, G, D, j', hD, _, _, _, _, _ => by simp [detTree] at hD

/-- **A cup can be placed in the disc of the further subtrees at every gap of their dual items.** -/
theorem detForest_place {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = SymPlGH.Decision.Even.Exist.wholeWord wk a) (h : PieceHyps Cat ws dimE)
    (hl : LegsRead Cat ws leg) (hB : Backward ws)
    (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ), detForest Cat ws leg i s cs j G = some (D, j') →
      cs.NodesBelow ws.length → RForest.SpellsV Cat ws s cs → ∀ l, cs.items = some l →
      (∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems l)), ¬ (plusKinds Cat ws).colour a) →
      ∀ c₁ c₂, dualItems l = c₁ ++ c₂ → Disc.Placeable (plusKinds Cat ws) D (Cat.pws ws (Cat.ports ws c₁)).length
  | .nil, j, G, D, j', hD, _, _, _, _, _ => by simp [detForest] at hD
  | .cons t .nil, j, G, D, j', hD, hb, hsp, l, hlt, hc => by
      simp only [detForest] at hD
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hlt
      obtain ⟨lt, hlt', l0, hl0, rfl⟩ := hlt
      simp only [RForest.items, Option.some.injEq] at hl0
      subst hl0
      simp only [List.append_nil] at hc ⊢
      exact detTree_place hwl h hl hB hv hvl hPA i s t j G D j' hD hb.1 hsp.1 lt hlt' hc
  | .cons t (.cons t' rest), j, G, D, j', hD, hb, hsp, l, hlt, hc => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨dup, hdup, tj, htj, rj, hrj, hDD⟩ := hD
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hlt
      obtain ⟨lt, hlt', lr, hlr, rfl⟩ := hlt
      rw [dualItems_append', pws_ports_append] at hc
      have hlr' : (RForest.cons t' rest).items = some lr := by
        simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff]; exact hlr
      have hct : ∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems lt)), ¬ (plusKinds Cat ws).colour a :=
        fun a ha => hc a (by simp [ha])
      have hcr : ∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems lr)), ¬ (plusKinds Cat ws).colour a :=
        fun a ha => hc a (by simp [ha])
      obtain ⟨-, -, hft, -⟩ := detTree_ok leg hwl h hl hB hv hvl hPA i s t (j + 1) _ tj.1 tj.2 htj hb.1 hsp.1 lt hlt' hct
      obtain ⟨-, -, hfr, -⟩ := detForest_ok leg hwl h hl hB hv hvl hPA i s (.cons t' rest) tj.2 G rj.1 rj.2 hrj hb.2 hsp.2
        lr hlr' hcr
      simp only [Prod.mk.injEq] at hDD
      obtain ⟨rfl, -⟩ := hDD
      intro c₁ c₂ hcut
      rw [dualItems_append'] at hcut
      right; right
      rcases List.append_eq_append_iff.mp hcut with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · rw [h1, pws_ports_append]
        by_cases h0 : (Cat.pws ws (Cat.ports ws a')).length = 0
        · left
          refine ⟨by rw [hfr]; simp [h0], placeable_end'' _ (by rw [hfr]; simp [h0])⟩
        · right
          refine ⟨by rw [hfr]; simp; omega, ?_⟩
          left
          rw [hfr, List.length_append, Nat.add_sub_cancel_left]
          refine ⟨by rw [hft, h2, pws_ports_append, List.length_append]; omega, ?_⟩
          exact detTree_place hwl h hl hB hv hvl hPA i s t (j + 1) _ tj.1 tj.2 htj hb.1 hsp.1 lt hlt' hct a' c₂ h2
      · left
        refine ⟨by rw [hfr, h1, pws_ports_append, List.length_append]; omega, ?_⟩
        exact detForest_place hwl h hl hB hv hvl hPA i s (.cons t' rest) tj.2 G rj.1 rj.2 hrj hb.2 hsp.2 lr hlr' hcr c₁ c'
          h1
end

/-- **A cup can be placed in the disc of a detached tree at every gap of its dual items.** -/
theorem detached_place {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = SymPlGH.Decision.Even.Exist.wholeWord wk a) (h : PieceHyps Cat ws dimE)
    (hl : LegsRead Cat ws leg) (hB : Backward ws)
    (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) {i : ℕ} {m : Letter} {t : RTree}
    {Δ : Disc Letter (Piece P)} {G : List ℕ} (hΔ : detachedDisc Cat ws leg i m t G = some Δ) (hb : t.NodesBelow ws.length)
    (hsp : RTree.SpellsV Cat ws (Cat.side m) t) {l : List Item} (hlt : t.items = some l)
    (hc : ∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems l)), ¬ (plusKinds Cat ws).colour a) :
    ∀ c₁ c₂, dualItems l = c₁ ++ c₂ → Disc.Placeable (plusKinds Cat ws) Δ (Cat.pws ws (Cat.ports ws c₁)).length := by
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
  obtain ⟨incl, -, one, -, dt, hdt, two, -, rfl⟩ := hΔ
  obtain ⟨-, -, hfr, -⟩ := detTree_ok leg hwl h hl hB hv hvl hPA i _ t 2 G dt.1 dt.2 hdt hb hsp l hlt hc
  intro c₁ c₂ hcut
  right; right; left
  refine ⟨by rw [hfr, len_pws_ports _ c₁ c₂ hcut]; omega, ?_⟩
  exact detTree_place leg hwl h hl hB hv hvl hPA i _ t 2 G dt.1 dt.2 hdt hb hsp l hlt hc c₁ c₂ hcut

end Subtrees

end SymPlGH.Paper.Section14Composite
