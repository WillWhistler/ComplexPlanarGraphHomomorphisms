module

public import SymPlGH.Paper.Section14RecordPlusEvalSitesLen

/-!
# The sites of `D⁺` are its variables, node by node (Section 14.10; Lemma 14.23)

At the legs of the expansion (`PlusCatalogue.stdLegS`), every node of the expressions that has an expansion
(`PlusCatalogue.plusFrom`) has sites (`sitesFrom` of `pubNodeSites`), as many as the variables of its expansion. The
proof follows the expansion node by node: the identities, cups, caps and crossings carry no variable, a local tensor
with its legs carries those of `wrapSites` (`length_varKinds_wrapOcc`), a listed readout those of its occurrence
whatever its absorbed crossings, a detached tree those of its inclusion, its equality tensors and its readouts, a
transport the reader of its target letter, and the other nodes those of their arms. At the root the sites are as
many as the variables of the expansion `D⁺` (`length_pubSites`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## The pieces without variables -/

@[simp] theorem varKinds_idPorts : ∀ l : List (ℕ × Bool), CExpr.varKinds (Cat.idPorts ws l) = []
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by
      simp only [PlusCatalogue.idPorts, CExpr.varKinds, List.nil_append]
      exact varKinds_idPorts (_ :: l)

@[simp] theorem varKinds_cupPorts : ∀ l : List (ℕ × Bool), CExpr.varKinds (Cat.cupPorts ws l) = []
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by
      simp only [PlusCatalogue.cupPorts, CExpr.varKinds, List.nil_append, List.append_nil]
      exact varKinds_cupPorts (_ :: l)

@[simp] theorem varKinds_capPorts : ∀ l : List (ℕ × Bool), CExpr.varKinds (Cat.capPorts ws l) = []
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by
      simp only [PlusCatalogue.capPorts, CExpr.varKinds, varKinds_idPorts, List.nil_append, List.append_nil]
      exact varKinds_capPorts (_ :: l)

@[simp] theorem varKinds_crossP (s c : Bool) (p : ℕ × Bool) : CExpr.varKinds (Cat.crossProgram ws s c p) = [] := rfl

@[simp] theorem varKinds_crossPinv (s c : Bool) (p : ℕ × Bool) : CExpr.varKinds (Cat.crossPinv ws s c p) = [] := by
  simp [PlusCatalogue.crossPinv, CExpr.varKinds]

@[simp] theorem varKinds_crossLeftRev (s c : Bool) :
    ∀ l : List (ℕ × Bool), CExpr.varKinds (Cat.crossLeftRev ws s c l) = []
  | [] => rfl
  | _ :: l => by
      simp [PlusCatalogue.crossLeftRev, CExpr.varKinds, PlusCatalogue.crossLeft1, varKinds_crossLeftRev s c l]

@[simp] theorem varKinds_crossLeft (s c : Bool) (l : List (ℕ × Bool)) :
    CExpr.varKinds (Cat.crossLeft ws s c l) = [] := varKinds_crossLeftRev Cat ws s c l.reverse

@[simp] theorem varKinds_crossRight (s c : Bool) :
    ∀ l : List (ℕ × Bool), CExpr.varKinds (Cat.crossRight ws s c l) = []
  | [] => rfl
  | _ :: l => by
      simp [PlusCatalogue.crossRight, CExpr.varKinds, PlusCatalogue.crossRight1, varKinds_crossRight s c l]

/-! ## Local tensors, readouts and trees -/

variable (sel starts : ℕ → ℕ → ℕ → Bool) (K : RecordKit)

/-- **A local tensor of the expansion has its sites**, as many as its variables. -/
theorem occAt_sites {i j : ℕ} {k : Option (Fin P.R.signature.coupons)} {u v : Word} (forced : Bool)
    {c : CExpr P.R.signature} (h : Cat.occAt ws (Cat.stdLegS ws sel starts) i j k u v = some c) :
    ∃ l, occSites (fun i j o => sel i j o || starts i j o) k i j u v forced = some l ∧
      l.length = (CExpr.varKinds c).length := by
  unfold PlusCatalogue.occAt at h
  obtain ⟨k', rfl, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, rfl, (length_varKinds_wrapOcc Cat ws sel starts i j k' u v forced).symm⟩

/-- **A listed readout with its absorbed crossings has the sites of its occurrence.** -/
theorem readoutMap_sites (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) {c : CExpr P.R.signature},
      Cat.readoutMap ws (Cat.stdLegS ws sel starts) i s k d p j = some c →
      ∃ l, readoutSites Cat (fun i j o => sel i j o || starts i j o) i s k j = some l ∧
        l.length = (CExpr.varKinds c).length
  | 0, p, j, c, h => occAt_sites Cat ws sel starts false h
  | d + 1, p, j, c, h => by
      unfold PlusCatalogue.readoutMap at h
      obtain ⟨xz, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨inner, hin, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨l, hl, hlen⟩ := readoutMap_sites i s k d xz.2 j hin
      refine ⟨l, hl, ?_⟩
      simp [CExpr.varKinds, hlen]

mutual
/-- **A tree of a detached tree has its sites**, with the same counter, as many as its variables. -/
theorem treeMap_sites (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) {c : CExpr P.R.signature} {j' : ℕ},
      Cat.treeMap ws (Cat.stdLegS ws sel starts) i s t j = some (c, j') →
      ∃ l rs, treeSites Cat (fun i j o => sel i j o || starts i j o) i s t j = some ((l, rs), j') ∧
        l.length = (CExpr.varKinds c).length
  | .equality cs, j, c, j', h => by
      unfold PlusCatalogue.treeMap at h
      unfold treeSites
      exact forestMap_sites i s cs j h
  | .crossing _ p inv t, j, c, j', h => by
      unfold PlusCatalogue.treeMap at h
      obtain ⟨cj, hcj, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨l, rs, hl, hlen⟩ := treeMap_sites i s t j hcj
      refine ⟨l, rs, by unfold treeSites; exact hl, ?_⟩
      simp [CExpr.varKinds, hlen]
  | .readout _ k p d, j, c, j', h => by
      unfold PlusCatalogue.treeMap at h
      obtain ⟨e, he, hce⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hce
      obtain ⟨rfl, rfl⟩ := hce
      obtain ⟨l, hl, hlen⟩ := readoutMap_sites Cat ws sel starts i s k d p j he
      exact ⟨l, _, by unfold treeSites; rw [hl]; rfl, hlen⟩
  | .corner _, j, c, j', h => by
      unfold PlusCatalogue.treeMap at h
      cases h

/-- The further legs of an equality tensor have their sites, with the same counter. -/
theorem forestMap_sites (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) {c : CExpr P.R.signature} {j' : ℕ},
      Cat.forestMap ws (Cat.stdLegS ws sel starts) i s cs j = some (c, j') →
      ∃ l rs, forestSites Cat (fun i j o => sel i j o || starts i j o) i s cs j = some ((l, rs), j') ∧
        l.length = (CExpr.varKinds c).length
  | .nil, j, c, j', h => by
      unfold PlusCatalogue.forestMap at h
      cases h
  | .cons t .nil, j, c, j', h => by
      unfold PlusCatalogue.forestMap at h
      unfold forestSites
      exact treeMap_sites i s t j h
  | .cons t (.cons t' rest), j, c, j', h => by
      unfold PlusCatalogue.forestMap at h
      obtain ⟨dup, hdup, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tj, htj, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rj, hrj, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨ld, hld, hdlen⟩ := occAt_sites Cat ws sel starts true hdup
      obtain ⟨lt, rst, hlt, htlen⟩ := treeMap_sites i s t (j + 1) (c := tj.1) (j' := tj.2) htj
      obtain ⟨lr, rsr, hlr, hrlen⟩ := forestMap_sites i s (.cons t' rest) tj.2 (c := rj.1) (j' := rj.2) hrj
      refine ⟨ld ++ lr ++ lt, rsr ++ rst, ?_, ?_⟩
      · unfold forestSites
        rw [hld]
        simp only [Option.bind_some]
        rw [hlt]
        simp only [Option.bind_some]
        rw [hlr]
        rfl
      · simp [CExpr.varKinds, hdlen, htlen, hrlen]
end

/-! ## The sides of a rotation -/

theorem length_varKinds_transF (M : ℕ) : ∀ D : List (ℕ × Bool), (CExpr.varKinds (Cat.transF ws D M)).length = D.length
  | [] => rfl
  | [_] => rfl
  | a :: b :: L => by
      have ih := length_varKinds_transF M (b :: L)
      simp only [PlusCatalogue.transF, CExpr.varKinds, PlusCatalogue.transB, varKinds_idPorts, List.length_append,
        List.length_cons, List.length_nil] at ih ⊢
      omega

theorem length_sideSites (i : ℕ) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item)
    (xs : List SiteKey) (x : CExpr P.R.signature) (hx : xs.length = (CExpr.varKinds x).length) :
    (sideSites Cat ws i D ok wires tgtWires xs).length =
      (CExpr.varKinds (Cat.sideE ws D ok wires tgtWires x)).length := by
  unfold sideSites PlusCatalogue.sideE
  split_ifs
  swap
  · exact hx
  rcases wires with _ | ⟨w, _ | ⟨w2, rest⟩⟩ <;> rcases tgtWires with _ | ⟨v, _ | ⟨v2, rest'⟩⟩
  all_goals try (simpa [sideCoreSites, PlusCatalogue.sideCore] using hx)
  all_goals try (simp [sideCoreSites, PlusCatalogue.sideCore]; done)
  · cases w with
    | node p b => cases v <;> simpa [sideCoreSites, PlusCatalogue.sideCore] using hx
    | wire a =>
        cases v with
        | node p b => simpa [sideCoreSites, PlusCatalogue.sideCore] using hx
        | wire b =>
            simp only [sideCoreSites, PlusCatalogue.sideCore]
            rcases hw : Cat.wl a with _ | ⟨⟨N, bN⟩, _ | ⟨y, ys⟩⟩
            · simpa [hw] using hx
            · cases bN <;> simp only [hw] <;> split_ifs <;>
                simp [transSites, CExpr.varKinds, length_varKinds_transF, dualPorts, hx]
            · simpa [hw] using hx

/-! ## Nodes -/

/-- **A node of the expansion has its sites**, as many as its variables, when every earlier node with an expansion
has its sites, as many as its variables. -/
theorem nodePlus_sites (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (envS : ℕ → Option (List SiteKey))
    (henv : ∀ j c, env j = some c → ∃ l, envS j = some l ∧ l.length = (CExpr.varKinds c).length) (i : ℕ) :
    ∀ (e : ENode) {c : CExpr P.R.signature}, Cat.nodePlus ws (Cat.stdLegS ws sel starts) K legs env i e = some c →
      ∃ l, pubNodeSites Cat ws (fun i j o => sel i j o || starts i j o) K legs envS i e = some l ∧
        l.length = (CExpr.varKinds c).length
  | .fixed t s g, c, h => occAt_sites Cat ws sel starts false h
  | .fixedMap t s g, c, h => occAt_sites Cat ws sel starts false h
  | .cup p, c, h => by
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at h
      subst h
      exact ⟨[], rfl, rfl⟩
  | .ident p, c, h => by
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at h
      subst h
      exact ⟨[], rfl, rfl⟩
  | .rotMap tR tL j k, c, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hR, xL, hL, xJ, hJ, lR, hlR', lL, hlL', lJ, hlJ', cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt,
        rfl⟩ := h
      obtain ⟨sR, hsR, eR⟩ := henv _ _ hR
      obtain ⟨sL, hsL, eL⟩ := henv _ _ hL
      obtain ⟨sJ, hsJ, eJ⟩ := henv _ _ hJ
      refine ⟨sideSites Cat ws i (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 sL ++
        sideSites Cat ws i (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 sR ++ sJ,
        by simp only [pubNodeSites, hsR, hsL, hsJ, hlR', hlL', hlJ', hcJ, hcR, hc_l, hcLt, hcRt,
          Option.bind_some, Option.map_some], ?_⟩
      have e1 := length_sideSites Cat ws i (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 sL
        xL eL
      have e2 := length_sideSites Cat ws i (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 sR
        xR eR
      simp only [CExpr.varKinds, List.length_append, varKinds_idPorts, varKinds_cupPorts, varKinds_capPorts,
        List.length_nil, e1, e2, eJ]
      omega
  | .juxt a b, c, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      obtain ⟨lx, hlx, ex⟩ := henv _ _ hx
      obtain ⟨ly, hly, ey⟩ := henv _ _ hy
      exact ⟨lx ++ ly, by simp [pubNodeSites, hlx, hly], by simp [CExpr.varKinds, ex, ey]⟩
  | .mtensor a b, c, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      obtain ⟨lx, hlx, ex⟩ := henv _ _ hx
      obtain ⟨ly, hly, ey⟩ := henv _ _ hy
      exact ⟨lx ++ ly, by simp [pubNodeSites, hlx, hly], by simp [CExpr.varKinds, ex, ey]⟩
  | .placeCup p a n, c, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, -, -, -, -, rfl⟩ := h
      obtain ⟨lx, hlx, ex⟩ := henv _ _ hx
      exact ⟨lx, by simp [pubNodeSites, hlx], by simp [CExpr.varKinds, ex]⟩
  | .rotate a n, c, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, -, -, -, -, rfl⟩ := h
      obtain ⟨lx, hlx, ex⟩ := henv _ _ hx
      exact ⟨lx, by simp [pubNodeSites, hlx], by simp [CExpr.varKinds, ex]⟩
  | .close a n p, c, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, -, -, -, -, -, -, rfl⟩ := h
      obtain ⟨lx, hlx, ex⟩ := henv _ _ hx
      exact ⟨lx, by simp [pubNodeSites, hlx], by simp [CExpr.varKinds, ex]⟩
  | .apply m a, c, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      obtain ⟨lx, hlx, ex⟩ := henv _ _ hx
      obtain ⟨ly, hly, ey⟩ := henv _ _ hy
      exact ⟨lx ++ ly, by simp [pubNodeSites, hlx, hly], by simp [CExpr.varKinds, ex, ey]⟩
  | .mcomp a b, c, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      obtain ⟨lx, hlx, ex⟩ := henv _ _ hx
      obtain ⟨ly, hly, ey⟩ := henv _ _ hy
      exact ⟨lx ++ ly, by simp [pubNodeSites, hlx, hly], by simp [CExpr.varKinds, ex, ey]⟩
  | .scalar _ a, c, h => by
      simp only [PlusCatalogue.nodePlus] at h
      exact henv _ _ h
  | .bend a n, c, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, -, -, -, -, rfl⟩ := h
      obtain ⟨lx, hlx, ex⟩ := henv _ _ hx
      exact ⟨lx, by simp [pubNodeSites, hlx], by simp [CExpr.varKinds, ex]⟩
  | .transport p w inv, c, h => by
      refine ⟨[SiteKey.leg i 0 0], rfl, ?_⟩
      simp only [PlusCatalogue.nodePlus] at h
      split at h <;> (try split_ifs at h) <;>
        first
        | (simp only [Option.some.injEq] at h; subst h; simp [CExpr.varKinds])
        | cases h
  | .detached t w, c, h => by
      simp only [PlusCatalogue.nodePlus] at h
      simp only [pubNodeSites, detachedSites]
      split at h
      · rename_i m hm
        rw [hm]
        dsimp only
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, -, rfl⟩ := h
        obtain ⟨li, hli, ei⟩ := occAt_sites Cat ws sel starts true hincl
        obtain ⟨lo, hlo, eo⟩ := occAt_sites Cat ws sel starts true hone
        obtain ⟨lt, rs, hlt, et⟩ := treeMap_sites Cat ws sel starts i (Cat.side m) t 2 (c := tm.1) (j' := tm.2) htm
        obtain ⟨lw, hlw, ew⟩ := occAt_sites Cat ws sel starts true htwo
        refine ⟨li ++ lo ++ lt ++ lw, ?_, ?_⟩
        · rw [hli]
          simp only [Option.bind_some]
          rw [hlo]
          simp only [Option.bind_some]
          rw [hlt]
          simp only [Option.bind_some]
          rw [hlw]
          rfl
        · simp [CExpr.varKinds, ei, eo, et, ew]
      · cases h

/-! ## The nodes of a record -/

/-- **The nodes with an expansion have their sites**, as many as their variables, along the expressions of a
record. -/
theorem plusFrom_sites (legs : ℕ → Option (List Item × List Item)) :
    ∀ (es : List ENode) (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (accS : List (Option (List SiteKey))),
      acc.length = accS.length →
      (∀ j c, acc.getD j none = some c → ∃ l, accS.getD j none = some l ∧ l.length = (CExpr.varKinds c).length) →
      ∀ j c, (Cat.plusFrom ws (Cat.stdLegS ws sel starts) K legs i acc es).getD j none = some c →
        ∃ l, (sitesFrom (pubNodeSites Cat ws (fun i j o => sel i j o || starts i j o) K legs) i accS es).getD j none =
          some l ∧ l.length = (CExpr.varKinds c).length
  | [], _, _, _, _, hacc => hacc
  | e :: es, i, acc, accS, hl, hacc => by
      simp only [PlusCatalogue.plusFrom, sitesFrom]
      refine plusFrom_sites legs es (i + 1) _ _ (by simp [hl]) ?_
      intro j c hj
      by_cases hjl : j < acc.length
      · rw [List.getD_append _ _ _ _ hjl] at hj
        rw [List.getD_append _ _ _ _ (hl ▸ hjl)]
        exact hacc j c hj
      · by_cases hje : j = acc.length
        · subst hje
          rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self] at hj
          rw [hl, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
          simp only [List.getD_cons_zero] at hj ⊢
          exact nodePlus_sites Cat ws sel starts K legs _ _ hacc i e hj
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at hj
          cases hj

/-- **The sites of `D⁺` are as many as its variables**: at the root of a record with an expansion. -/
theorem length_pubSites (r : Record) {c : CExpr P.R.signature}
    (h : (Cat.plusFrom r.program (Cat.stdLegS r.program sel starts) K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode
      none = some c) :
    (Record.pubSites Cat (fun i j o => sel i j o || starts i j o) K r).length = (CExpr.varKinds c).length := by
  obtain ⟨l, hl, hlen⟩ := plusFrom_sites Cat r.program sel starts K (r.exprLegs K) r.exprs 0 [] [] rfl
    (fun j c h => by simp at h) r.rootNode c h
  unfold Record.pubSites
  rw [hl]
  exact hlen

end SymPlGH.Paper.Section14Record
