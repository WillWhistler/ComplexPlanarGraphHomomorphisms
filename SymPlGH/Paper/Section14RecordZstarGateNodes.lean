module

public import SymPlGH.Paper.Section14RecordZstarGateFrames
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeFixed
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingVars

/-!
# The readers and the kept selections of the evaluation expression, node by node (Section 14.10,
Lemma 14.46; Lemma 14.37)

The evaluation expression of a node, with its sites of the comparison, **reads and selects well with its kept
selections forward** (`NodeInv`) when the evaluation expressions of the earlier nodes do: a fixed tensor read at its
outputs is a chain of legs of dual readers and identities before its coupon, followed by the reader layer of its
outputs, whose kept positions are the legs carrying a variable, read forwards (`nodeInv_fixed`); a detached tree by
hypothesis; and every other node puts frames around the expressions of its arguments (`nodeInv_step`). Along the
expressions of a record (`nodeInv_jointFrom`) this gives the root (`nodeInv_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Chains

variable {n : ℕ} {S : CouponSignature n}

theorem srcChain_kept (mk : ℕ → Letter → Bool) : ∀ (o : ℕ) (w : Word) (j : ℕ),
    (srcChain mk o w)[j]? ≠ some none → j < w.length → ∃ a, w[j]? = some a ∧ mk (o + j) a = true
  | _, [], j, _, hj => by simp at hj
  | o, a :: rest, j, h, hj => by
      unfold srcChain at h
      cases j with
      | zero =>
          refine ⟨a, rfl, ?_⟩
          split at h
          · simpa using ‹mk o a = true›
          · simp at h
      | succ j =>
          have hj' : j < rest.length := by simpa using hj
          have h' : (srcChain mk (o + 1) rest)[j]? ≠ some none := by
            split at h
            · simp only [List.getElem?_cons_succ] at h
              exact getElem?_shiftSrc_ne 1 _ j h
            · simpa using h
          obtain ⟨b, hb, hm⟩ := srcChain_kept mk (o + 1) rest j h' hj'
          exact ⟨b, by simpa using hb, by rwa [show o + (j + 1) = o + 1 + j by omega]⟩

end Chains

section Nodes

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (wsE : WordProgram) (ob : Fin P.R.letters → Bool)
  (rootK : CExpr P.R.signature → Prop) {d : ℕ}

/-- **The invariant of a node**: its evaluation expression reads well and selects well, its sites have one source
per variable, and its kept selections are forward. -/
def NodeInv (c : CExpr P.R.signature) (s : List (Option ℕ) × List (Option (Fin d))) : Prop :=
  RdGood wsE ob Cat.transLabel rootK c ∧ SelGood c ∧ s.1.length = nVars c ∧ SelMaskAt ob c s.1

variable {Cat wsE ob rootK}

theorem nodeInv_comp {x y : CExpr P.R.signature} {sx sy : List (Option ℕ) × List (Option (Fin d))}
    (hx : NodeInv Cat wsE ob rootK x sx) (hy : NodeInv Cat wsE ob rootK y sy) :
    NodeInv Cat wsE ob rootK (.comp x y) (catSites sx sy) :=
  ⟨.comp hx.1 hy.1, .comp hx.2.1 hy.2.1, by simp [catSites, shiftSrc, hx.2.2.1, hy.2.2.1, nVars_comp_sites],
    selMaskAt_comp hx.2.2.2 hy.2.2.2 hx.2.2.1⟩

theorem nodeInv_tensor {x y : CExpr P.R.signature} {sx sy : List (Option ℕ) × List (Option (Fin d))}
    (hx : NodeInv Cat wsE ob rootK x sx) (hy : NodeInv Cat wsE ob rootK y sy) :
    NodeInv Cat wsE ob rootK (.tensor x y) (catSites sx sy) :=
  ⟨.tensor hx.1 hy.1, .tensor hx.2.1 hy.2.1, by simp [catSites, shiftSrc, hx.2.2.1, hy.2.2.1, nVars_tensor_sites],
    selMaskAt_tensor hx.2.2.2 hy.2.2.2 hx.2.2.1⟩

theorem nodeInv_compL {f x : CExpr P.R.signature} {s : List (Option ℕ) × List (Option (Fin d))}
    (hf : PFrame Cat wsE ob rootK f) (hn : nVars f = 0) (hx : NodeInv Cat wsE ob rootK x s) :
    NodeInv Cat wsE ob rootK (.comp f x) s :=
  ⟨.comp hf.1 hx.1, .comp hf.2.1 hx.2.1, by rw [nVars_comp_sites, hn, hx.2.2.1, Nat.zero_add],
    selMaskAt_frame hx.2.2.2 hf.2.2 hn (Or.inl ⟨fun _ => rfl, fun _ _ => rfl⟩)⟩

theorem nodeInv_compR {f x : CExpr P.R.signature} {s : List (Option ℕ) × List (Option (Fin d))}
    (hf : PFrame Cat wsE ob rootK f) (hn : nVars f = 0) (hx : NodeInv Cat wsE ob rootK x s) :
    NodeInv Cat wsE ob rootK (.comp x f) s :=
  ⟨.comp hx.1 hf.1, .comp hx.2.1 hf.2.1, by rw [nVars_comp_sites, hn, hx.2.2.1, Nat.add_zero],
    selMaskAt_frame hx.2.2.2 hf.2.2 hn (Or.inr ⟨fun _ => rfl, fun _ _ => rfl⟩)⟩

theorem nodeInv_tensorL {f x : CExpr P.R.signature} {s : List (Option ℕ) × List (Option (Fin d))}
    (hf : PFrame Cat wsE ob rootK f) (hn : nVars f = 0) (hx : NodeInv Cat wsE ob rootK x s) :
    NodeInv Cat wsE ob rootK (.tensor f x) s :=
  ⟨.tensor hf.1 hx.1, .tensor hf.2.1 hx.2.1, by rw [nVars_tensor_sites, hn, hx.2.2.1, Nat.zero_add],
    selMaskAt_frame hx.2.2.2 hf.2.2 hn (Or.inl ⟨fun _ => rfl, fun _ _ => rfl⟩)⟩

theorem nodeInv_tensorR {f x : CExpr P.R.signature} {s : List (Option ℕ) × List (Option (Fin d))}
    (hf : PFrame Cat wsE ob rootK f) (hn : nVars f = 0) (hx : NodeInv Cat wsE ob rootK x s) :
    NodeInv Cat wsE ob rootK (.tensor x f) s :=
  ⟨.tensor hx.1 hf.1, .tensor hx.2.1 hf.2.1, by rw [nVars_tensor_sites, hn, hx.2.2.1, Nat.add_zero],
    selMaskAt_frame hx.2.2.2 hf.2.2 hn (Or.inr ⟨fun _ => rfl, fun _ _ => rfl⟩)⟩

theorem nodeInv_frame {c : CExpr P.R.signature} (hc : PFrame Cat wsE ob rootK c) :
    NodeInv Cat wsE ob rootK c (reflN (d := d) (CExpr.varKinds c).length) :=
  ⟨hc.1, hc.2.1, by simp [reflN, nVars], selMaskAt_noSel hc.2.2 _⟩

end Nodes

section Fixed

variable {P : PlusData} {Cat : PlusCatalogue P} {wsE : WordProgram} {ob : Fin P.R.letters → Bool}
  {rootK : CExpr P.R.signature → Prop} {d : ℕ}

theorem selGood_legsDual : ∀ {c : CExpr P.R.signature}, LegsDual wsE ob c → SelGood c
  | _, .nil _ => .atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  | _, .read _ h => .tensor (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
      (selGood_legsDual h)
  | _, .ident _ h => .tensor (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
      (selGood_legsDual h)

theorem noSel_legsDual {c : CExpr P.R.signature} (h : LegsDual wsE ob c) : NoSel c := fun o q ls hm => by
  rcases legsDual_leaf h o _ hm with ⟨a, ha⟩ | ⟨p, hp⟩
  · simp at ha
  · simp at hp

theorem selMaskAt_select_chain (ws : WordProgram) (hob : ∀ a, ob (P.X.letterOf a) = a.2)
    (lg : ℕ → Letter → CExpr P.R.signature) (off : ℕ) (v : Word)
    (hrd : ∀ j a, v[j]? = some a → isReadLeg (lg (off + j) a) = true → a.2 = false) :
    SelMaskAt ob (CExpr.select (S := P.R.signature) (v.map P.X.letterOf)) (chainSrc (Cat.readsAt ws lg off v)) := by
  intro vb o q ls j x hm hv hk
  simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.select.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hv
  obtain ⟨j', hj', ⟨-, hjj⟩, rfl⟩ := hv
  have hjj' : j' = j := by omega
  subst hjj'
  rw [List.length_map] at hj'
  rw [show vb + j' - vb = j' by omega] at hk
  rw [readsAt_eq_legChain Cat ws lg, chainSrc_legChain _ _ (fun _ _ h => by cases h)] at hk
  obtain ⟨a, ha, hm⟩ := srcChain_kept _ off v j' hk hj'
  refine ⟨P.X.letterOf a, by simp [ha], ?_⟩
  rw [hob]
  exact hrd j' a ha hm

/-- **A fixed tensor read at its outputs reads and selects well with its kept selections forward.** -/
theorem nodeInv_fixed (ws : WordProgram) (hob : ∀ a, ob (P.X.letterOf a) = a.2)
    (lg : ℕ → Letter → CExpr P.R.signature) (k : Fin P.R.signature.coupons) (u v : Word)
    (hL : LegsDual wsE ob (Cat.readsAt ws lg 0 u)) (hocc : rootK (.occ k))
    (hrd : ∀ j a, v[j]? = some a → isReadLeg (lg (u.length + j) a) = true → a.2 = false) :
    NodeInv Cat wsE ob rootK
      (.comp (Cat.readsAt ws lg 0 u) (.comp (.occ k) (.select (v.map P.X.letterOf))))
      (catSites (reflN (d := d) (CExpr.varKinds (Cat.readsAt ws lg 0 u)).length)
        (catSites (reflN 1) (chainSrc (Cat.readsAt ws lg u.length v), chainForced (Cat.readsAt ws lg u.length v)))) := by
  have hch : (chainSrc (Cat.readsAt ws lg u.length v)).length = v.length := by
    rw [readsAt_eq_legChain Cat ws lg, chainSrc_legChain _ _ (fun _ _ h => by cases h), length_srcChain]
  refine ⟨.legs hL hocc (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)),
    .comp (selGood_legsDual hL) .afterOcc, ?_, ?_⟩
  · simp [catSites, shiftSrc, reflN, nVars_comp_sites, hch, nVars, CExpr.varKinds]
  · refine selMaskAt_comp (selMaskAt_noSel (noSel_legsDual hL) _) ?_ (by simp [reflN, nVars])
    exact selMaskAt_comp (selMaskAt_noSel (noSel_atom (fun _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)) _) (selMaskAt_select_chain ws hob lg _ v hrd) (by simp [reflN, nVars, CExpr.varKinds])

end Fixed

section Step

variable {P : PlusData} {Cat : PlusCatalogue P} {wsE : WordProgram} {ob : Fin P.R.letters → Bool}
  {rootK : CExpr P.R.signature → Prop} {d : ℕ}

theorem frame_trans {s t w : ℕ × Bool} {a : Fin P.R.letters} (ha : ob a = false) :
    PFrame Cat wsE ob rootK (.comp (.table Cat.transLabel s t) (.tensor (.read a) (.identity w))) :=
  ⟨.trans ha, .comp (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    (.tensor (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
      (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))),
    noSel_comp (noSel_atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
      (noSel_tensor (noSel_atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
        (noSel_atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)))⟩

/-- A frame without variables. -/
def Frame0 (Cat : PlusCatalogue P) (wsE : WordProgram) (ob : Fin P.R.letters → Bool)
    (rootK : CExpr P.R.signature → Prop) (c : CExpr P.R.signature) : Prop :=
  PFrame Cat wsE ob rootK c ∧ nVars c = 0

theorem frame0_comp {f g : CExpr P.R.signature} (hf : Frame0 Cat wsE ob rootK f) (hg : Frame0 Cat wsE ob rootK g) :
    Frame0 Cat wsE ob rootK (.comp f g) :=
  ⟨frame_comp hf.1 hg.1, by rw [nVars_comp_sites, hf.2, hg.2]⟩

theorem frame0_tensor {f g : CExpr P.R.signature} (hf : Frame0 Cat wsE ob rootK f) (hg : Frame0 Cat wsE ob rootK g) :
    Frame0 Cat wsE ob rootK (.tensor f g) :=
  ⟨frame_tensor hf.1 hg.1, by rw [nVars_tensor_sites, hf.2, hg.2]⟩

theorem frame0_identity (q : ℕ × Bool) : Frame0 Cat wsE ob rootK (.identity q) := ⟨frame_identity q, rfl⟩
theorem frame0_cup (q : ℕ × Bool) : Frame0 Cat wsE ob rootK (.cup q) := ⟨frame_cup q, rfl⟩
theorem frame0_cap (q : ℕ × Bool) : Frame0 Cat wsE ob rootK (.cap q) := ⟨frame_cap q, rfl⟩
theorem frame0_idPorts (ws : WordProgram) (L : List (ℕ × Bool)) : Frame0 Cat wsE ob rootK (Cat.idPorts ws L) :=
  frame_idPorts ws L
theorem frame0_cupPorts (ws : WordProgram) (L : List (ℕ × Bool)) : Frame0 Cat wsE ob rootK (Cat.cupPorts ws L) :=
  frame_cupPorts ws L
theorem frame0_capPorts (ws : WordProgram) (L : List (ℕ × Bool)) : Frame0 Cat wsE ob rootK (Cat.capPorts ws L) :=
  frame_capPorts ws L

variable (Cat) (Ev : EvalData (P := P)) (K : RecordKit) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))

/-- **The invariant passes from the earlier nodes to a node.** -/
theorem nodeInv_step (hob : ∀ a, ob (P.X.letterOf a) = a.2) (r : Record) (legs : ℕ → Option (List Item × List Item))
    (envProgram envV : ℕ → Option (CExpr P.R.signature))
    (envS : ℕ → Option (List (Option ℕ) × List (Option (Fin d))))
    (hinv : ∀ j c s, envV j = some c → envS j = some s → NodeInv Cat wsE ob rootK c s) (i : ℕ) (e : ENode)
    (hfix : ∀ t sl gl k, (e = .fixed t sl gl ∨ e = .fixedMap t sl gl) →
      Cat.fixed t (legWord r.program sl) (legWord r.program gl) = some k →
      LegsDual wsE ob (Cat.readsAt r.program (leg i 0) 0 (Cat.flatW (legWord r.program sl))) ∧ rootK (.occ k) ∧
      ∀ j a, (Cat.flatW (legWord r.program gl))[j]? = some a →
        isReadLeg (leg i 0 ((Cat.flatW (legWord r.program sl)).length + j) a) = true → a.2 = false)
    (hdet : ∀ t w, e = .detached t w → ∀ c c'', Cat.nodePlus r.program leg K legs envProgram i e = some c →
      evalIsland Cat Ev K leg r i t w = some c'' → NodeInv Cat wsE ob rootK c'' (isl c c''))
    {c' : CExpr P.R.signature} {s : List (Option ℕ) × List (Option (Fin d))}
    (hc' : evalNode Cat Ev K leg r legs envV i e = some c')
    (hs : pairNodeSites Cat leg r.program isl legs envS (Cat.nodePlus r.program leg K legs envProgram i e) (some c') i e =
      some s) :
    NodeInv Cat wsE ob rootK c' s := by
  have hobF : ∀ x : ℕ, ob (P.X.letterOf (x, false)) = false := fun x => hob (x, false)
  have hfr0 : ∀ {c : CExpr P.R.signature}, Frame0 Cat wsE ob rootK c →
      NodeInv Cat wsE ob rootK c (([] : List (Option ℕ)), ([] : List (Option (Fin d)))) := fun hc =>
    ⟨hc.1.1, hc.1.2.1, by simp [hc.2], selMaskAt_noSel hc.1.2.2 _⟩
  cases e with
  | fixed t sl gl =>
      simp only [evalNode, evalFixed] at hc'
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc'
      simp only [pairNodeSites, hk, Option.map_some, Option.some.injEq] at hs
      subst hs
      obtain ⟨h1, h2, h3⟩ := hfix t sl gl k (Or.inl rfl) hk
      exact nodeInv_fixed r.program hob (leg i 0) k _ _ h1 h2 h3
  | fixedMap t sl gl =>
      simp only [evalNode, evalFixed] at hc'
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc'
      simp only [pairNodeSites, hk, Option.map_some, Option.some.injEq] at hs
      subst hs
      obtain ⟨h1, h2, h3⟩ := hfix t sl gl k (Or.inr rfl) hk
      exact nodeInv_fixed r.program hob (leg i 0) k _ _ h1 h2 h3
  | detached t w =>
      simp only [evalNode] at hc'
      simp only [pairNodeSites, Option.map_some] at hs
      obtain ⟨c, hc, hsc⟩ := Option.bind_eq_some_iff.mp hs
      simp only [Option.some.injEq] at hsc
      subst hsc
      exact hdet t w rfl c c' hc hc'
  | cup p =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.some.injEq] at hc'
      subst hc'
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      exact hfr0 (frame0_cup _)
  | ident p =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.some.injEq] at hc'
      subst hc'
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      exact hfr0 (frame0_identity _)
  | transport p w inv =>
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      simp only [evalNode, PlusCatalogue.nodePlus] at hc'
      have key : PFrame Cat wsE ob rootK c' ∧ (CExpr.varKinds c').length = 1 := by
        split at hc'
        · split_ifs at hc' <;> cases hc'
          · exact ⟨frame_comp (frame_tensor (frame_cup _) (frame_tensor (frame_identity _) (frame_identity _)))
              (frame_comp (frame_tensor (frame_identity _) (frame_tensor (frame_trans (hobF _)) (frame_identity _)))
                (frame_tensor (frame_identity _) (frame_tensor (frame_identity _) (frame_cap _)))),
              by simp [CExpr.varKinds]⟩
          · exact ⟨frame_trans (hobF _), by simp [CExpr.varKinds]⟩
        · split_ifs at hc' <;> cases hc'
          exact ⟨frame_comp (frame_tensor (frame_identity _) (frame_tensor (frame_identity _) (frame_cup _)))
              (frame_comp (frame_tensor (frame_identity _) (frame_tensor (frame_trans (hobF _)) (frame_identity _)))
                (frame_tensor (frame_cap _) (frame_tensor (frame_identity _) (frame_identity _)))),
              by simp [CExpr.varKinds]⟩
        · cases hc'
      have := nodeInv_frame (d := d) key.1
      rwa [key.2] at this
  | juxt a b =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, y, hy, rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact nodeInv_tensor (hinv a x xs hx hxs) (hinv b y ys hy hys)
  | mtensor a b =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, y, hy, rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact nodeInv_tensor (hinv a x xs hx hxs) (hinv b y ys hy hys)
  | apply m a =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, y, hy, rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact nodeInv_comp (hinv a x xs hx hxs) (hinv m y ys hy hys)
  | mcomp a b =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, y, hy, rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact nodeInv_comp (hinv a x xs hx hxs) (hinv b y ys hy hys)
  | scalar _ a =>
      simp only [evalNode, PlusCatalogue.nodePlus] at hc'
      simp only [pairNodeSites] at hs
      exact hinv a c' s hc' hs
  | placeCup p a n =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc'
      simp only [pairNodeSites] at hs
      have f := frame0_tensor (frame0_idPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program
        (Cat.ports r.program cc.1)) (frame0_tensor (frame0_cup (Cat.flatAddr r.program p, false))
          (frame0_idPorts r.program (Cat.ports r.program cc.2)))
      exact nodeInv_compR f.1 f.2 (hinv a x s hx hs)
  | close a n p =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := hc'
      simp only [pairNodeSites] at hs
      have f := frame0_tensor (frame0_idPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program
        (Cat.ports r.program cc.1)) (frame0_tensor (frame0_cap (Cat.flatAddr r.program p, true))
          (frame0_idPorts r.program (Cat.ports r.program dd.2)))
      exact nodeInv_compR f.1 f.2 (hinv a x s hx hs)
  | rotate a n =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc'
      simp only [pairNodeSites] at hs
      have hx' := hinv a x s hx hs
      have f1 := frame0_cupPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program
        (dualPorts (Cat.ports r.program cc.1))
      have f2 := frame0_idPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program
        (dualPorts (Cat.ports r.program cc.1))
      have f3 := frame0_idPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program (Cat.ports r.program cc.1)
      have f4 := frame0_tensor (frame0_capPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program
        (Cat.ports r.program cc.1)) (frame0_idPorts r.program (Cat.ports r.program cc.2 ++ Cat.ports r.program cc.1))
      exact nodeInv_compL f1.1 f1.2 (nodeInv_compR f4.1 f4.2
        (nodeInv_tensorL f2.1 f2.2 (nodeInv_tensorR f3.1 f3.2 hx')))
  | bend a n =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc'
      simp only [pairNodeSites] at hs
      have hx' := hinv a x s hx hs
      have f1 := frame0_tensor (frame0_cupPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program
        (dualPorts (Cat.ports r.program cc.1))) (frame0_idPorts r.program (Cat.ports r.program cc.2))
      have f2 := frame0_idPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program
        (dualPorts (Cat.ports r.program cc.1))
      exact nodeInv_compL f1.1 f1.2 (nodeInv_tensorL f2.1 f2.2 hx')
  | rotMap tR tL j k =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨xR, hR, xL, hL, xJ, hJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt,
        rfl⟩ := hc'
      simp only [pairNodeSites, hlR, hlL, hlJ, hcJ, hcR, hc_l, hcLt, hcRt, Option.bind_some, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hs
      obtain ⟨xLs, hxLs, xRs, hxRs, xJs, hxJs, rfl⟩ := hs
      have side : ∀ (t : ℕ) (wires tgt : List Item) {y : CExpr P.R.signature}
          {xs : List (Option ℕ) × List (Option (Fin d))}, envV t = some y →
          rotSideSites Cat r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) wires tgt
            (envS t) = some xs →
          NodeInv Cat wsE ob rootK
            (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) wires tgt y)
            xs := by
        intro t wires tgt y xs hy h1
        rw [sideE_eq_getD]
        unfold rotSideSites at h1
        cases hsc : Cat.sideConst r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program))
            wires tgt with
        | none =>
            rw [hsc] at h1
            simp only [Option.getD_none]
            exact hinv t y xs hy h1
        | some c0 =>
            rw [hsc, Option.some.injEq] at h1
            subst h1
            simp only [Option.getD_some]
            have hc0 : c0 = Cat.sideCore r.program (dualPorts (Cat.ports r.program cJ.1)) wires tgt (.cup (0, false)) := by
              unfold PlusCatalogue.sideConst at hsc
              split_ifs at hsc
              exact (Option.some.inj hsc).symm
            rw [hc0]
            exact nodeInv_frame (frame_sideCore r.program hobF _ _ _ (frame_cup _))
      have hhL := side tL _ _ hL hxLs
      have hhR := side tR _ _ hR hxRs
      have hhJ := hinv j xJ xJs hJ hxJs
      have g1 := frame0_idPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program
        (Cat.ports r.program cR.1)
      have g2 := frame0_idPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program
        (Cat.ports r.program cLt.2)
      have hG := nodeInv_comp (nodeInv_tensorL g1.1 g1.2 hhL) (nodeInv_tensorR g2.1 g2.2 hhR)
      have g3 := frame0_idPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program
        (Cat.ports r.program cJ.1)
      have g4 := frame0_idPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program
        (dualPorts (Cat.ports r.program cJ.1))
      have g5 := frame0_tensor (frame0_capPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program
        (Cat.ports r.program cJ.1)) (frame0_idPorts r.program (Cat.ports r.program cJ.2 ++ Cat.ports r.program cJ.1))
      have g6 := frame0_tensor (frame0_idPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) r.program
        (Cat.ports r.program (cR.1 ++ cL.1))) (frame0_cupPorts r.program (dualPorts (Cat.ports r.program cJ.1)))
      exact nodeInv_compL g6.1 g6.2 (nodeInv_comp (nodeInv_tensorR g3.1 g3.2 hG)
        (nodeInv_compR g5.1 g5.2 (nodeInv_tensorL g4.1 g4.2 (nodeInv_tensorR g3.1 g3.2 hhJ))))

end Step

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) {wsE : WordProgram} {ob : Fin P.R.letters → Bool}
  {rootK : CExpr P.R.signature → Prop} {d : ℕ}
  (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))

/-- **The invariant along the expressions of a record.** -/
theorem nodeInv_jointFrom (hob : ∀ a, ob (P.X.letterOf a) = a.2) (r : Record)
    (legs : ℕ → Option (List Item × List Item))
    (hfix : ∀ i t sl gl k, (r.exprs.getD i (.cup 0) = .fixed t sl gl ∨ r.exprs.getD i (.cup 0) = .fixedMap t sl gl) →
      Cat.fixed t (legWord r.program sl) (legWord r.program gl) = some k →
      LegsDual wsE ob (Cat.readsAt r.program (leg i 0) 0 (Cat.flatW (legWord r.program sl))) ∧ rootK (.occ k) ∧
      ∀ j a, (Cat.flatW (legWord r.program gl))[j]? = some a →
        isReadLeg (leg i 0 ((Cat.flatW (legWord r.program sl)).length + j) a) = true → a.2 = false)
    (hdet : ∀ i t w env c c'', r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program leg K legs env i (.detached t w) = some c →
      evalIsland Cat Ev K leg r i t w = some c'' → NodeInv Cat wsE ob rootK c'' (isl c c'')) :
    ∀ (es : List ENode) (i : ℕ) acc, es = r.exprs.drop i → acc.2.1.length = acc.2.2.length →
      (∀ j c s, acc.2.1.getD j none = some c → acc.2.2.getD j none = some s → NodeInv Cat wsE ob rootK c s) →
      ∀ j c s, (jointFrom Cat Ev K leg isl r legs i acc es).2.1.getD j none = some c →
        (jointFrom Cat Ev K leg isl r legs i acc es).2.2.getD j none = some s → NodeInv Cat wsE ob rootK c s
  | [], _, _, _, _, hinv => hinv
  | e :: rest, i, acc, hl, hn1, hinv => by
      have he : r.exprs.getD i (.cup 0) = e := by
        have h0 : (r.exprs.drop i)[0]? = some e := by rw [← hl]; rfl
        rw [List.getElem?_drop, Nat.add_zero] at h0
        simp [List.getD_eq_getElem?_getD, h0]
      have hrest : rest = r.exprs.drop (i + 1) := by rw [← List.drop_drop, ← hl]; rfl
      simp only [jointFrom]
      refine nodeInv_jointFrom hob r legs hfix hdet rest (i + 1) _ hrest (by simp [hn1]) ?_
      intro j c s hc hs
      simp only at hc hs
      rw [getD_append_last] at hc hs
      by_cases hj : j < acc.2.1.length
      · rw [if_pos hj] at hc
        rw [if_pos (by omega)] at hs
        exact hinv j c s hc hs
      · by_cases hj2 : j = acc.2.1.length
        · rw [if_neg hj, if_pos hj2] at hc
          rw [if_neg (by omega), if_pos (by omega)] at hs
          rw [hc] at hs
          refine nodeInv_step Cat Ev K leg isl hob r legs _ _ _ hinv i e (fun t sl gl k hte hk => ?_) ?_ hc hs
          · exact hfix i t sl gl k (by rw [he]; exact hte) hk
          · intro t w htw c₁ c₃ h₁ h₃
            subst htw
            exact hdet i t w _ c₁ c₃ he h₁ h₃
        · rw [if_neg hj, if_neg hj2] at hc
          cases hc

/-- **At the root of a record the evaluation expression reads and selects well, with its kept selections forward**
for the sites of the comparison (`siteFrom`). -/
theorem nodeInv_root (hob : ∀ a, ob (P.X.letterOf a) = a.2) (r : Record) (X : CompressedExpansion P.R.signature)
    (wsP : WordProgram) (L : ℕ → Prop) (legs : ℕ → Option (List Item × List Item))
    (hfix : ∀ i t sl gl k, (r.exprs.getD i (.cup 0) = .fixed t sl gl ∨ r.exprs.getD i (.cup 0) = .fixedMap t sl gl) →
      Cat.fixed t (legWord r.program sl) (legWord r.program gl) = some k →
      LegsDual wsE ob (Cat.readsAt r.program (leg i 0) 0 (Cat.flatW (legWord r.program sl))) ∧ rootK (.occ k) ∧
      ∀ j a, (Cat.flatW (legWord r.program gl))[j]? = some a →
        isReadLeg (leg i 0 ((Cat.flatW (legWord r.program sl)).length + j) a) = true → a.2 = false)
    (hdet : ∀ i t w env c c'', r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program leg K legs env i (.detached t w) = some c →
      evalIsland Cat Ev K leg r i t w = some c'' → NodeInv Cat wsE ob rootK c'' (isl c c''))
    {c c' : CExpr P.R.signature}
    (hc : (Cat.plusFrom r.program leg K legs 0 [] r.exprs).getD r.rootNode none = some c)
    (hc' : (evalFrom Cat Ev K leg r legs 0 [] r.exprs).getD r.rootNode none = some c')
    (hE : (CExpr.expandVars X wsP c).isSome) :
    NodeInv Cat wsE ob rootK c' (siteFrom X wsP L isl c c') := by
  have h1 := siteFrom_root Cat Ev K leg isl X wsP L r legs hc hc' hE
  refine nodeInv_jointFrom Cat Ev K leg isl hob r legs hfix hdet r.exprs 0 ([], [], []) (by simp) rfl
    (fun j c s h => by simp at h) r.rootNode c' _ ?_ h1
  rw [jointFrom_snd]; exact hc'

end Record

end SymPlGH.Paper.Section14Record
