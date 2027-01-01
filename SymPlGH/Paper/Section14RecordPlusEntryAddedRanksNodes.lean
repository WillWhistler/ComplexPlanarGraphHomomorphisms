module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksDetached

/-!
# The sites of the comparison with readers on the added legs, flagged (Lemma 14.37)

With readers on the added legs, the sites of the comparison of `D⁺` with the evaluation expression refine along the
flags of the new variables of the expansion (`SiteRefF` along `varFlags`), node by node along the expressions of a
record (`pairNodeSites_refF`, `jointFrom_refF`): a fixed tensor reads every output with readers on the added legs, a
detached tree refines by its island sites, and the other nodes put frames without variables around earlier nodes.
At the root (`siteFrom_addStarts_refF`), the public variables of `D⁺` go in order to the variables of the expansion
with readers on the added legs at the same leaves, and the added positions of the evaluation expression go in order
to its new variables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n}

theorem varFlags_self : ∀ c : CExpr S, varFlags c c = List.replicate (nVars c) false
  | .comp f g => by
      rw [show varFlags (.comp f g) (.comp f g) = varFlags f f ++ varFlags g g from rfl, varFlags_self f,
        varFlags_self g, nVars_comp_add, List.replicate_add]
  | .tensor f g => by
      rw [show varFlags (.tensor f g) (.tensor f g) = varFlags f f ++ varFlags g g from rfl, varFlags_self f,
        varFlags_self g, nVars_tensor_add, List.replicate_add]
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .table _ _ _ => rfl

theorem varFlags_noVars {c : CExpr S} (h : CExpr.varKinds c = []) : varFlags c c = [] := by
  rw [varFlags_self]; simp [nVars, h]

theorem varFlags_compR (x x' F : CExpr S) (h : CExpr.varKinds F = []) :
    varFlags (.comp x F) (.comp x' F) = varFlags x x' := by
  rw [show varFlags (.comp x F) (.comp x' F) = varFlags x x' ++ varFlags F F from rfl, varFlags_noVars h,
    List.append_nil]

theorem varFlags_compL (F x x' : CExpr S) (h : CExpr.varKinds F = []) :
    varFlags (.comp F x) (.comp F x') = varFlags x x' := by
  rw [show varFlags (.comp F x) (.comp F x') = varFlags F F ++ varFlags x x' from rfl, varFlags_noVars h,
    List.nil_append]

theorem varFlags_tensorR (x x' F : CExpr S) (h : CExpr.varKinds F = []) :
    varFlags (.tensor x F) (.tensor x' F) = varFlags x x' := by
  rw [show varFlags (.tensor x F) (.tensor x' F) = varFlags x x' ++ varFlags F F from rfl, varFlags_noVars h,
    List.append_nil]

theorem varFlags_tensorL (F x x' : CExpr S) (h : CExpr.varKinds F = []) :
    varFlags (.tensor F x) (.tensor F x') = varFlags x x' := by
  rw [show varFlags (.tensor F x) (.tensor F x') = varFlags F F ++ varFlags x x' from rfl, varFlags_noVars h,
    List.nil_append]

end Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem legFlagsOf_mem_true {mk : ℕ → Letter → Bool} : ∀ (o : ℕ) (w : Word),
    (∀ k a, k < w.length → mk (o + k) a = true) → ∀ b ∈ legFlagsOf mk o w, b = true
  | _, [], _, b, hb => by simp [legFlagsOf] at hb
  | o, a :: rest, h, b, hb => by
      simp only [legFlagsOf, List.mem_cons] at hb
      rcases hb with rfl | hb
      · simpa using h 0 a (by simp)
      · exact legFlagsOf_mem_true (o + 1) rest (fun k a' hk => by
          have := h (k + 1) a' (by simp; omega)
          rwa [show o + (k + 1) = o + 1 + k by omega] at this) b hb

/-- A target leg with readers on the added legs: the same leaf or an identity become a reader, carrying a variable. -/
def LegTgt (l l' : CExpr P.R.signature) : Prop := LegUp l l' ∧ LegOne l ∧ LegOne l' ∧ isReadLeg l' = true

/-- **The flags of the new variables of a chain of target legs** that all carry a variable in the second expression:
the legs carrying none in the first. -/
theorem varFlags_readsAt (lg lg' : ℕ → Letter → CExpr P.R.signature) : ∀ (o : ℕ) (w : Word),
    (∀ k a, k < w.length → LegTgt (lg (o + k) a) (lg' (o + k) a)) →
    varFlags (Cat.readsAt ws lg o w) (Cat.readsAt ws lg' o w) = (legFlagsOf (fun o a => isReadLeg (lg o a)) o w).map not
  | _, [], _ => rfl
  | o, a :: rest, h => by
      obtain ⟨⟨hl, hu⟩, h1, h2, h3⟩ := h 0 a (by simp)
      simp only [Nat.add_zero] at hl hu h1 h2 h3
      have hx : varFlags (lg o a) (lg' o a) = [!isReadLeg (lg o a)] := by
        rcases hu with e | ⟨x, b, e1, e2⟩
        · rw [← e] at h3 h2
          rw [← e, varFlags_leaf_self hl, h2.2, h3]; rfl
        · rw [e1, e2]; rfl
      show varFlags (lg o a) (lg' o a) ++ varFlags (Cat.readsAt ws lg (o + 1) rest) (Cat.readsAt ws lg' (o + 1) rest) = _
      rw [hx, varFlags_readsAt lg lg' (o + 1) rest (fun k b hk => by
        have := h (k + 1) b (by simp; omega)
        rwa [show o + (k + 1) = o + 1 + k by omega] at this)]
      rfl

/-- **The sites of a fixed tensor refine along the new variables** with legs equal on its source and a variable on
every output. -/
theorem fixedPairSites_refF {d : ℕ} (leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (u v : Word)
    (hsrc : ∀ o a, o < u.length → leg i 0 o a = leg' i 0 o a)
    (htg : ∀ k a, k < v.length → LegTgt (leg i 0 (u.length + k) a) (leg' i 0 (u.length + k) a))
    (k : Fin P.R.signature.coupons) :
    ∃ emb, SiteRefF (d := d) (fixedPairSites Cat leg ws i u v) (fixedPairSites Cat leg' ws i u v) emb
      (varFlags (Cat.wrapOcc ws (leg i 0) k u v) (Cat.wrapOcc ws (leg' i 0) k u v)) := by
  have hr : Cat.readsAt ws (leg i 0) 0 u = Cat.readsAt ws (leg' i 0) 0 u :=
    readsAt_congr Cat ws 0 u (fun o a _ h => hsrc o a (by omega))
  unfold fixedPairSites PlusCatalogue.wrapOcc
  rw [← hr]
  show ∃ emb, SiteRefF _ _ emb (varFlags (Cat.readsAt ws (leg i 0) 0 u) (Cat.readsAt ws (leg i 0) 0 u) ++
    (varFlags (CExpr.occ k) (CExpr.occ k) ++ varFlags (Cat.readsAt ws (leg i 0) u.length v)
      (Cat.readsAt ws (leg' i 0) u.length v)))
  rw [varFlags_self, varFlags_readsAt Cat ws _ _ u.length v htg, chainSrc_readsAt, chainSrc_readsAt,
    chainForced_readsAt, chainForced_readsAt]
  obtain ⟨e, he⟩ := SiteRefF.flags (d := d) (legFlagsOf (fun o a => isReadLeg (leg i 0 o a)) u.length v)
    (legFlagsOf (fun o a => isReadLeg (leg' i 0 o a)) u.length v) (by rw [length_legFlagsOf, length_legFlagsOf])
    (legFlagsOf_mem_true _ v fun k a hk => (htg k a hk).2.2.2)
  exact ⟨_, SiteRefF.catFlags (SiteRefF.keptN _) (SiteRefF.catFlags (SiteRefF.keptN 1) he)⟩

theorem varFlags_idPorts (l : List (ℕ × Bool)) : varFlags (Cat.idPorts ws l) (Cat.idPorts ws l) = [] :=
  varFlags_noVars (varKinds_idPorts Cat ws l)

theorem varFlags_cupPorts (l : List (ℕ × Bool)) : varFlags (Cat.cupPorts ws l) (Cat.cupPorts ws l) = [] :=
  varFlags_noVars (varKinds_cupPorts Cat ws l)

theorem varFlags_capPorts (l : List (ℕ × Bool)) : varFlags (Cat.capPorts ws l) (Cat.capPorts ws l) = [] :=
  varFlags_noVars (varKinds_capPorts Cat ws l)

theorem varFlags_cupLeaf (p : ℕ × Bool) : varFlags (CExpr.cup (S := P.R.signature) p) (.cup p) = [] := rfl

theorem varFlags_capLeaf (p : ℕ × Bool) : varFlags (CExpr.cap (S := P.R.signature) p) (.cap p) = [] := rfl

theorem varFlags_idLeaf (p : ℕ × Bool) : varFlags (CExpr.identity (S := P.R.signature) p) (.identity p) = [] := rfl

theorem varFlags_comp_comp {n : ℕ} {S : CouponSignature n} (f g f' g' : CExpr S) :
    varFlags (.comp f g) (.comp f' g') = varFlags f f' ++ varFlags g g' := rfl

theorem varFlags_tensor_tensor {n : ℕ} {S : CouponSignature n} (f g f' g' : CExpr S) :
    varFlags (.tensor f g) (.tensor f' g') = varFlags f f' ++ varFlags g g' := rfl

variable (K : RecordKit) {d : ℕ}

/-- **The sites of the comparison at one node refine along the new variables** when those of the earlier nodes do, a
fixed tensor has legs equal on its source and a variable on every output, and the island sites of a detached tree
refine along the new variables. -/
theorem pairNodeSites_refF (leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (legs : ℕ → Option (List Item × List Item)) (envProgram envP' : ℕ → Option (CExpr P.R.signature))
    (envS envS' : ℕ → Option (List (Option ℕ) × List (Option (Fin d))))
    (hinv : ∀ j c c' sx sp, envProgram j = some c → envP' j = some c' → envS j = some sx → envS' j = some sp →
      ∃ emb, SiteRefF sx sp emb (varFlags c c'))
    (privE : Option (CExpr P.R.signature)) (i : ℕ) (e : ENode)
    (hfix : ∀ t s g, (e = .fixed t s g ∨ e = .fixedMap t s g) → (Cat.fixed t (legWord ws s) (legWord ws g)).isSome →
      (∀ o a, o < (Cat.flatW (legWord ws s)).length → leg i 0 o a = leg' i 0 o a) ∧
      ∀ k a, k < (Cat.flatW (legWord ws g)).length →
        LegTgt (leg i 0 ((Cat.flatW (legWord ws s)).length + k) a) (leg' i 0 ((Cat.flatW (legWord ws s)).length + k) a))
    (hdet : ∀ t w, e = .detached t w → ∀ c c' c'', Cat.nodePlus ws leg K legs envProgram i e = some c →
      Cat.nodePlus ws leg' K legs envP' i e = some c' → privE = some c'' →
      ∃ emb, SiteRefF (isl c c'') (isl c' c'') emb (varFlags c c'))
    {c c' : CExpr P.R.signature} {sx sp : List (Option ℕ) × List (Option (Fin d))}
    (hc : Cat.nodePlus ws leg K legs envProgram i e = some c) (hc' : Cat.nodePlus ws leg' K legs envP' i e = some c')
    (hs : pairNodeSites Cat leg ws isl legs envS (some c) privE i e = some sx)
    (hs' : pairNodeSites Cat leg' ws isl legs envS' (some c') privE i e = some sp) :
    ∃ emb, SiteRefF sx sp emb (varFlags c c') := by
  cases e with
  | fixed t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hc hc'
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hc'
      rw [hk] at hk'; cases hk'
      simp only [pairNodeSites, hk, Option.map_some, Option.some.injEq] at hs hs'
      subst hs hs'
      obtain ⟨h1, h2⟩ := hfix t sl gl (Or.inl rfl) (by rw [hk]; rfl)
      exact fixedPairSites_refF Cat ws leg leg' i _ _ h1 h2 k
  | fixedMap t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hc hc'
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hc'
      rw [hk] at hk'; cases hk'
      simp only [pairNodeSites, hk, Option.map_some, Option.some.injEq] at hs hs'
      subst hs hs'
      obtain ⟨h1, h2⟩ := hfix t sl gl (Or.inr rfl) (by rw [hk]; rfl)
      exact fixedPairSites_refF Cat ws leg leg' i _ _ h1 h2 k
  | detached t w =>
      cases privE with
      | none => simp [pairNodeSites] at hs
      | some c'' =>
          simp only [pairNodeSites, Option.bind_some, Option.map_some, Option.some.injEq] at hs hs'
          subst hs hs'
          exact hdet t w rfl c c' c'' hc hc' rfl
  | cup p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc hc'
      subst hc hc'
      simp only [pairNodeSites, Option.some.injEq] at hs hs'
      subst hs hs'
      exact ⟨id, SiteRefF.noFlags⟩
  | ident p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc hc'
      subst hc hc'
      simp only [pairNodeSites, Option.some.injEq] at hs hs'
      subst hs hs'
      exact ⟨id, SiteRefF.noFlags⟩
  | transport p w inv =>
      have he : Cat.nodePlus ws leg' K legs envP' i (.transport p w inv) =
          Cat.nodePlus ws leg K legs envProgram i (.transport p w inv) := rfl
      have hcc : c' = c := by rw [he, hc] at hc'; exact (Option.some.inj hc').symm
      subst hcc
      simp only [pairNodeSites, Option.some.injEq] at hs hs'
      subst hs hs'
      have h1 : (CExpr.varKinds c').length = 1 := by
        simp only [PlusCatalogue.nodePlus] at hc
        split at hc
        · split_ifs at hc <;> cases hc <;> simp [CExpr.varKinds]
        · split_ifs at hc <;> cases hc <;> simp [CExpr.varKinds]
        · cases hc
      rw [varFlags_self, show nVars c' = 1 from h1]
      exact ⟨id, SiteRefF.keptN 1⟩
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc hc'
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs hs'
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      obtain ⟨xs', hxs', ys', hys', rfl⟩ := hs'
      obtain ⟨e1, h1⟩ := hinv a x x' xs xs' hx hx' hxs hxs'
      obtain ⟨e2, h2⟩ := hinv b y y' ys ys' hy hy' hys hys'
      exact ⟨_, SiteRefF.catFlags h1 h2⟩
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc hc'
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs hs'
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      obtain ⟨xs', hxs', ys', hys', rfl⟩ := hs'
      obtain ⟨e1, h1⟩ := hinv a x x' xs xs' hx hx' hxs hxs'
      obtain ⟨e2, h2⟩ := hinv b y y' ys ys' hy hy' hys hys'
      exact ⟨_, SiteRefF.catFlags h1 h2⟩
  | apply m a =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc hc'
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs hs'
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      obtain ⟨xs', hxs', ys', hys', rfl⟩ := hs'
      obtain ⟨e1, h1⟩ := hinv a x x' xs xs' hx hx' hxs hxs'
      obtain ⟨e2, h2⟩ := hinv m y y' ys ys' hy hy' hys hys'
      exact ⟨_, SiteRefF.catFlags h1 h2⟩
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc hc'
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs hs'
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      obtain ⟨xs', hxs', ys', hys', rfl⟩ := hs'
      obtain ⟨e1, h1⟩ := hinv a x x' xs xs' hx hx' hxs hxs'
      obtain ⟨e2, h2⟩ := hinv b y y' ys ys' hy hy' hys hys'
      exact ⟨_, SiteRefF.catFlags h1 h2⟩
  | scalar _ a =>
      simp only [PlusCatalogue.nodePlus] at hc hc'
      simp only [pairNodeSites] at hs hs'
      exact hinv a c c' sx sp hc hc' hs hs'
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc hc'
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hc'
      rw [hla] at hla'; cases hla'
      rw [hcc] at hcc'; cases hcc'
      simp only [pairNodeSites] at hs hs'
      simp only [varFlags_comp_comp, varFlags_tensor_tensor, varFlags_idPorts, varFlags_cupLeaf, List.append_nil]
      exact hinv a x x' sx sp hx hx' hs hs'
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc hc'
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := hc
      obtain ⟨x', hx', la', hla', cc', hcc', dd', hdd', rfl⟩ := hc'
      rw [hla] at hla'; cases hla'
      rw [hcc] at hcc'; cases hcc'
      rw [hdd] at hdd'; cases hdd'
      simp only [pairNodeSites] at hs hs'
      simp only [varFlags_comp_comp, varFlags_tensor_tensor, varFlags_idPorts, varFlags_capLeaf, List.append_nil]
      exact hinv a x x' sx sp hx hx' hs hs'
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc hc'
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hc'
      rw [hla] at hla'; cases hla'
      rw [hcc] at hcc'; cases hcc'
      simp only [pairNodeSites] at hs hs'
      simp only [varFlags_comp_comp, varFlags_tensor_tensor, varFlags_idPorts, varFlags_cupPorts, varFlags_capPorts,
        List.append_nil, List.nil_append]
      exact hinv a x x' sx sp hx hx' hs hs'
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc hc'
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hc'
      rw [hla] at hla'; cases hla'
      rw [hcc] at hcc'; cases hcc'
      simp only [pairNodeSites] at hs hs'
      simp only [varFlags_comp_comp, varFlags_tensor_tensor, varFlags_idPorts, varFlags_cupPorts,
        List.append_nil, List.nil_append]
      exact hinv a x x' sx sp hx hx' hs hs'
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc hc'
      obtain ⟨xR, hR, xL, hL, xJ, hJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt,
        rfl⟩ := hc
      obtain ⟨xR', hR', xL', hL', xJ', hJ', lR', hlR', lL', hlL', lJ', hlJ', cJ', hcJ', cR', hcR', cL', hcL',
        cLt', hcLt', cRt', hcRt', rfl⟩ := hc'
      rw [hlR] at hlR'; cases hlR'
      rw [hlL] at hlL'; cases hlL'
      rw [hlJ] at hlJ'; cases hlJ'
      rw [hcJ] at hcJ'; cases hcJ'
      rw [hcR] at hcR'; cases hcR'
      rw [hc_l] at hcL'; cases hcL'
      rw [hcLt] at hcLt'; cases hcLt'
      rw [hcRt] at hcRt'; cases hcRt'
      simp only [pairNodeSites, hlR, hlL, hlJ, hcJ, hcR, hc_l, hcLt, hcRt, Option.bind_some, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hs hs'
      obtain ⟨xLs, hxLs, xRs, hxRs, xJs, hxJs, rfl⟩ := hs
      obtain ⟨xLs', hxLs', xRs', hxRs', xJs', hxJs', rfl⟩ := hs'
      have side : ∀ (t : ℕ) (wires tgt : List Item) {y y' : CExpr P.R.signature}
          {xs xs' : List (Option ℕ) × List (Option (Fin d))}, envProgram t = some y → envP' t = some y' →
          rotSideSites Cat ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) wires tgt (envS t) = some xs →
          rotSideSites Cat ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) wires tgt (envS' t) =
            some xs' →
          ∃ emb, SiteRefF xs xs' emb (varFlags (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1))
            (cJ.1.all (itemIsNode ws)) wires tgt y) (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1))
            (cJ.1.all (itemIsNode ws)) wires tgt y')) := by
        intro t wires tgt y y' xs xs' hy hy' h1 h2
        rw [sideE_eq_getD, sideE_eq_getD]
        unfold rotSideSites at h1 h2
        cases hsc : Cat.sideConst ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) wires tgt with
        | none =>
            rw [hsc] at h1 h2
            simp only [Option.getD_none]
            exact hinv t y y' xs xs' hy hy' h1 h2
        | some c0 =>
            rw [hsc, Option.some.injEq] at h1 h2
            subst h1 h2
            simp only [Option.getD_some]
            rw [varFlags_self]
            exact ⟨id, SiteRefF.keptN _⟩
      obtain ⟨eL, hhL⟩ := side tL _ _ hL hL' hxLs hxLs'
      obtain ⟨eR, hhR⟩ := side tR _ _ hR hR' hxRs hxRs'
      obtain ⟨eJ, hhJ⟩ := hinv j xJ xJ' xJs xJs' hJ hJ' hxJs hxJs'
      have hF := SiteRefF.catFlags (SiteRefF.catFlags hhL hhR) hhJ
      simp only [varFlags_comp_comp, varFlags_tensor_tensor, varFlags_idPorts, varFlags_cupPorts, varFlags_capPorts,
        List.append_nil, List.nil_append, List.append_assoc] at hF ⊢
      exact ⟨_, hF⟩

variable (Ev : EvalData (P := P))

/-- **The sites of the comparison along the expressions of a record refine along the new variables**, the evaluation
expressions being the same, when every node satisfies the hypotheses of `pairNodeSites_refF`. -/
theorem jointFrom_refF (r : Record) (leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (legs : ℕ → Option (List Item × List Item))
    (heval : ∀ i env, evalNode Cat Ev K leg r legs env i (r.exprs.getD i (.cup 0)) =
      evalNode Cat Ev K leg' r legs env i (r.exprs.getD i (.cup 0)))
    (hfix : ∀ i t s g, (r.exprs.getD i (.cup 0) = .fixed t s g ∨ r.exprs.getD i (.cup 0) = .fixedMap t s g) →
      (Cat.fixed t (legWord r.program s) (legWord r.program g)).isSome →
      (∀ o a, o < (Cat.flatW (legWord r.program s)).length → leg i 0 o a = leg' i 0 o a) ∧
      ∀ k a, k < (Cat.flatW (legWord r.program g)).length →
        LegTgt (leg i 0 ((Cat.flatW (legWord r.program s)).length + k) a)
          (leg' i 0 ((Cat.flatW (legWord r.program s)).length + k) a))
    (hdet : ∀ i t w env env' c c' c'', r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program leg K legs env i (.detached t w) = some c →
      Cat.nodePlus r.program leg' K legs env' i (.detached t w) = some c' →
      evalIsland Cat Ev K leg r i t w = some c'' → ∃ emb, SiteRefF (isl c c'') (isl c' c'') emb (varFlags c c')) :
    ∀ (es : List ENode) (i : ℕ) acc acc', es = r.exprs.drop i → acc.2.1 = acc'.2.1 →
      acc.1.length = acc.2.2.length → acc'.1.length = acc'.2.2.length → acc.1.length = acc'.1.length →
      (∀ j c c' sx sp, acc.1.getD j none = some c → acc'.1.getD j none = some c' → acc.2.2.getD j none = some sx →
        acc'.2.2.getD j none = some sp → ∃ emb, SiteRefF sx sp emb (varFlags c c')) →
      (jointFrom Cat Ev K leg isl r legs i acc es).2.1 = (jointFrom Cat Ev K leg' isl r legs i acc' es).2.1 ∧
      ∀ j c c' sx sp, (jointFrom Cat Ev K leg isl r legs i acc es).1.getD j none = some c →
        (jointFrom Cat Ev K leg' isl r legs i acc' es).1.getD j none = some c' →
        (jointFrom Cat Ev K leg isl r legs i acc es).2.2.getD j none = some sx →
        (jointFrom Cat Ev K leg' isl r legs i acc' es).2.2.getD j none = some sp → ∃ emb, SiteRefF sx sp emb (varFlags c c')
  | [], _, _, _, _, h1, _, _, _, hinv => ⟨h1, hinv⟩
  | e :: rest, i, acc, acc', hl, h1, hn1, hn2, hn3, hinv => by
      have he : r.exprs.getD i (.cup 0) = e := by
        have h0 : (r.exprs.drop i)[0]? = some e := by rw [← hl]; rfl
        rw [List.getElem?_drop, Nat.add_zero] at h0
        simp [List.getD_eq_getElem?_getD, h0]
      have hrest : rest = r.exprs.drop (i + 1) := by rw [← List.drop_drop, ← hl]; rfl
      simp only [jointFrom]
      have hev : evalNode Cat Ev K leg r legs (fun j => acc.2.1.getD j none) i e =
          evalNode Cat Ev K leg' r legs (fun j => acc'.2.1.getD j none) i e := by
        rw [← h1, ← he]; exact heval i _
      refine jointFrom_refF r leg leg' isl legs heval hfix hdet rest (i + 1) _ _ hrest (by simp only; rw [hev, h1])
        (by simp [hn1]) (by simp [hn2]) (by simp [hn3]) ?_
      intro j c c' sx sp hc hc' hs hs'
      simp only at hc hc' hs hs'
      rw [getD_append_last] at hc hc' hs hs'
      by_cases hj : j < acc.1.length
      · rw [if_pos hj] at hc
        rw [if_pos (by omega)] at hc' hs hs'
        exact hinv j c c' sx sp hc hc' hs hs'
      · by_cases hj2 : j = acc.1.length
        · rw [if_neg hj, if_pos hj2] at hc
          rw [if_neg (by omega), if_pos (by omega)] at hc' hs hs'
          rw [← hev] at hs'
          rw [hc] at hs
          rw [hc'] at hs'
          refine pairNodeSites_refF Cat r.program K leg leg' isl legs _ _ _ _ hinv _ i e ?_ ?_ hc hc' hs hs'
          · intro t sl gl hts
            exact hfix i t sl gl (by rw [he]; exact hts)
          · intro t w htw c₁ c₂ c₃ h₁ h₂ h₃
            subst htw
            simp only [evalNode] at h₃
            exact hdet i t w _ _ c₁ c₂ c₃ he h₁ h₂ h₃
        · rw [if_neg hj, if_neg hj2] at hc
          cases hc

end SymPlGH.Paper.Section14Record
