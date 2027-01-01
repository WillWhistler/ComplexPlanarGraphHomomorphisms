module

public import SymPlGH.Paper.Section14PlusTextDiscKeys

/-!
# The keys count the variables (Lemma 14.36, with Lemma 14.43)

The expansion of a compressed expression has as many variables as it counts (`plusVarCount_expandVars`). The
identities, cups, caps and crossings of ports have none; a local tensor with its legs has as many as its keys
(`plusVarCount_wrapOcc`), and so has a detached tree (`plusVarCount_treeMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram)

/-- **The expansion of a compressed expression has as many variables as it counts.** -/
theorem plusVarCount_expandVars :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ps.length = plusVarCount c
  | .occ _, _, _, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; rfl
  | .read _, _, _, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; rfl
  | .table _ _ _, _, _, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      rfl
  | .identity _, _, _, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; rfl
  | .cup _, _, _, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      rfl
  | .cap _, _, _, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      rfl
  | .select ls, _, _, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2, length_readsSlots]; rfl
  | .comp f g, _, _, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf v' w e' pg hf hg
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2, List.length_append, List.length_map, List.length_map, plusVarCount_expandVars f hf,
            plusVarCount_expandVars g hg]
          rfl
        · exact absurd h (by simp)
      · exact absurd h (by simp)
  | .tensor f g, _, _, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2, List.length_append, List.length_map, List.length_map, plusVarCount_expandVars f hf,
          plusVarCount_expandVars g hg]
        rfl
      · exact absurd h (by simp)

end Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem plusVarCount_idPorts : ∀ ps : List (ℕ × Bool), plusVarCount (Cat.idPorts ws ps) = 0
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: ps => by
      show 0 + plusVarCount (Cat.idPorts ws (_ :: ps)) = 0
      rw [plusVarCount_idPorts (_ :: ps)]

theorem plusVarCount_cupPorts : ∀ ps : List (ℕ × Bool), plusVarCount (Cat.cupPorts ws ps) = 0
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: ps => by
      show 0 + (0 + (plusVarCount (Cat.cupPorts ws (_ :: ps)) + 0)) = 0
      rw [plusVarCount_cupPorts (_ :: ps)]

theorem plusVarCount_capPorts : ∀ ps : List (ℕ × Bool), plusVarCount (Cat.capPorts ws ps) = 0
  | [] => rfl
  | [_] => rfl
  | p :: q :: ps => by
      show plusVarCount (Cat.idPorts ws (dualPorts (q :: ps))) + (0 + plusVarCount (Cat.idPorts ws (q :: ps))) +
        plusVarCount (Cat.capPorts ws (q :: ps)) = 0
      rw [plusVarCount_idPorts, plusVarCount_idPorts, plusVarCount_capPorts (q :: ps)]

theorem plusVarCount_crossRight (s c : Bool) : ∀ ps : List (ℕ × Bool), plusVarCount (Cat.crossRight ws s c ps) = 0
  | [] => rfl
  | p :: ps => by
      show 0 + (0 + 0) + (0 + (0 + 0)) + (0 + 0) + plusVarCount (Cat.idPorts ws ps) +
        (0 + plusVarCount (Cat.crossRight ws s c ps)) = 0
      rw [plusVarCount_idPorts, plusVarCount_crossRight s c ps]

theorem plusVarCount_crossLeftRev (s c : Bool) : ∀ ps : List (ℕ × Bool), plusVarCount (Cat.crossLeftRev ws s c ps) = 0
  | [] => rfl
  | q :: rest => by
      show plusVarCount (Cat.idPorts ws rest.reverse) + 0 + (plusVarCount (Cat.crossLeftRev ws s c rest) + 0) = 0
      rw [plusVarCount_idPorts, plusVarCount_crossLeftRev s c rest]

theorem plusVarCount_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : plusVarCount (Cat.crossLeft ws s c ps) = 0 :=
  plusVarCount_crossLeftRev Cat ws s c ps.reverse

/-! ## Local tensors with their legs -/

theorem plusVarCount_readsAt (i j : ℕ) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) :
    ∀ (offset : ℕ) (w : Word), plusVarCount (Cat.readsAt ws (leg i j) offset w) = (legKeysAt leg i j offset w).length
  | _, [] => rfl
  | offset, a :: rest => by
      show plusVarCount (leg i j offset a) + plusVarCount (Cat.readsAt ws (leg i j) (offset + 1) rest) = _
      rw [plusVarCount_readsAt i j leg (offset + 1) rest, legKeysAt, List.length_append, List.length_map,
        List.length_range]

theorem plusVarCount_wrapOcc (i j : ℕ) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (k : Fin P.R.signature.coupons) (u v : Word) :
    plusVarCount (Cat.wrapOcc ws (leg i j) k u v) = (occKeys leg i j u v).length := by
  show plusVarCount (Cat.readsAt ws (leg i j) 0 u) + (1 + plusVarCount (Cat.readsAt ws (leg i j) u.length v)) = _
  rw [plusVarCount_readsAt, plusVarCount_readsAt, occKeys, List.length_append, List.length_append,
    List.length_singleton]
  omega

theorem plusVarCount_occAt {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i j : ℕ}
    {k : Option (Fin P.R.signature.coupons)} {u v : Word} {x : CExpr P.R.signature}
    (h : Cat.occAt ws leg i j k u v = some x) : plusVarCount x = (occKeys leg i j u v).length := by
  unfold PlusCatalogue.occAt at h
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact plusVarCount_wrapOcc Cat ws i j leg k u v

/-! ## Detached trees -/

theorem plusVarCount_readoutMap (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) {e : CExpr P.R.signature}, Cat.readoutMap ws leg i s k d p j = some e →
      plusVarCount e = (occKeys leg i j [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))).length
  | 0, p, j, e, h => plusVarCount_occAt Cat ws h
  | d + 1, p, j, e, h => by
      simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, inner, hin, rfl⟩ := h
      simp only [plusVarCount, plusVarCount_crossRight, plusVarCount_readoutMap leg i s k d xz.2 j hin]
      omega

mutual
theorem plusVarCount_treeMap (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) {e : CExpr P.R.signature} {j' : ℕ}, Cat.treeMap ws leg i s t j = some (e, j') →
      plusVarCount e = (treeKeys Cat leg i s t j).1.length ∧ j' = (treeKeys Cat leg i s t j).2
  | .equality cs, j, e, j', h => by
      rw [PlusCatalogue.treeMap] at h
      rw [treeKeys]
      exact plusVarCount_forestMap leg i s cs j h
  | .crossing _ p inv c, j, e, j', h => by
      rw [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hc, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [treeKeys]
      obtain ⟨h1, h2⟩ := plusVarCount_treeMap leg i s c j hc
      refine ⟨?_, h2⟩
      simp only [plusVarCount, plusVarCount_crossRight, h1]
      omega
  | .readout _ k p d, j, e, j', h => by
      rw [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e₀, he₀, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [treeKeys]
      exact ⟨plusVarCount_readoutMap Cat ws leg i s k d p j he₀, rfl⟩
  | .corner _, j, e, j', h => by
      rw [PlusCatalogue.treeMap] at h
      exact absurd h (by simp)

theorem plusVarCount_forestMap (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) {e : CExpr P.R.signature} {j' : ℕ}, Cat.forestMap ws leg i s cs j = some (e, j') →
      plusVarCount e = (forestKeys Cat leg i s cs j).1.length ∧ j' = (forestKeys Cat leg i s cs j).2
  | .nil, j, e, j', h => by
      rw [PlusCatalogue.forestMap] at h
      exact absurd h (by simp)
  | .cons t .nil, j, e, j', h => by
      rw [PlusCatalogue.forestMap] at h
      rw [forestKeys]
      exact plusVarCount_treeMap leg i s t j h
  | .cons t (.cons t' rest), j, e, j', h => by
      rw [PlusCatalogue.forestMap] at h <;> try (intro hh; cases hh)
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨ht1, ht2⟩ := plusVarCount_treeMap leg i s t (j + 1) htj
      rw [ht2] at hrj
      obtain ⟨hr1, hr2⟩ := plusVarCount_forestMap leg i s (.cons t' rest) _ hrj
      rw [forestKeys] <;> try (intro hh; cases hh)
      refine ⟨?_, hr2⟩
      simp only [plusVarCount, plusVarCount_occAt Cat ws hdup, ht1, hr1, List.length_append]
      omega
end

/-! ## The expansion node after node -/

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)

set_option maxHeartbeats 4000000 in
/-- **The expansion of a node has as many variables as its keys**, when the earlier nodes have as many as theirs and
the map of a rotated form has as many as `rotT` gives. -/
theorem plusVarCount_nodePlus (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (envK : ℕ → List PlusVarKey) (henv : ∀ j x, env j = some x → plusVarCount x = (envK j).length) (i : ℕ)
    (hrot : ∀ tR tL j k x, Cat.nodePlus ws leg K legs env i (.rotMap tR tL j k) = some x →
      plusVarCount x = (rotT i tR tL j k envK).length) :
    ∀ (e : ENode) {x : CExpr P.R.signature}, Cat.nodePlus ws leg K legs env i e = some x →
      plusVarCount x = (nodeTextKeys Cat ws leg K rotT envK i e).length
  | .fixed t s g, x, h => plusVarCount_occAt Cat ws h
  | .fixedMap t s g, x, h => plusVarCount_occAt Cat ws h
  | .cup p, x, h => by
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at h
      subst h; rfl
  | .ident p, x, h => by
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at h
      subst h; rfl
  | .rotMap tR tL j k, x, h => hrot tR tL j k x h
  | .juxt a b, x, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      simp only [nodeTextKeys, plusVarCount, List.length_append, henv a x₁ h₁, henv b y h₂]
  | .mtensor a b, x, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      simp only [nodeTextKeys, plusVarCount, List.length_append, henv a x₁ h₁, henv b y h₂]
  | .placeCup p a n, x, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, rfl⟩ := h
      simp only [nodeTextKeys, plusVarCount, plusVarCount_idPorts, henv a x₁ h₁]
      omega
  | .rotate a n, x, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, rfl⟩ := h
      simp only [nodeTextKeys, plusVarCount, plusVarCount_idPorts, plusVarCount_cupPorts, plusVarCount_capPorts,
        henv a x₁ h₁]
      omega
  | .close a n p, x, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, d, -, rfl⟩ := h
      simp only [nodeTextKeys, plusVarCount, plusVarCount_idPorts, henv a x₁ h₁]
      omega
  | .apply m a, x, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      simp only [nodeTextKeys, plusVarCount, List.length_append, henv a x₁ h₁, henv m y h₂]
  | .mcomp a b, x, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      simp only [nodeTextKeys, plusVarCount, List.length_append, henv a x₁ h₁, henv b y h₂]
  | .scalar c a, x, h => by
      simp only [PlusCatalogue.nodePlus] at h
      exact henv a x h
  | .bend a n, x, h => by
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, rfl⟩ := h
      simp only [nodeTextKeys, plusVarCount, plusVarCount_idPorts, plusVarCount_cupPorts, henv a x₁ h₁]
      omega
  | .transport p w inv, x, h => by
      simp only [PlusCatalogue.nodePlus] at h
      simp only [nodeTextKeys, List.length_singleton]
      split at h
      · split_ifs at h <;> (simp only [Option.some.injEq] at h; subst h; simp [plusVarCount])
      · split_ifs at h
        simp only [Option.some.injEq] at h
        subst h
        simp [plusVarCount]
      · exact absurd h (by simp)
  | .detached t w, x, h => by
      simp only [PlusCatalogue.nodePlus] at h
      simp only [nodeTextKeys]
      split at h
      · rename_i m hm
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, -, rfl⟩ := h
        obtain ⟨ht1, ht2⟩ := plusVarCount_treeMap Cat ws leg i (Cat.side m) t 2 htm
        rw [ht2] at htwo
        simp only [hm, detTopKeys, plusVarCount, plusVarCount_occAt Cat ws hincl, plusVarCount_occAt Cat ws hone,
          plusVarCount_occAt Cat ws htwo, ht1, plusVarCount_crossLeft, plusVarCount_idPorts, List.length_append]
        omega
      · exact absurd h (by simp)

/-- **The keys of the maps of rotated forms count their variables**: at every node, whenever the earlier nodes have as
many variables as their keys, the expansion of the map of a rotated form has as many as `rotT` gives. -/
def RotTextKeysOK (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (legs : ℕ → Option (List Item × List Item)) : Prop :=
  ∀ (env : ℕ → Option (CExpr P.R.signature)) (envK : ℕ → List PlusVarKey),
    (∀ j x, env j = some x → plusVarCount x = (envK j).length) →
      ∀ i tR tL j k x, Cat.nodePlus ws leg K legs env i (.rotMap tR tL j k) = some x →
        plusVarCount x = (rotT i tR tL j k envK).length

/-- Two lists of expansions and of keys agree in their numbers of variables. -/
def KeysCount (l : List (Option (CExpr P.R.signature))) (lK : List (List PlusVarKey)) : Prop :=
  l.length = lK.length ∧ ∀ j x, l.getD j none = some x → plusVarCount x = (lK.getD j []).length

theorem keysCount_append {l : List (Option (CExpr P.R.signature))} {lK : List (List PlusVarKey)}
    (h : KeysCount l lK) {o : Option (CExpr P.R.signature)} {ks : List PlusVarKey}
    (ho : ∀ x, o = some x → plusVarCount x = ks.length) : KeysCount (l ++ [o]) (lK ++ [ks]) := by
  refine ⟨by simp [h.1], fun j x hx => ?_⟩
  rcases Nat.lt_trichotomy j l.length with hj | rfl | hj
  · rw [List.getD_append _ _ _ _ hj] at hx
    rw [List.getD_append _ _ _ _ (h.1 ▸ hj)]
    exact h.2 j x hx
  · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self] at hx
    rw [List.getD_append_right _ _ _ _ (h.1 ▸ le_refl _), h.1, Nat.sub_self]
    exact ho x hx
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hx
    exact absurd hx (by simp)

theorem keysCount_plusFrom (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (legs : ℕ → Option (List Item × List Item)) (hrot : RotTextKeysOK Cat ws leg K rotT legs) :
    ∀ (es : List ENode) (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (accK : List (List PlusVarKey)),
      KeysCount acc accK →
        KeysCount (Cat.plusFrom ws leg K legs i acc es) (textKeysFrom Cat ws leg K rotT i accK es)
  | [], _, _, _, h => h
  | e :: rest, i, acc, accK, h => by
      rw [PlusCatalogue.plusFrom, textKeysFrom]
      refine keysCount_plusFrom rotT legs hrot rest (i + 1) _ _ (keysCount_append h fun x hx => ?_)
      exact plusVarCount_nodePlus Cat ws leg K rotT legs _ _ h.2 i
        (fun tR tL j k x hx => hrot _ _ h.2 i tR tL j k x hx) e hx

/-- **The expansion of a record has as many variables as its keys** (at a record whose root node has an expansion). -/
theorem plusVarCount_plusWith (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey) (r : Record)
    (hrot : RotTextKeysOK Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      rotT (r.exprLegs K))
    {x : CExpr P.R.signature}
    (hx : (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some x) :
    plusVarCount (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 = (Record.textKeys Cat K rotT r).length := by
  have h := (keysCount_plusFrom Cat r.program _ K rotT (r.exprLegs K) hrot r.exprs 0 [] [] ⟨rfl, fun j x hx => by
    simp at hx⟩).2 r.rootNode x hx
  show plusVarCount ((((Cat.plusFrom r.program _ K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none)).getD _) = _
  rw [hx]
  exact h

end SymPlGH.Paper.Section14Record
