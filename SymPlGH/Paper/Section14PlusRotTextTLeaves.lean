module

public import SymPlGH.Paper.Section14PlusRotSeamDLeaves
public import SymPlGH.Paper.Section14PlusDiscKindKeys
public import SymPlGH.Paper.Section14PlusTextDiscKeysCount
public import SymPlGH.Paper.Section14PlusDiscDLeaves

/-!
# The currents read after the ports in the expansion (Lemma 14.36, with Lemma 14.43)

In the expansion `D⁺` of a record (`PlusCatalogue.plusFrom`, keys `textKeysFrom` with `rotTextKeys`), a side of the
map of a rotated form that is transported past the ports `D` (`PlusCatalogue.sideCore`) reads the current after each
port (`transReadsT`, `leaves_transFT`), keyed `.trans i s m` (`transFKeys_readsT`). So the variable of the expansion
with the key `.trans i s m` reads the current `trF (D.drop m) M` undualled, with `M` the current transported
(`TransLeafT`): at a wire of a dual current `(N, true)`, `M` is `N` carried back across the string of `D`; at a wire of
an undualled current `(M, false)`, `D` is replaced by its dual. No variable of the expansion has the key of a local
tensor of a map of a rotated form in the disc (`.rot`). Node after node (`textTrans_plusFrom`, `textTrans_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-! ## The transports past the ports -/

section Trans

variable (ws : WordProgram)

/-- **The readers of the transport of a current past a list of ports**: the reader of the current after each port, the
last port first. -/
def transReadsT (M : ℕ) : List (ℕ × Bool) → List (CExpr P.R.signature)
  | [] => []
  | a :: L => transReadsT M L ++ [.read (P.X.letterOf (Cat.trF ws (a :: L) M, false))]

theorem leaves_transFT (M : ℕ) : ∀ D : List (ℕ × Bool), plusVarLeaves (Cat.transF ws D M) = transReadsT Cat ws M D
  | [] => rfl
  | [a] => rfl
  | a :: b :: L => by
      have ih := leaves_transFT M (b :: L)
      have e : Cat.transF ws (a :: b :: L) M = .comp (.tensor (.identity a) (Cat.transF ws (b :: L) M))
          (.tensor (Cat.transB ws a (Cat.trF ws (b :: L) M)) (Cat.idPorts ws (b :: L))) := rfl
      rw [e]
      simp only [plusVarLeaves, ih, leaves_idPorts, List.nil_append, List.append_nil]
      rfl

theorem length_transReadsT (M : ℕ) : ∀ D : List (ℕ × Bool), (transReadsT Cat ws M D).length = D.length
  | [] => rfl
  | _ :: L => by simp [transReadsT, length_transReadsT M L]

theorem length_transFKeysT (i : ℕ) (s : Bool) : ∀ (n off : ℕ), (transFKeys i s off n).length = n
  | 0, _ => rfl
  | n + 1, off => by simp [transFKeys, length_transFKeysT i s n (off + 1)]

/-- **The keys of the transport name its readers**: at a common position the key is `.trans i s (off + m)` and the
reader reads the current `trF (D.drop m) M`. -/
theorem transFKeys_readsT (i : ℕ) (s : Bool) (M : ℕ) :
    ∀ (D : List (ℕ × Bool)) (off t : ℕ) (key : PlusVarKey) (x : CExpr P.R.signature),
      (transFKeys i s off D.length)[t]? = some key → (transReadsT Cat ws M D)[t]? = some x →
        ∃ m, m < D.length ∧ key = .trans i s (off + m) ∧
          x = .read (P.X.letterOf (Cat.trF ws (D.drop m) M, false))
  | [], _, _, _, _, hk, _ => by simp [transFKeys] at hk
  | a :: L, off, t, key, x, hk, hx => by
      have hlen : (transFKeys i s (off + 1) L.length).length = (transReadsT Cat ws M L).length := by
        rw [length_transFKeysT, length_transReadsT]
      simp only [List.length_cons, transFKeys, transReadsT] at hk hx
      by_cases ht : t < (transReadsT Cat ws M L).length
      · rw [List.getElem?_append_left ht] at hx
        rw [List.getElem?_append_left (by rw [hlen]; exact ht)] at hk
        obtain ⟨m, hm, rfl, rfl⟩ := transFKeys_readsT i s M L (off + 1) t key x hk hx
        exact ⟨m + 1, by simp; omega, by rw [show off + 1 + m = off + (m + 1) by omega], rfl⟩
      · rw [List.getElem?_append_right (by omega)] at hx
        rw [List.getElem?_append_right (by rw [hlen]; omega), hlen] at hk
        rcases h : t - (transReadsT Cat ws M L).length with _ | n
        · rw [h] at hk hx
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hx
          subst hk hx
          exact ⟨0, by simp, by simp, rfl⟩
        · rw [h] at hk
          simp at hk

end Trans

/-! ## The currents -/

/-- **The current read after the port `m` of the side `s` in the expansion**: at the map of a rotated form at the node
`i` whose side `s` has one wire `a` in its source and one wire `b` in its target, the side is transported past the
ports `D` of the dual of the first items of the target of the map, and the reader `x` reads the current after the
port `m`: at `a` spelled `(N, true)` the current `M` is `N` carried back across the string of `D`, transported back to
`N` past `D`, and `x` reads `trF (D.drop m) M`; at `a` spelled `(N, false)` the transport is past the dual of `D` and
`x` reads `trF ((dualPorts D).drop m) N`. -/
def TransLeafT (i : ℕ) (s : Bool) (m : ℕ) (x : CExpr P.R.signature) : Prop :=
  ∃ tR tL j k cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt ∧
    ∃ (a b : Letter) (N : ℕ), (if s then cR.1 else cL.1) = [.wire a] ∧ (if s then cRt.2 else cLt.2) = [.wire b] ∧
      ((Cat.wl a = [(N, true)] ∧ (Cat.inclusion (Cat.side a) a).isSome ∧
          Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord r.program (dualPorts (Cat.ports r.program cJ.1)))) N) ∧
          Cat.trF r.program (dualPorts (Cat.ports r.program cJ.1))
            (Cat.trW (WordNode.dualWord (Cat.portsWord r.program (dualPorts (Cat.ports r.program cJ.1)))) N) = N ∧
          Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord r.program (dualPorts (Cat.ports r.program cJ.1)))) N,
            true)] ∧
          m < (dualPorts (Cat.ports r.program cJ.1)).length ∧
          x = .read (P.X.letterOf (Cat.trF r.program ((dualPorts (Cat.ports r.program cJ.1)).drop m)
            (Cat.trW (WordNode.dualWord (Cat.portsWord r.program (dualPorts (Cat.ports r.program cJ.1)))) N), false))) ∨
        (Cat.wl a = [(N, false)] ∧ Cat.bank N ∧
          Cat.wl b = [(Cat.trF r.program (dualPorts (dualPorts (Cat.ports r.program cJ.1))) N, false)] ∧
          m < (dualPorts (dualPorts (Cat.ports r.program cJ.1))).length ∧
          x = .read (P.X.letterOf (Cat.trF r.program ((dualPorts (dualPorts (Cat.ports r.program cJ.1))).drop m) N,
            false))))

/-- The condition on a variable of the expansion from its key: the current of `TransLeafT` at the key of a reader after
a port of a side, and no key of a local tensor of a map of a rotated form in the disc. -/
def TransKeyT : PlusVarKey → CExpr P.R.signature → Prop
  | .trans i s m, x => TransLeafT Cat K r i s m x
  | .rot _ _ _, _ => False
  | _, _ => True

section Lists

variable {Cat K r}

theorem forall₂_transKeyT_of_len :
    ∀ {ks : List PlusVarKey} {xs : List (CExpr P.R.signature)}, ks.length = xs.length →
      (∀ k ∈ ks, ∀ x, TransKeyT Cat K r k x) → List.Forall₂ (TransKeyT Cat K r) ks xs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | k :: ks, x :: xs, h, hk => .cons (hk k (by simp) x)
      (forall₂_transKeyT_of_len (by simpa using h) fun k' hk' => hk k' (by simp [hk']))

theorem transKeyT_of_atLeg {k : PlusVarKey} (hk : k.AtLeg) (x : CExpr P.R.signature) : TransKeyT Cat K r k x := by
  cases k <;> trivial

end Lists

/-! ## A side of the map of a rotated form -/

section Side

variable {Cat K r}

set_option maxHeartbeats 1000000 in
/-- **A side of the map of a rotated form keeps the currents**: where the side is its given expression, its keys; where
it is transported past the ports, its readers are keyed `.trans i s m` and read the currents of `TransLeafT`. -/
theorem side_transT {i tR tL j k : ℕ} {cJ cR cL cLt cRt : List Item × List Item} (s : Bool) (ok : Bool)
    (hnode : ok = true → RotNodeAt K r i tR tL j k cJ cR cL cLt cRt)
    (wires tgtWires : List Item) (hw : wires = if s then cR.1 else cL.1)
    (ht : tgtWires = if s then cRt.2 else cLt.2)
    (x : CExpr P.R.signature) (xk : List PlusVarKey) (hx : List.Forall₂ (TransKeyT Cat K r) xk (plusVarLeaves x)) :
    List.Forall₂ (TransKeyT Cat K r)
      (sideKeys Cat r.program i s (dualPorts (Cat.ports r.program cJ.1)) ok wires tgtWires xk)
      (plusVarLeaves (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) ok wires tgtWires x)) := by
  by_cases hok : ok = true
  swap
  · simp only [PlusCatalogue.sideE, sideKeys, hok, Bool.false_eq_true, ↓reduceIte]
    exact hx
  have hn := hnode hok
  subst hok
  rcases wires with _ | ⟨(⟨i1, d1⟩ | a), _ | ⟨w2, rest⟩⟩ <;>
    rcases tgtWires with _ | ⟨(⟨i2, d2⟩ | b), _ | ⟨t2, rest'⟩⟩
  · simp only [PlusCatalogue.sideE, PlusCatalogue.sideCore, sideKeys, ↓reduceIte, leaves_idPorts]
    exact .nil
  all_goals try (simpa only [PlusCatalogue.sideE, PlusCatalogue.sideCore, sideKeys, ↓reduceIte] using hx)
  simp only [PlusCatalogue.sideE, sideKeys, ↓reduceIte, PlusCatalogue.sideCore]
  generalize hl : Cat.wl a = l
  rcases l with _ | ⟨⟨N, o⟩, _ | ⟨c, l'⟩⟩
  · exact hx
  · cases o with
    | true =>
      simp only []
      by_cases hc : (Cat.inclusion (Cat.side a) a).isSome = true ∧
          Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord r.program (dualPorts (Cat.ports r.program cJ.1)))) N) ∧
          Cat.trF r.program (dualPorts (Cat.ports r.program cJ.1))
            (Cat.trW (WordNode.dualWord (Cat.portsWord r.program (dualPorts (Cat.ports r.program cJ.1)))) N) = N ∧
          Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord r.program (dualPorts (Cat.ports r.program cJ.1))))
            N, true)]
      · simp only [hc, and_self, ↓reduceIte, plusVarLeaves, leaves_idPorts, leaves_transFT, List.nil_append,
          List.append_nil]
        refine forall₂_of_rel_getElem? _ _ (by rw [length_transFKeysT, length_transReadsT]) fun t key y hk hy => ?_
        obtain ⟨m, hm, rfl, rfl⟩ := transFKeys_readsT Cat r.program i s _ _ 0 t key y hk hy
        rw [Nat.zero_add]
        exact ⟨tR, tL, j, k, cJ, cR, cL, cLt, cRt, hn, a, b, N, hw.symm, ht.symm,
          Or.inl ⟨hl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hm, rfl⟩⟩
      · simp only [hc, ↓reduceIte]
        exact hx
    | false =>
      simp only []
      by_cases hc : Cat.bank N ∧ Cat.wl b = [(Cat.trF r.program (dualPorts (dualPorts (Cat.ports r.program cJ.1))) N,
          false)]
      · simp only [hc, and_self, ↓reduceIte, plusVarLeaves, leaves_idPorts, leaves_cupPorts, leaves_capPorts,
          leaves_transFT, List.nil_append, List.append_nil]
        refine forall₂_of_rel_getElem? _ _ (by rw [length_transFKeysT, length_transReadsT]) fun t key y hk hy => ?_
        obtain ⟨m, hm, rfl, rfl⟩ := transFKeys_readsT Cat r.program i s _ _ 0 t key y hk hy
        rw [Nat.zero_add]
        exact ⟨tR, tL, j, k, cJ, cR, cL, cLt, cRt, hn, a, b, N, hw.symm, ht.symm,
          Or.inr ⟨hl, hc.1, hc.2, hm, rfl⟩⟩
      · simp only [hc, ↓reduceIte]
        exact hx
  · cases o <;> exact hx

end Side

/-! ## The nodes of the expansion -/

section Nodes

variable {Cat K r} (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The map of a rotated form keeps the currents**: its sides (`side_transT`) and its map. -/
theorem rotMap_transT (env : ℕ → Option (CExpr P.R.signature)) (envK : ℕ → List PlusVarKey)
    (henv : ∀ j x, env j = some x → List.Forall₂ (TransKeyT Cat K r) (envK j) (plusVarLeaves x)) {i tR tL j k : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) {x : CExpr P.R.signature}
    (hx : Cat.nodePlus r.program leg K (r.exprLegs K) env i (.rotMap tR tL j k) = some x) :
    List.Forall₂ (TransKeyT Cat K r) (rotTextKeys Cat r.program (r.exprLegs K) i tR tL j k envK) (plusVarLeaves x) := by
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
  obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hcL, cLt, hcLt, cRt, hcRt,
    rfl⟩ := hx
  unfold rotTextKeys
  rw [hlR, hlL, hlJ]
  simp only [hcJ, hcR, hcL, hcLt, hcRt]
  have hnode : cJ.1.all (itemIsNode r.program) = true → RotNodeAt K r i tR tL j k cJ cR cL cLt cRt :=
    fun h => ⟨hi, lR, lL, lJ, hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, h⟩
  have kR := side_transT true _ hnode cR.1 cRt.2 rfl rfl xR (envK tR) (henv tR xR hxR)
  have kL := side_transT false _ hnode cL.1 cLt.2 rfl rfl xL (envK tL) (henv tL xL hxL)
  simp only [plusVarLeaves, leaves_idPorts, leaves_cupPorts, leaves_capPorts, List.nil_append, List.append_nil]
  exact List.rel_append (List.rel_append kL kR) (henv j xJ hxJ)

theorem forall₂_transKeyT_occAt {i j : ℕ} {kk : Option (Fin P.R.signature.coupons)} {u v : Word}
    {x : CExpr P.R.signature} (h : Cat.occAt r.program leg i j kk u v = some x) :
    List.Forall₂ (TransKeyT Cat K r) (occKeys leg i j u v) (plusVarLeaves x) :=
  forall₂_transKeyT_of_len ((plusVarCount_occAt Cat r.program h).symm.trans (plusVarCount_eq_length x))
    fun k hk y => transKeyT_of_atLeg (occKeys_atLeg leg i j u v k hk) y

set_option maxHeartbeats 4000000 in
/-- **The expansion of a node keeps the currents** when those of the earlier nodes do. -/
theorem nodePlus_transT (env : ℕ → Option (CExpr P.R.signature)) (envK : ℕ → List PlusVarKey)
    (henv : ∀ j x, env j = some x → List.Forall₂ (TransKeyT Cat K r) (envK j) (plusVarLeaves x)) {i : ℕ}
    {e : ENode} (he : r.exprs.getD i (.cup 0) = e) :
    ∀ {x : CExpr P.R.signature}, Cat.nodePlus r.program leg K (r.exprLegs K) env i e = some x →
      List.Forall₂ (TransKeyT Cat K r)
        (nodeTextKeys Cat r.program leg K (rotTextKeys Cat r.program (r.exprLegs K)) envK i e) (plusVarLeaves x) := by
  intro x h
  cases e with
  | fixed t s g => exact forall₂_transKeyT_occAt leg h
  | fixedMap t s g => exact forall₂_transKeyT_occAt leg h
  | cup p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at h
      subst h; exact .nil
  | ident p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at h
      subst h; exact .nil
  | rotMap tR tL j k => exact rotMap_transT leg env envK henv he h
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      exact List.rel_append (henv a x₁ h₁) (henv b y h₂)
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      exact List.rel_append (henv a x₁ h₁) (henv b y h₂)
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, rfl⟩ := h
      simp only [nodeTextKeys, plusVarLeaves, leaves_idPorts, List.append_nil, List.nil_append]
      exact henv a x₁ h₁
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, rfl⟩ := h
      simp only [nodeTextKeys, plusVarLeaves, leaves_idPorts, leaves_cupPorts, leaves_capPorts, List.append_nil,
        List.nil_append]
      exact henv a x₁ h₁
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, d, -, rfl⟩ := h
      simp only [nodeTextKeys, plusVarLeaves, leaves_idPorts, List.append_nil, List.nil_append]
      exact henv a x₁ h₁
  | apply m a =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      exact List.rel_append (henv a x₁ h₁) (henv m y h₂)
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      exact List.rel_append (henv a x₁ h₁) (henv b y h₂)
  | scalar c a =>
      simp only [PlusCatalogue.nodePlus] at h
      exact henv a x h
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, rfl⟩ := h
      simp only [nodeTextKeys, plusVarLeaves, leaves_idPorts, leaves_cupPorts, List.append_nil, List.nil_append]
      exact henv a x₁ h₁
  | transport p w inv =>
      simp only [PlusCatalogue.nodePlus] at h
      simp only [nodeTextKeys]
      split at h
      · split_ifs at h <;> (simp only [Option.some.injEq] at h; subst h; exact .cons trivial .nil)
      · split_ifs at h
        simp only [Option.some.injEq] at h
        subst h
        exact .cons trivial .nil
      · exact absurd h (by simp)
  | detached t w =>
      simp only [PlusCatalogue.nodePlus] at h
      simp only [nodeTextKeys]
      split at h
      · rename_i m hm
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, -, rfl⟩ := h
        obtain ⟨ht1, ht2⟩ := plusVarCount_treeMap Cat r.program leg i (Cat.side m) t 2 htm
        rw [ht2] at htwo
        refine forall₂_transKeyT_of_len ?_ fun k hk y => transKeyT_of_atLeg ?_ y
        · rw [← plusVarCount_eq_length]
          simp only [hm, detTopKeys, plusVarCount, plusVarCount_occAt Cat r.program hincl,
            plusVarCount_occAt Cat r.program hone, plusVarCount_occAt Cat r.program htwo, ht1,
            plusVarCount_crossLeft, plusVarCount_idPorts, List.length_append]
          omega
        · simp only [hm, detTopKeys, List.mem_append] at hk
          rcases hk with ((hk | hk) | hk) | hk
          · exact occKeys_atLeg leg i 0 _ _ k hk
          · exact occKeys_atLeg leg i 1 _ _ k hk
          · exact treeKeys_atLeg Cat leg i _ t 2 k hk
          · exact occKeys_atLeg leg i _ _ _ k hk
      · exact absurd h (by simp)

/-- Two lists of expansions and of keys that keep the currents. -/
def TransRel (l : List (Option (CExpr P.R.signature))) (lK : List (List PlusVarKey)) : Prop :=
  l.length = lK.length ∧ ∀ j x, l.getD j none = some x → List.Forall₂ (TransKeyT Cat K r) (lK.getD j []) (plusVarLeaves x)

theorem transRel_append {l : List (Option (CExpr P.R.signature))} {lK : List (List PlusVarKey)}
    (h : TransRel (Cat := Cat) (K := K) (r := r) l lK) {o : Option (CExpr P.R.signature)} {ks : List PlusVarKey}
    (ho : ∀ x, o = some x → List.Forall₂ (TransKeyT Cat K r) ks (plusVarLeaves x)) :
    TransRel (Cat := Cat) (K := K) (r := r) (l ++ [o]) (lK ++ [ks]) := by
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

/-- **The expansions of the nodes written along the expressions keep the currents.** -/
theorem transRel_plusFrom :
    ∀ (es : List ENode) (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (accK : List (List PlusVarKey)),
      r.exprs.drop i = es → TransRel (Cat := Cat) (K := K) (r := r) acc accK →
        TransRel (Cat := Cat) (K := K) (r := r) (Cat.plusFrom r.program leg K (r.exprLegs K) i acc es)
          (textKeysFrom Cat r.program leg K (rotTextKeys Cat r.program (r.exprLegs K)) i accK es)
  | [], _, _, _, _, h => h
  | e :: rest, i, acc, accK, hd, h => by
      have he : r.exprs.getD i (.cup 0) = e := by
        have := congrArg (fun l => l[0]?) hd
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
        rw [List.getD_eq_getElem?_getD, this]; rfl
      rw [PlusCatalogue.plusFrom, textKeysFrom]
      refine transRel_plusFrom rest (i + 1) _ _ ?_ (transRel_append h fun x hx => ?_)
      · rw [← List.drop_drop, hd]; rfl
      · exact nodePlus_transT leg _ _ h.2 he hx

/-- **The expansion of the root keeps the currents**: at every variable of the expansion of the node `r.rootNode`, the
key `.trans i s m` reads the current of `TransLeafT`, and no key is that of a local tensor of a map of a rotated form
in the disc. -/
theorem textTrans_root {x : CExpr P.R.signature}
    (hx : (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some x) :
    List.Forall₂ (TransKeyT Cat K r)
      ((textKeysFrom Cat r.program leg K (rotTextKeys Cat r.program (r.exprLegs K)) 0 [] r.exprs).getD r.rootNode [])
      (plusVarLeaves x) :=
  (transRel_plusFrom leg r.exprs 0 [] [] rfl ⟨rfl, fun j x hx => by simp at hx⟩).2 r.rootNode x hx

end Nodes

end SymPlGH.Paper.Section14Record
