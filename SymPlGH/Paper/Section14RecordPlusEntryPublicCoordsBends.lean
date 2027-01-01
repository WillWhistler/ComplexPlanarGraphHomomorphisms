module

public import SymPlGH.Paper.Section14RecordPlusRunsChainTopsPlus
public import SymPlGH.Paper.Section14RecordPlusRunsChainPublicStarts

/-!
# The bends of `D⁺` stand at base addresses (Section 14.10, Lemma 14.47; Lemma 14.37)

Every bend of the expansion with markers of a covered record stands at a base address (`Record.bendsIn_plusTagged`):
the flattened address of a node, or an address of the literal letters and the empty node. The crossings with a colour
letter stand at the concatenations of a port with a colour letter, but these are tables, not bends. So a bend of
`D⁺` with letters on a node that is no literal letter stands at a flattened node (`Record.bend_lt_n0`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- **Every bend of an expression stands at an address with the property `G`.** -/
def BendsIn (G : ℕ → Prop) : CExpr S → Prop
  | .cup w => G w.1
  | .cap w => G w.1
  | .comp f g => BendsIn G f ∧ BendsIn G g
  | .tensor f g => BendsIn G f ∧ BendsIn G g
  | _ => True

theorem bendsIn_leaf (G : ℕ → Prop) : ∀ (c : CExpr S) (o : ℕ), BendsIn G c → ∀ o' (q : ℕ × Bool),
    ((o', CExpr.cup q) ∈ leavesFrom c o ∨ (o', CExpr.cap q) ∈ leavesFrom c o) → G q.1
  | .comp f g, o, h, o', q, hm => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with (hm | hm) | (hm | hm)
      · exact bendsIn_leaf G f o h.1 o' q (Or.inl hm)
      · exact bendsIn_leaf G g _ h.2 o' q (Or.inl hm)
      · exact bendsIn_leaf G f o h.1 o' q (Or.inr hm)
      · exact bendsIn_leaf G g _ h.2 o' q (Or.inr hm)
  | .tensor f g, o, h, o', q, hm => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with (hm | hm) | (hm | hm)
      · exact bendsIn_leaf G f o h.1 o' q (Or.inl hm)
      · exact bendsIn_leaf G g _ h.2 o' q (Or.inl hm)
      · exact bendsIn_leaf G f o h.1 o' q (Or.inr hm)
      · exact bendsIn_leaf G g _ h.2 o' q (Or.inr hm)
  | .cup w, o, h, o', q, hm => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.cup.injEq, reduceCtorEq, and_false,
        or_false] at hm
      rw [hm.2]; exact h
  | .cap w, o, h, o', q, hm => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.cap.injEq, reduceCtorEq, and_false,
        false_or] at hm
      rw [hm.2]; exact h
  | .occ _, _, _, _, _, hm | .read _, _, _, _, _, hm | .select _, _, _, _, _, hm | .identity _, _, _, _, _, hm
  | .table _ _ _, _, _, _, _, hm => by simp [leavesFrom] at hm

end Generic

namespace PlusCatalogue

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- The expression has its bends at base addresses. -/
abbrev BI (Cat : PlusCatalogue P) (ws : WordProgram) (c : CExpr P.R.signature) : Prop := BendsIn (Cat.BaseAddr ws) c

theorem bi_idPorts : ∀ ps : List (ℕ × Bool), Cat.BI ws (Cat.idPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: qs => ⟨trivial, bi_idPorts (q :: qs)⟩

theorem bi_cupPorts : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.BPT ws p) → Cat.BI ws (Cat.cupPorts ws ps)
  | [], _ => trivial
  | [p], h => (h p (List.mem_singleton_self _) : Cat.BaseAddr ws p.1)
  | p :: q :: qs, h => ⟨(h p (List.mem_cons_self ..) : Cat.BaseAddr ws p.1), trivial,
      bi_cupPorts (q :: qs) (fun p' hp' => h p' (List.mem_cons_of_mem _ hp')), trivial⟩

theorem bi_capPorts : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.BPT ws p) → Cat.BI ws (Cat.capPorts ws ps)
  | [], _ => trivial
  | [p], h => (h p (List.mem_singleton_self _) : Cat.BaseAddr ws p.1)
  | p :: q :: qs, h =>
      have hq : ∀ p' ∈ q :: qs, Cat.BPT ws p' := fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
      ⟨⟨bi_idPorts _, (h p (List.mem_cons_self ..) : Cat.BaseAddr ws p.1), bi_idPorts _⟩, bi_capPorts (q :: qs) hq⟩

theorem bi_crossP (s c : Bool) (p : ℕ × Bool) : Cat.BI ws (Cat.crossProgram ws s c p) := trivial

theorem bi_crossPinv (s c : Bool) {p : ℕ × Bool} (h : Cat.BPT ws p) : Cat.BI ws (Cat.crossPinv ws s c p) :=
  ⟨⟨(h : Cat.BaseAddr ws p.1), trivial, trivial⟩, ⟨trivial, bi_crossP s c (p.1, !p.2), trivial⟩,
    trivial, trivial, (h : Cat.BaseAddr ws p.1)⟩

theorem bi_crossLeftRev (s c : Bool) : ∀ qs : List (ℕ × Bool), Cat.BI ws (Cat.crossLeftRev ws s c qs)
  | [] => trivial
  | q :: rest => ⟨⟨bi_idPorts _, bi_crossP s c q⟩, bi_crossLeftRev s c rest, trivial⟩

theorem bi_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : Cat.BI ws (Cat.crossLeft ws s c ps) :=
  bi_crossLeftRev s c _

theorem bi_crossRight (s c : Bool) :
    ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Cat.BPT ws q) → Cat.BI ws (Cat.crossRight ws s c ps)
  | [], _ => trivial
  | p :: ps, h =>
      have hr : ∀ q' ∈ ps, Cat.BPT ws q' := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      ⟨⟨bi_crossPinv s c (h p (List.mem_cons_self ..)), bi_idPorts _⟩, trivial, bi_crossRight s c ps hr⟩

theorem bi_readsAt (i j : ℕ) : ∀ (offset : ℕ) (w : Word), Cat.BI ws (Cat.readsAt ws (Cat.legTag ws i j) offset w)
  | _, [] => trivial
  | offset, _ :: rest => ⟨trivial, bi_readsAt i j (offset + 1) rest⟩

theorem bi_occAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occAt ws (Cat.legTag ws) i j k u v = some c → Cat.BI ws c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact ⟨bi_readsAt i j _ _, trivial, bi_readsAt i j _ _⟩

theorem bi_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (c : CExpr P.R.signature), Cat.readoutMap ws (Cat.legTag ws) i s k d p j = some c → Cat.BI ws c
  | 0, _, j, c, h => bi_occAt i j _ _ _ c h
  | d + 1, p, j, c, h => by
      simp only [readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, inner, hin, rfl⟩ := h
      exact ⟨⟨trivial, (bp_flatAddr _ true : Cat.BPT ws _)⟩,
        ⟨bi_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact bp_flatAddr _ true),
          trivial⟩,
        trivial, bi_readoutMap i s k d xz.2 j inner hin, trivial⟩

mutual
theorem bi_treeMap (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.treeMap ws (Cat.legTag ws) i s t j = some c →
      Cat.BI ws c.1
  | .equality cs, j, c, h => by
      simp only [treeMap] at h
      exact bi_forestMap i s cs j c h
  | .crossing _ p inv ch, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      have hg := bi_treeMap i s ch j cj hcj
      cases inv
      · exact ⟨⟨trivial, (bp_flatAddr _ true : Cat.BPT ws _)⟩,
          ⟨bi_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact bp_flatAddr _ true),
            trivial⟩, trivial, hg, trivial⟩
      · exact ⟨⟨trivial, (bp_flatAddr _ false : Cat.BPT ws _)⟩,
          ⟨bi_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact bp_flatAddr _ false),
            trivial⟩, trivial, hg, trivial⟩
  | .readout _ k p d, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      exact bi_readoutMap i s k d p j e he
  | .corner _, j, c, h => by simp [treeMap] at h

theorem bi_forestMap (i : ℕ) (s : Bool) :
    ∀ (f : RForest) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.forestMap ws (Cat.legTag ws) i s f j = some c →
      Cat.BI ws c.1
  | .nil, j, c, h => by simp [forestMap] at h
  | .cons t .nil, j, c, h => by
      simp only [forestMap] at h
      exact bi_treeMap i s t j c h
  | .cons t (.cons t' rest), j, c, h => by
      simp only [forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      exact ⟨bi_occAt i j _ _ _ dup hdup, bi_forestMap i s (.cons t' rest) tj.2 rj hrj, bi_treeMap i s t (j + 1) tj htj⟩
end

theorem bi_transB (a : ℕ × Bool) (M : ℕ) : Cat.BI ws (Cat.transB ws a M) := ⟨trivial, trivial, trivial⟩

theorem bi_transF : ∀ (D : List (ℕ × Bool)) (M : ℕ), Cat.BI ws (Cat.transF ws D M)
  | [], _ => trivial
  | [a], M => bi_transB a M
  | a :: b :: L, _ => ⟨⟨trivial, bi_transF (b :: L) _⟩, bi_transB a _, bi_idPorts _⟩

theorem bi_sideE {D : List (ℕ × Bool)} (hD : ∀ q ∈ D, Cat.BPT ws q) {ok : Bool} {wires : List Item}
    {tgtWires : List Item} {x : CExpr P.R.signature} (hx : Cat.BI ws x) (hcl : Cat.BankClosed) :
    Cat.BI ws (Cat.sideE ws D ok wires tgtWires x) := by
  unfold sideE
  split_ifs with h
  swap
  · exact hx
  unfold sideCore
  split
  · exact bi_idPorts _
  · rename_i a b
    have hW : ∀ y, Cat.wl a = [y] → y ∈ Cat.letters := fun y hy =>
      Cat.wl_listed a _ (by rw [hy]; exact List.mem_singleton_self _)
    split
    · rename_i N hN
      split_ifs with hc
      · obtain ⟨-, hbM, -, -⟩ := hc
        have hMf := (hcl [] _ hbM).2
        have hNt := hW _ hN
        have hNf : (N, false) ∈ Cat.letters := by simpa using Cat.letters_dual _ hNt
        exact ⟨⟨trivial, bi_idPorts _, (bp_leaf hMf false : Cat.BPT ws _)⟩,
          ⟨trivial, bi_transF D _, trivial⟩,
          (bp_leaf hNf false : Cat.BPT ws _), bi_idPorts _, trivial⟩
      · exact hx
    · rename_i M hM
      split_ifs with hb'
      · exact ⟨⟨bi_cupPorts _ hD, trivial, bi_idPorts _⟩,
          ⟨bi_idPorts _, bi_transF (dualPorts D) M, bi_idPorts _⟩,
          bi_idPorts _, trivial, bi_capPorts _ hD⟩
      · exact hx
    · exact hx
  · exact hx

variable (K : RecordKit)

theorem bi_nodePlus (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j c, env j = some c → Cat.BI ws c) (i : ℕ) :
    ∀ (e : ENode), Cat.NodeCovered ws K e → ∀ c, Cat.nodePlus ws (Cat.legTag ws) K legs env i e = some c →
      Cat.BI ws c := by
  intro e hcov c h
  cases e with
  | fixed t s g => exact bi_occAt i 0 _ _ _ c h
  | fixedMap t s g => exact bi_occAt i 0 _ _ _ c h
  | cup p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact (bp_flatAddr p false : Cat.BPT ws _)
  | ident p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; trivial
  | rotMap tR tL j k =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, -, lL, -, lJ, -, cJ, -, cR, -, cL, -, cLt, -, cRt, -, rfl⟩ := h
      exact ⟨⟨bi_idPorts _, bi_cupPorts _ (bp_dualPorts (bp_ports _))⟩,
        ⟨⟨⟨bi_idPorts _, bi_sideE (bp_dualPorts (bp_ports _)) (henv _ _ hxL) hcov.1⟩,
          bi_sideE (bp_dualPorts (bp_ports _)) (henv _ _ hxR) hcov.1, bi_idPorts _⟩,
          bi_idPorts _⟩,
        ⟨bi_idPorts _, henv _ _ hxJ, bi_idPorts _⟩, bi_capPorts _ (bp_ports _), bi_idPorts _⟩
  | juxt a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | mtensor a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | apply m a =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | mcomp a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | scalar _ a =>
      simp only [nodePlus] at h
      exact henv _ _ h
  | placeCup p a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := h
      exact ⟨henv _ _ hx, bi_idPorts _, (bp_flatAddr p false : Cat.BPT ws _), bi_idPorts _⟩
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := h
      exact ⟨bi_cupPorts _ (bp_dualPorts (bp_ports _)), ⟨bi_idPorts _, henv _ _ hx, bi_idPorts _⟩,
        bi_capPorts _ (bp_ports _), bi_idPorts _⟩
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, dd, -, rfl⟩ := h
      exact ⟨henv _ _ hx, bi_idPorts _, (bp_flatAddr p true : Cat.BPT ws _), bi_idPorts _⟩
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := h
      exact ⟨⟨bi_cupPorts _ (bp_dualPorts (bp_ports _)), bi_idPorts _⟩, bi_idPorts _, henv _ _ hx⟩
  | transport p w inv =>
      simp only [nodePlus] at h
      have hW : ∀ x, Cat.wl (K.wire w) = [x] → x ∈ Cat.letters := fun x hx =>
        Cat.wl_listed (K.wire w) _ (by rw [hx]; exact List.mem_singleton_self _)
      split at h
      · split_ifs at h with hbk hinv
        · cases h
          exact ⟨⟨(bp_flatAddr p false : Cat.BPT ws _), trivial, trivial⟩,
            ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial, trivial, (bp_flatAddr p false : Cat.BPT ws _)⟩
        · cases h
          exact ⟨trivial, trivial, trivial⟩
      · rename_i N hmatch
        have hN := hW _ hmatch
        split_ifs at h with hc
        cases h
        obtain ⟨nn, hnn⟩ : ∃ nn, Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.flatW (ws.word p))) N, true)] := by
          rcases hcov.2 with ⟨M', nn, hm', -⟩ | ⟨N', nn, -, -, hN', -, -, -, -, hnn⟩
          · rw [hm'] at hmatch; simp at hmatch
          · rw [hN'] at hmatch
            simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hmatch
            subst hmatch
            exact ⟨nn, hnn⟩
        have hMt := Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
        have hMf := Cat.letters_dual _ hMt
        have hNf := Cat.letters_dual _ hN
        simp only [Bool.not_true] at hMf hNf
        exact ⟨⟨trivial, trivial, (bp_leaf hMf false : Cat.BPT ws _)⟩,
          ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩,
          (bp_leaf hNf false : Cat.BPT ws _), trivial, trivial⟩
      · cases h
  | detached t w =>
      simp only [nodePlus] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, -, rfl⟩ := h
        exact ⟨bi_occAt i 0 _ _ _ incl hincl,
          ⟨trivial, ⟨bi_occAt i 1 _ _ _ one hone, bi_treeMap i _ t 2 tm htm⟩, trivial⟩,
          ⟨trivial, bi_crossLeft _ _ _⟩, bi_occAt i _ _ _ _ two htwo, bi_idPorts _⟩
      · cases h

theorem bi_plusFrom (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
      (∀ e ∈ es, Cat.NodeCovered ws K e) → (∀ c ∈ acc, ∀ x, c = some x → Cat.BI ws x) →
        ∀ c ∈ Cat.plusFrom ws (Cat.legTag ws) K legs i acc es, ∀ x, c = some x → Cat.BI ws x
  | _, acc, [], _, hacc => hacc
  | i, acc, e :: rest, hes, hacc => by
      simp only [plusFrom]
      refine bi_plusFrom legs (i + 1) _ rest (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine bi_nodePlus K legs _ ?_ i e (hes e (List.mem_cons_self ..)) x hx
        intro j c' hc'
        rcases Nat.lt_or_ge j acc.length with hj | hj
        · rw [List.getD_eq_getElem _ _ hj] at hc'
          exact hacc _ (List.getElem_mem hj) c' hc'
        · rw [List.getD_eq_default _ _ hj] at hc'; cases hc'

end PlusCatalogue

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The bends of the expansion with markers of a covered record stand at base addresses.** -/
theorem Record.bendsIn_plusTagged (hcov : r.Covered Cat K) :
    BendsIn (Cat.BaseAddr r.program) (Record.plusTagged Cat K r).2 := by
  simp only [Record.plusTagged, Record.plusWithG]
  cases hx : (PlusCatalogue.plusFrom Cat r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD
      r.rootNode none with
  | none => trivial
  | some x =>
      simp only [Option.getD_some]
      have hall := PlusCatalogue.bi_plusFrom K (r.exprLegs K) 0 [] r.exprs hcov (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode
          (PlusCatalogue.plusFrom Cat r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).length
        with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

/-- **A bend of `D⁺` stands at a base address.** -/
theorem Record.bend_baseAddr (htr : Cat.TransColour) (hcov : r.Covered Cat K) {o : ℕ} {q : ℕ × Bool}
    (hd : (o, CExpr.cup q) ∈ leavesFrom (Record.plusD Cat K r) 0 ∨
      (o, CExpr.cap q) ∈ leavesFrom (Record.plusD Cat K r) 0) :
    Cat.BaseAddr r.program q.1 := by
  have hT : (o, CExpr.cup q) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∨
      (o, CExpr.cap q) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 := by
    rcases hd with hd | hd
    · obtain ⟨c, hc, h | ⟨⟨i, j, o', a, -, -, hdd⟩, -⟩⟩ := leaf_tagged_of_plusD htr hcov hd
      · exact Or.inl (h.1 ▸ hc)
      · rcases legD_shape (Cat := Cat) (K := K) (r := r) (i := i) (j := j) (o := o') (a := a) with h | h | h <;>
          rw [h] at hdd <;> cases hdd
    · obtain ⟨c, hc, h | ⟨⟨i, j, o', a, -, -, hdd⟩, -⟩⟩ := leaf_tagged_of_plusD htr hcov hd
      · exact Or.inr (h.1 ▸ hc)
      · rcases legD_shape (Cat := Cat) (K := K) (r := r) (i := i) (j := j) (o := o') (a := a) with h | h | h <;>
          rw [h] at hdd <;> cases hdd
  exact bendsIn_leaf _ _ 0 (Record.bendsIn_plusTagged hcov) o q hT

/-- **A bend of `D⁺` with letters on a node that is no literal letter stands at a flattened node.** -/
theorem Record.bend_lt_n0 (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (hfa : ∀ i, Cat.flatAddr r.program i < Cat.n0 r.program) {o : ℕ} {q : ℕ × Bool}
    (hd : (o, CExpr.cup q) ∈ leavesFrom (Record.plusD Cat K r) 0 ∨
      (o, CExpr.cap q) ∈ leavesFrom (Record.plusD Cat K r) 0)
    (hlit : isLitNode (Cat.plusProgram r.program) q.1 = false)
    (hne : (portWordAt (Record.tws Cat K r) q) ≠ []) : q.1 < Cat.n0 r.program := by
  rcases Record.bend_baseAddr htr hcov hd with ⟨i, hi⟩ | ⟨h0, h1⟩
  · rw [hi]; exact hfa i
  · exfalso
    rcases Cat.getD_mid r.program q.1 h0 h1 with he | ⟨c, o', he⟩
    · apply hne
      have hq : q.1 < (Cat.plusProgram r.program).length := by
        rw [Cat.length_plusProgram r.program]; nlinarith
      have hw : (Record.tws Cat K r).word q.1 = [] := by
        have hn : (Cat.plusProgram r.program)[q.1]? = some .empty := by
          rw [List.getD_eq_getElem _ _ hq] at he; rw [List.getElem?_eq_getElem hq, he]
        show (Cat.plusProgram r.program).word q.1 = []
        rw [WordProgram.word_of_getElem? _ hn]; rfl
      unfold portWordAt
      split <;> simp [hw, WordNode.dualWord]
    · unfold isLitNode at hlit
      rw [he] at hlit
      cases hlit

end SymPlGH.Paper.Section14Record
