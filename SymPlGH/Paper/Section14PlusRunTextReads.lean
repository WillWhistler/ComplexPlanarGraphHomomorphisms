module

public import SymPlGH.Paper.Section14PlusDiscTextReads

/-!
# The readers and selections of the expansion of a record read no colour (Lemma 14.36)

In the expansion `D⁺` of a record with readers at the starts of its runs (`Record.plusWith`, `Record.runStarts`), every
reader and every letter of a selection reads a letter of a wire type or a transported current of a bank
(`varGood_plusWith`): a selection stands at a target of a local tensor that carries no wire across, a reader at a start
of a run (an auxiliary leg) or after the transport of a current of a bank. At the route neither is a colour of `D⁺`
(`plusRunText_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (Q : Fin P.R.letters → Prop)

/-- **The variable leaves of an expression read letters with the property `Q`**, at its readers and its selections of
one letter. -/
def VarGood (c : CExpr P.R.signature) : Prop :=
  ∀ x ∈ plusVarLeaves c, ∀ a, (x = .read a ∨ x = .select [a]) → Q a

variable {Cat K r Q}

theorem varGood_comp {f g : CExpr P.R.signature} (hf : VarGood Q f) (hg : VarGood Q g) : VarGood Q (.comp f g) :=
  fun x hx => (List.mem_append.mp hx).elim (hf x) (hg x)

theorem varGood_tensor {f g : CExpr P.R.signature} (hf : VarGood Q f) (hg : VarGood Q g) :
    VarGood Q (.tensor f g) :=
  fun x hx => (List.mem_append.mp hx).elim (hf x) (hg x)

theorem varGood_of_count {c : CExpr P.R.signature} (h : plusVarCount c = 0) : VarGood Q c := by
  intro x hx
  rw [plusVarLeaves_eq_nil h] at hx
  cases hx

theorem varGood_occ (k : Fin P.R.signature.coupons) : VarGood Q (.occ k) := by
  intro x hx b hb
  simp only [plusVarLeaves, List.mem_singleton] at hx
  subst hx
  rcases hb with hb | hb <;> cases hb

theorem varGood_read {a : Fin P.R.letters} (h : Q a) : VarGood Q (.read a) := by
  intro x hx b hb
  simp only [plusVarLeaves, List.mem_singleton] at hx
  subst hx
  rcases hb with hb | hb <;> cases hb
  exact h

variable (hwl : ∀ a b, b ∈ Cat.wl a → Q (P.X.letterOf b))
include hwl

/-- **A leg of the expansion at a local tensor with its words reads a letter of a wire type**, when the readers stand
at auxiliary legs. -/
theorem varGood_stdLegS {starts : ℕ → ℕ → ℕ → Bool} {i j : ℕ} {u v : Word}
    (hw : Record.legWords Cat K r i j = some (u, v))
    (hS : ∀ o, starts i j o = true → Record.legAux Cat K r i j o = true) {o : ℕ} {b : Letter}
    (hb : (u ++ v)[o]? = some b) : VarGood Q (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i j o b) := by
  intro x hx a ha
  rcases mem_plusVarLeaves_stdLegS Cat hx with ⟨hs, rfl⟩ | ⟨-, hst, rfl⟩
  · rcases ha with ha | ha <;> cases ha
    unfold Record.fwdOut at hs
    rw [hw] at hs
    simp only [Bool.and_eq_true] at hs
    obtain ⟨hf, ho⟩ := hs
    simp only [fwdOutLeg, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨hlo, -⟩, -⟩ := ho
    have hbv : b ∈ v := by
      rw [List.getElem?_append_right hlo] at hb
      exact List.mem_of_getElem? hb
    obtain ⟨a', ha'⟩ := fwdNode_tgt_wl Cat K r hw hf b hbv
    exact hwl a' b ha'
  · rcases ha with ha | ha <;> cases ha
    have haux := hS o hst
    unfold Record.legAux Record.legLetter at haux
    rw [hw] at haux
    simp only [Option.bind_some, hb, Bool.not_eq_true'] at haux
    rcases legWords_letters Cat K r hw b (List.mem_of_getElem? hb) with ⟨a', ha'⟩ | ⟨s, c, rfl⟩
    · exact hwl a' b ha'
    · rw [isColour_colourLetter Cat s c] at haux
      cases haux

theorem varGood_readsAt {starts : ℕ → ℕ → ℕ → Bool} {i j : ℕ} {u v : Word}
    (hw : Record.legWords Cat K r i j = some (u, v))
    (hS : ∀ o, starts i j o = true → Record.legAux Cat K r i j o = true) :
    ∀ (w : Word) (offset : ℕ), (∀ m a, w[m]? = some a → (u ++ v)[offset + m]? = some a) →
      VarGood Q (Cat.readsAt r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i j) offset w)
  | [], offset, _ => varGood_of_count rfl
  | a :: rest, offset, h => by
      refine varGood_tensor (varGood_stdLegS hwl hw hS (by simpa using h 0 a rfl)) ?_
      exact varGood_readsAt hw hS rest (offset + 1) fun m b hb => by
        have := h (m + 1) b (by simpa using hb)
        rwa [show offset + (m + 1) = offset + 1 + m by omega] at this

theorem varGood_occAt {starts : ℕ → ℕ → ℕ → Bool} {i j : ℕ} {u v : Word}
    (hw : Record.legWords Cat K r i j = some (u, v))
    (hS : ∀ o, starts i j o = true → Record.legAux Cat K r i j o = true)
    {k : Option (Fin P.R.signature.coupons)} {x : CExpr P.R.signature}
    (h : Cat.occAt r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) i j k u v = some x) :
    VarGood Q x := by
  unfold PlusCatalogue.occAt at h
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
  refine varGood_comp (varGood_readsAt hwl hw hS u 0 fun m a h => ?_)
    (varGood_comp (varGood_occ _) (varGood_readsAt hwl hw hS v u.length fun m a h => ?_))
  · rw [Nat.zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  · rw [List.getElem?_append_right (by omega), show u.length + m - u.length = m by omega]; exact h

end Generic

/-! ## The detached trees and the nodes -/

section Nodes

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {Q : Fin P.R.letters → Prop}
  (hwl : ∀ a b, b ∈ Cat.wl a → Q (P.X.letterOf b))
  (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Q (P.X.letterOf (Cat.trW Y M, false)))

set_option quotPrecheck false
set_option hygiene false

/-- The legs of the expansion with readers at the starts of the runs. -/
local notation "𝐋" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

theorem runStarts_aux (i j o : ℕ) (h : Record.runStarts Cat K r i j o = true) :
    Record.legAux Cat K r i j o = true := by
  simp only [Record.runStarts, Bool.and_eq_true] at h
  exact h.2

include hwl

theorem varGood_readoutMap {i : ℕ} {s : Bool} {k j : ℕ}
    (hw : Record.legWords Cat K r i j = some ([Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k))) :
    ∀ (d p : ℕ) {e : CExpr P.R.signature}, Cat.readoutMap r.program 𝐋 i s k d p j = some e → VarGood Q e
  | 0, p, e, h => varGood_occAt hwl hw (runStarts_aux i j) h
  | d + 1, p, e, h => by
      simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, inner, hin, rfl⟩ := h
      refine varGood_comp (varGood_of_count rfl) (varGood_comp (varGood_tensor ?_ (varGood_of_count rfl))
        (varGood_tensor (varGood_of_count rfl) (varGood_tensor (varGood_readoutMap hw d xz.2 hin)
          (varGood_of_count rfl))))
      exact varGood_of_count (plusVarCount_crossRight Cat r.program s false _)

variable (Lw : List (ℕ × Word × Word))

mutual
theorem varGood_treeMap {i : ℕ} {s : Bool} (hLw : ∀ e ∈ Lw, Record.legWords Cat K r i e.1 = some e.2) :
    ∀ (t : RTree) (j : ℕ) {e : CExpr P.R.signature} {j' : ℕ}, Cat.treeMap r.program 𝐋 i s t j = some (e, j') →
      (RTree.localWords Cat s t j).1 ⊆ Lw → VarGood Q e
  | .equality cs, j, e, j', h, hL => by
      rw [PlusCatalogue.treeMap] at h
      rw [RTree.localWords] at hL
      exact varGood_forestMap hLw cs j h hL
  | .crossing _ p inv c, j, e, j', h, hL => by
      rw [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hc, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      rw [RTree.localWords] at hL
      refine varGood_comp (varGood_of_count rfl) (varGood_comp (varGood_tensor ?_ (varGood_of_count rfl))
        (varGood_tensor (varGood_of_count rfl) (varGood_tensor (varGood_treeMap hLw c j hc hL)
          (varGood_of_count rfl))))
      exact varGood_of_count (plusVarCount_crossRight Cat r.program s false _)
  | .readout _ k p d, j, e, j', h, hL => by
      rw [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e₀, he₀, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      simp only [RTree.localWords] at hL
      exact varGood_readoutMap hwl (hLw _ (hL List.mem_cons_self)) d p he₀
  | .corner _, j, e, j', h, _ => by
      rw [PlusCatalogue.treeMap] at h
      exact absurd h (by simp)

theorem varGood_forestMap {i : ℕ} {s : Bool} (hLw : ∀ e ∈ Lw, Record.legWords Cat K r i e.1 = some e.2) :
    ∀ (cs : RForest) (j : ℕ) {e : CExpr P.R.signature} {j' : ℕ},
      Cat.forestMap r.program 𝐋 i s cs j = some (e, j') →
      (RForest.localWords Cat s cs j).1 ⊆ Lw → VarGood Q e
  | .nil, j, e, j', h, _ => by
      rw [PlusCatalogue.forestMap] at h
      exact absurd h (by simp)
  | .cons t .nil, j, e, j', h, hL => by
      rw [PlusCatalogue.forestMap] at h
      rw [RForest.localWords] at hL
      exact varGood_treeMap hLw t j h hL
  | .cons t (.cons t' rest), j, e, j', h, hL => by
      rw [PlusCatalogue.forestMap] at h
      all_goals first | (intro hh; cases hh; done) | skip
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      rw [RForest.localWords] at hL
      have h1 : (RTree.localWords Cat s t (j + 1)).1 ⊆ Lw := fun e he =>
        hL (List.mem_cons_of_mem _ (List.mem_append_left _ he))
      have hsnd := treeMap_snd_eq_localWords Cat r.program 𝐋 i s t (j + 1) tj.1 tj.2 htj
      have h2 : (RForest.localWords Cat s (.cons t' rest) tj.2).1 ⊆ Lw := fun e he =>
        hL (List.mem_cons_of_mem _ (List.mem_append_right _ (by rw [← hsnd]; exact he)))
      exact varGood_comp (varGood_occAt hwl (hLw _ (hL List.mem_cons_self)) (runStarts_aux i j) hdup)
        (varGood_tensor (varGood_forestMap hLw (.cons t' rest) tj.2 hrj h2)
          (varGood_treeMap hLw t (j + 1) htj h1))
end

omit hwl in
include hbank in
theorem varGood_transB (a : ℕ × Bool) {M : ℕ} (hM : Cat.bank M) : VarGood Q (Cat.transB r.program a M) :=
  varGood_comp (varGood_of_count rfl) (varGood_tensor (varGood_read (hbank _ _ hM)) (varGood_of_count rfl))

omit hwl in
include hbank in
theorem varGood_transF (hcl : Cat.BankClosed) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), Cat.bank M → VarGood Q (Cat.transF r.program D M)
  | [], _, _ => varGood_of_count rfl
  | [a], M, hM => varGood_transB hbank a hM
  | a :: b :: L, M, hM => varGood_comp (varGood_tensor (varGood_of_count rfl) (varGood_transF hcl (b :: L) M hM))
      (varGood_tensor (varGood_transB hbank a (Cat.bank_trF (ws := r.program) hcl (b :: L) M hM))
        (varGood_of_count (plusVarCount_idPorts Cat r.program _)))

omit hwl in
include hbank in
theorem varGood_sideE (hcl : Cat.BankClosed) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item)
    {x : CExpr P.R.signature} (hx : VarGood Q x) : VarGood Q (Cat.sideE r.program D ok wires tgtWires x) := by
  have hid : ∀ ps, VarGood Q (Cat.idPorts r.program ps) := fun ps => varGood_of_count (plusVarCount_idPorts Cat _ ps)
  have hcu : ∀ ps, VarGood Q (Cat.cupPorts r.program ps) := fun ps => varGood_of_count (plusVarCount_cupPorts Cat _ ps)
  have hca : ∀ ps, VarGood Q (Cat.capPorts r.program ps) := fun ps => varGood_of_count (plusVarCount_capPorts Cat _ ps)
  have h0 : ∀ y : CExpr P.R.signature, plusVarCount y = 0 → VarGood Q y := fun y h => varGood_of_count h
  unfold PlusCatalogue.sideE
  split_ifs
  · unfold PlusCatalogue.sideCore
    split
    · exact hid _
    · split
      · split_ifs with hc
        · exact varGood_comp (varGood_tensor (h0 _ rfl) (varGood_tensor (hid _) (h0 _ rfl)))
            (varGood_comp (varGood_tensor (h0 _ rfl) (varGood_tensor (varGood_transF hbank hcl _ _ hc.2.1)
              (h0 _ rfl))) (varGood_tensor (h0 _ rfl) (varGood_tensor (hid _) (h0 _ rfl))))
        · exact hx
      · split_ifs with hc
        · exact varGood_comp (varGood_tensor (hcu _) (varGood_tensor (h0 _ rfl) (hid _)))
            (varGood_comp (varGood_tensor (hid _) (varGood_tensor (varGood_transF hbank hcl _ _ hc.1) (hid _)))
              (varGood_tensor (hid _) (varGood_tensor (h0 _ rfl) (hca _))))
        · exact hx
      · exact hx
    · exact hx
  · exact hx

include hbank in
set_option maxHeartbeats 4000000 in
/-- **The expansion of a node reads letters of the wire types and transported currents of banks** at its readers and
selections, when those of the earlier nodes do. -/
theorem varGood_nodePlus (hcl : Cat.BankClosed) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j x, env j = some x → VarGood Q x) {i : ℕ} {e : ENode} (hget : r.exprs.getD i (.cup 0) = e)
    {x : CExpr P.R.signature} (h : Cat.nodePlus r.program 𝐋 K (r.exprLegs K) env i e = some x) : VarGood Q x := by
  have hid : ∀ ps, VarGood Q (Cat.idPorts r.program ps) := fun ps => varGood_of_count (plusVarCount_idPorts Cat _ ps)
  have hcu : ∀ ps, VarGood Q (Cat.cupPorts r.program ps) := fun ps => varGood_of_count (plusVarCount_cupPorts Cat _ ps)
  have hca : ∀ ps, VarGood Q (Cat.capPorts r.program ps) := fun ps => varGood_of_count (plusVarCount_capPorts Cat _ ps)
  have h0 : ∀ y : CExpr P.R.signature, plusVarCount y = 0 → VarGood Q y := fun y h => varGood_of_count h
  cases e with
  | fixed t s g =>
      have h' := h
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt,
        Option.map_eq_some_iff] at h'
      obtain ⟨k, hk, -⟩ := h'
      exact varGood_occAt hwl (legWords_fixed Cat K r (Or.inl hget) hk) (runStarts_aux i 0) h
  | fixedMap t s g =>
      have h' := h
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt,
        Option.map_eq_some_iff] at h'
      obtain ⟨k, hk, -⟩ := h'
      exact varGood_occAt hwl (legWords_fixed Cat K r (Or.inr hget) hk) (runStarts_aux i 0) h
  | cup p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at h
      subst h; exact h0 _ rfl
  | ident p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at h
      subst h; exact h0 _ rfl
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, -, lL, -, lJ, -, cJ, -, cR, -, cL, -, cLt, -, cRt, -, rfl⟩ := h
      exact varGood_comp (varGood_tensor (hid _) (hcu _))
        (varGood_comp (varGood_tensor (varGood_comp (varGood_tensor (hid _)
            (varGood_sideE hbank hcl _ _ _ _ (henv _ _ hxL)))
          (varGood_tensor (varGood_sideE hbank hcl _ _ _ _ (henv _ _ hxR)) (hid _))) (hid _))
          (varGood_comp (varGood_tensor (hid _) (varGood_tensor (henv _ _ hxJ) (hid _)))
            (varGood_tensor (hca _) (hid _))))
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      exact varGood_tensor (henv _ _ h₁) (henv _ _ h₂)
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      exact varGood_tensor (henv _ _ h₁) (henv _ _ h₂)
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, rfl⟩ := h
      exact varGood_comp (henv _ _ h₁) (varGood_tensor (hid _) (varGood_tensor (h0 _ rfl) (hid _)))
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, rfl⟩ := h
      exact varGood_comp (hcu _) (varGood_comp (varGood_tensor (hid _) (varGood_tensor (henv _ _ h₁) (hid _)))
        (varGood_tensor (hca _) (hid _)))
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, d, -, rfl⟩ := h
      exact varGood_comp (henv _ _ h₁) (varGood_tensor (hid _) (varGood_tensor (h0 _ rfl) (hid _)))
  | apply m a =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      exact varGood_comp (henv _ _ h₁) (henv _ _ h₂)
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      exact varGood_comp (henv _ _ h₁) (henv _ _ h₂)
  | scalar c a =>
      simp only [PlusCatalogue.nodePlus] at h
      exact henv a x h
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, rfl⟩ := h
      exact varGood_comp (varGood_tensor (hcu _) (hid _)) (varGood_tensor (hid _) (henv _ _ h₁))
  | transport p w inv =>
      simp only [PlusCatalogue.nodePlus] at h
      split at h
      · rename_i M hM
        split_ifs at h with hb hinv
        · cases h
          exact varGood_comp (varGood_tensor (h0 _ rfl) (varGood_tensor (h0 _ rfl) (h0 _ rfl)))
            (varGood_comp (varGood_tensor (h0 _ rfl) (varGood_tensor (varGood_comp (h0 _ rfl)
                (varGood_tensor (varGood_read (hbank _ _ hb)) (h0 _ rfl))) (h0 _ rfl)))
              (varGood_tensor (h0 _ rfl) (varGood_tensor (h0 _ rfl) (h0 _ rfl))))
        · cases h
          exact varGood_comp (h0 _ rfl) (varGood_tensor (varGood_read (hbank _ _ hb)) (h0 _ rfl))
      · rename_i N hN
        split_ifs at h with hc
        cases h
        have hQ : Q (P.X.letterOf (N, false)) := by
          have := hbank (Cat.flatW (r.program.word p)) _ hc.2.2.1
          rwa [hc.2.2.2] at this
        exact varGood_comp (varGood_tensor (h0 _ rfl) (varGood_tensor (h0 _ rfl) (h0 _ rfl)))
          (varGood_comp (varGood_tensor (h0 _ rfl) (varGood_tensor (varGood_comp (h0 _ rfl)
              (varGood_tensor (varGood_read hQ) (h0 _ rfl))) (h0 _ rfl)))
            (varGood_tensor (h0 _ rfl) (varGood_tensor (h0 _ rfl) (h0 _ rfl))))
      · cases h
  | detached t w =>
      simp only [PlusCatalogue.nodePlus] at h
      split at h
      · rename_i m hm
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, -, rfl⟩ := h
        obtain ⟨hle, hb, -⟩ := localWords_spec (Cat := Cat) (Cat.side m) t 2
        have hw0 : Record.legWords Cat K r i 0 =
            some (Cat.wl m, [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]) := by
          unfold Record.legWords; rw [hget]; simp only [hm]; rfl
        have hw1 : Record.legWords Cat K r i 1 = some ([], [Cat.colourLetter (Cat.side m) false]) := by
          unfold Record.legWords; rw [hget]; simp only [hm]; rfl
        have hsnd := treeMap_snd_eq_localWords Cat r.program 𝐋 i (Cat.side m) t 2 tm.1 tm.2 htm
        have hw2 : Record.legWords Cat K r i tm.2 =
            some ([Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false], []) := by
          rw [hsnd]
          unfold Record.legWords
          rw [hget]
          simp only [hm]
          have h0' : (RTree.localWords Cat (Cat.side m) t 2).2 ≠ 0 := by omega
          have h1' : (RTree.localWords Cat (Cat.side m) t 2).2 ≠ 1 := by omega
          simp only [h0', h1', ite_false, ite_true]
        have htree := varGood_treeMap hwl (RTree.localWords Cat (Cat.side m) t 2).1
          (fun x hx => legWords_of_mem_localWords Cat K r hget hm hx) t 2 htm (fun _ h => h)
        exact varGood_comp (varGood_occAt hwl hw0 (runStarts_aux i 0) hincl)
          (varGood_comp (varGood_tensor (h0 _ rfl) (varGood_tensor (varGood_comp
              (varGood_occAt hwl hw1 (runStarts_aux i 1) hone) htree) (h0 _ rfl)))
            (varGood_comp (varGood_tensor (h0 _ rfl) (varGood_of_count (plusVarCount_crossLeft Cat _ _ _ _)))
              (varGood_tensor (varGood_occAt hwl hw2 (runStarts_aux i tm.2) htwo) (hid _))))
      · cases h

include hbank in
theorem varGood_plusFrom (hcl : Cat.BankClosed) :
    ∀ (rest : List ENode) (i : ℕ) (acc : List (Option (CExpr P.R.signature))), r.exprs.drop i = rest →
      (∀ j x, acc.getD j none = some x → VarGood Q x) →
      ∀ j x, (Cat.plusFrom r.program 𝐋 K (r.exprLegs K) i acc rest).getD j none = some x →
        VarGood Q x
  | [], _, _, _, h => h
  | e :: rest, i, acc, hd, h => by
      rw [PlusCatalogue.plusFrom]
      have he : r.exprs.getD i (.cup 0) = e := by
        have := congrArg (fun l => l[0]?) hd
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
        rw [List.getD_eq_getElem?_getD, this]; rfl
      refine varGood_plusFrom hcl rest (i + 1) _ (by rw [← List.drop_drop, hd]; rfl) fun j x hx => ?_
      rcases Nat.lt_or_ge j acc.length with hj | hj
      · rw [List.getD_append _ _ _ _ hj] at hx
        exact h j x hx
      · rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self] at hx
          exact varGood_nodePlus hwl hbank hcl _ h he hx
        · rw [List.getD_eq_default _ _ (by simp; omega)] at hx
          cases hx

include hbank in
/-- **The readers and selections of the expansion of a record read letters of the wire types and transported currents
of banks**, with readers at the starts of its runs. -/
theorem varGood_plusWith (hcl : Cat.BankClosed) : VarGood Q (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 := by
  show VarGood Q (((Cat.plusFrom r.program 𝐋 K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).getD _)
  cases hx : (Cat.plusFrom r.program 𝐋 K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none with
  | none => exact varGood_of_count rfl
  | some x => exact varGood_plusFrom hwl hbank hcl r.exprs 0 [] rfl (fun j x h => by simp at h) _ x hx

end Nodes

/-! ## At the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X

/-- **The readers and the selections of the expansion of a record read no colour of `D⁺`** (Lemma 14.36): at every
record, with readers at the starts of its runs. -/
theorem plusRunText_reads (r : Record) :
    (∀ o a, (o, CExpr.read a) ∈ leavesFrom (runText X Cp r) 0 → plusSm X 𝐑 𝐞𝐱 a = false) ∧
      (∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (runText X Cp r) 0 → ∀ a ∈ ls, plusSm X 𝐑 𝐞𝐱 a = false) := by
  have hall : VarGood (P := plusDataAt X 𝐑 𝐞𝐱) (fun a => plusSm X 𝐑 𝐞𝐱 a = false) (runText X Cp r) :=
    varGood_plusWith (P := plusDataAt X 𝐑 𝐞𝐱)
      (Cat := (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X))))
      (K := recordKit X Cp.tagPeriod) (r := r) (Q := fun a => plusSm X 𝐑 𝐞𝐱 a = false)
      (fun a b hb => plusSm_old X 𝐑 𝐞𝐱 (plusCatalogue_wiresOld X (routeBlocks X) (routeBanks X) a b hb))
      (fun Y M hM => plusSm_bank X 𝐑 𝐞𝐱 (trW_bank X Y hM)) (plusCatalogue_bankClosed X (routeBlocks X) (routeBanks X))
  exact ⟨fun o a h => hall _ (read_mem_plusVarLeaves _ 0 o a h) a (Or.inl rfl),
    fun o ls h a ha => hall _ (select_mem_plusVarLeaves _ 0 o ls h a ha) a (Or.inr rfl)⟩

/-- **Every current of a bank is a letter of a wire type**: the letter of the bank wire type of the current, in the
orientation that spells it undualled. -/
theorem bank_mem_wl {M : ℕ} (hM : M ∈ (routeLetters X).bankLetterList) :
    ∃ a', ((M, false) : Letter) ∈ (plusCatalogue X (routeBlocks X) (routeBanks X)).wl a' := by
  obtain ⟨b, hmem, hspec⟩ := exists_bankWire X hM
  obtain ⟨s, hs⟩ : ∃ s, b ∈ (routeBanks X).banks s := by
    rcases List.mem_append.mp hmem with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  refine ⟨(b, true), ?_⟩
  show ((M, false) : Letter) ∈ flatLetter (routeBlocks X).wl (b, true)
  have hb := (routeBanks X).bankWord s _ hs
  simp only [flatLetter, ↓reduceIte]
  rw [hb, hspec]
  simp [WordNode.dualWord]

/-- **Every transported current of a bank is a letter of a wire type.** -/
theorem trW_mem_wl (Y : Word) {M : ℕ} (hM : M ∈ (routeLetters X).bankLetterList) :
    ∃ a', ((trW (routeTr (routeKeyData X (routeTyping X))) Y M, false) : Letter) ∈
      (plusCatalogue X (routeBlocks X) (routeBanks X)).wl a' :=
  bank_mem_wl (trW_bank X Y hM)

/-- **A transport keeps the strand of a current of a bank** (the strand laws of the letter transports): the current of
a bank of the strand `s` transported through a word is a current of a bank of the strand `s`. -/
theorem trW_strandBank {s : Bool} {M : ℕ}
    (hM : M ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    ∀ Y : Word, trW (routeTr (routeKeyData X (routeTyping X))) Y M ∈
      EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s
  | [] => hM
  | y :: Y => by
      obtain ⟨A, hA⟩ := trW_strandBank hM Y
      have hname : trW (routeTr (routeKeyData X (routeTyping X))) Y M ∈ (routeKeyData X (routeTyping X)).names := by
        rw [← hA]
        exact routeNames_old X (routeTyping X) _ ((routeLetters X).bankKey_mem s A)
      show routeTr (routeKeyData X (routeTyping X)) y (trW (routeTr (routeKeyData X (routeTyping X))) Y M) ∈ _
      generalize trW (routeTr (routeKeyData X (routeTyping X))) Y M = N at hname hA ⊢
      unfold routeTr
      rw [canonName_of_mem hname]
      exact (routeLetters X).strandLaws_closed.2.2.2 s _ _ ⟨A, hA⟩

/-- **Every current of a bank of the strand `s` is the current of a bank wire type of the side `s`.** -/
theorem exists_bankWire_side {s : Bool} (A : TableBank DL DR s) :
    ∃ b ∈ (routeBanks X).banks s, (routeExtraction X).vacLetter ((routeBanks X).vacOf b) =
      (routeLetters X).bankN s A := by
  set ω := EvenTableInputs.labelNumber
    (.vacuum s A : TableLabel (TableBank DL DR) (NormalState D period)
      (SymPlGH.Decision.Even.Exist.SeedCat D period)) with hωd
  have hω : ω ∈ (routeTable X (routeTyping X)).vacua s :=
    (routeTableInputs X).vacuum_mem_vacua (route_fd X) (routeTyping X) s A
  refine ⟨bankBlock s ω, List.mem_map_of_mem hω, ?_⟩
  show (routeExtraction X).vacLetter (bankBlock s ω / 4 / 2) = _
  rw [(bankBlock_digits s ω).2.1, routeExtraction_vacLetter X s A]

/-- **Every transported current of a bank of the strand `s` is the current of a bank wire type of the side `s`**: the
intermediate currents of a transport past the ports of a side of a map of a rotated form stay on the side. -/
theorem trW_bankWire_side {s : Bool} (A : TableBank DL DR s) (Y : Word) :
    ∃ b ∈ (routeBanks X).banks s, (routeExtraction X).vacLetter ((routeBanks X).vacOf b) =
      trW (routeTr (routeKeyData X (routeTyping X))) Y ((routeLetters X).bankN s A) := by
  obtain ⟨B, hB⟩ := trW_strandBank (X := X) (s := s) ⟨A, rfl⟩ Y
  obtain ⟨b, hb, hv⟩ := exists_bankWire_side (X := X) B
  exact ⟨b, hb, hv.trans hB⟩

/-- **The vacuum current of a bank wire of the side `s` is a current of a bank of the strand `s`.** -/
theorem bankWire_strandBank {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) :
    ∃ A : TableBank DL DR s,
      (routeExtraction X).vacLetter ((routeBanks X).vacOf b) = (routeLetters X).bankN s A := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) (routeTyping X)
  obtain ⟨A, hA⟩ := (routeTableInputs X).mem_vacua fit s _ ((routeBanks X).bankVac s b hb)
  exact ⟨A, by rw [hA, routeExtraction_vacLetter X s A]⟩

/-- **The seams of a side exist at every transported current** (the seams of the maps of rotated forms): for a bank
wire `b` of the side `s`, spelled as the dual of its current `M`, and every word `Y`, the transported current
`trW Y M` is spelled dual by a wire `(b', false)` of a bank wire `b'` of the side `s`, with the inclusion into the
colour wires of the side and its adjoint in the catalogue (a wire of a seam). -/
theorem seamWire_trW {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (Y : Word) :
    ∃ c : Letter, (plusCatalogue X (routeBlocks X) (routeBanks X)).wl c =
        [(trW (routeTr (routeKeyData X (routeTyping X))) Y
          ((routeExtraction X).vacLetter ((routeBanks X).vacOf b)), true)] ∧
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).inclusion s c).isSome ∧
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).inclusionAdj s c).isSome := by
  obtain ⟨A, hA⟩ := bankWire_strandBank (X := X) hb
  obtain ⟨b', hb', hv⟩ := trW_bankWire_side (X := X) A Y
  refine ⟨(b', false), ?_, plusCatalogue_inclusion_isSome X (routeBlocks X) (routeBanks X) s hb',
    plusCatalogue_inclusionAdj_isSome X (routeBlocks X) (routeBanks X) s hb'⟩
  show flatLetter (routeBlocks X).wl (b', false) = _
  simp only [flatLetter, Bool.false_eq_true, ↓reduceIte]
  rw [(routeBanks X).bankWord s b' hb', hv, hA]

/-- **The seams of a side exist at every transported current**, from a wire of the catalogue spelled `[(M, true)]`
with the adjoint of its inclusion into the colour wires of the side `s`. -/
theorem seamWire_trW_of_wl {s : Bool} {w : Letter} {M : ℕ}
    (hw : (plusCatalogue X (routeBlocks X) (routeBanks X)).wl w = [(M, true)])
    (hadj : ((plusCatalogue X (routeBlocks X) (routeBanks X)).inclusionAdj s w).isSome) (Y : Word) :
    ∃ c : Letter, (plusCatalogue X (routeBlocks X) (routeBanks X)).wl c =
        [(trW (routeTr (routeKeyData X (routeTyping X))) Y M, true)] ∧
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).inclusion s c).isSome ∧
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).inclusionAdj s c).isSome := by
  have hb := plusCatalogue_inclusionAdj_bank X (routeBlocks X) (routeBanks X) hadj
  have hwl : flatLetter (routeBlocks X).wl w = [(M, true)] := hw
  have hword := (routeBanks X).bankWord s w.1 hb
  obtain ⟨w1, w2⟩ := w
  cases w2 with
  | false =>
      simp only [flatLetter, Bool.false_eq_true, ↓reduceIte] at hwl
      rw [hword] at hwl
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hwl
      rw [← hwl]
      exact seamWire_trW (X := X) hb Y
  | true =>
      simp only [flatLetter, ↓reduceIte] at hwl
      rw [hword] at hwl
      simp [WordNode.dualWord] at hwl

end Route

end SymPlGH.Paper.Section14Record
