module

public import SymPlGH.Paper.Section14RecordPlusPorts

/-!
# The cups and caps of the expansion lie below the duals (Section 14.10; proof of Lemma 14.23)

As `Record.plusWithG_portsBelow`, every port of the expansion `D⁺` of a well-typed covered record is an address of
the program of the expansion; moreover the port of every cup and every cap stands below the duals
(`Record.plusWithG_cupsLow`, `Record.plusWith_cupsLow`): a flattened node of the record's program, the empty node or
the leaf of a letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

section Cups

variable {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n}

/-- **Every port of an expression stands at a node below `m`, the ports of its cups and caps below `mc`.** -/
def CupsBelow (mc m : ℕ) : CExpr S → Prop
  | .table _ s t => s.1 < m ∧ t.1 < m
  | .identity w => w.1 < m
  | .cup w => w.1 < mc
  | .cap w => w.1 < mc
  | .comp f g => CupsBelow mc m f ∧ CupsBelow mc m g
  | .tensor f g => CupsBelow mc m f ∧ CupsBelow mc m g
  | _ => True

end Cups

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

namespace PlusCatalogue

/-- The expression has its ports in the program of the expansion, those of its cups and caps below the duals. -/
abbrev PBC (Cat : PlusCatalogue P) (ws : WordProgram) (c : CExpr P.R.signature) : Prop :=
  CupsBelow (Cat.n1 ws) (Cat.plusProgram ws).length c

theorem pbc_identity {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PBC ws (.identity p) := lt_len_of_low h
theorem pbc_cup {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PBC ws (.cup p) := h
theorem pbc_cap {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PBC ws (.cap p) := h
theorem pbc_occ (k : Fin P.R.signature.coupons) : Cat.PBC ws (.occ k) := trivial
theorem pbc_read (a : Fin P.R.letters) : Cat.PBC ws (.read a) := trivial

theorem pbc_idPorts : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.Low ws p) → Cat.PBC ws (Cat.idPorts ws ps)
  | [], _ => pbc_identity low_empty
  | [p], h => pbc_identity (h p (List.mem_singleton_self _))
  | p :: q :: qs, h => ⟨pbc_identity (h p (List.mem_cons_self ..)),
      pbc_idPorts (q :: qs) (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))⟩

theorem pbc_cupPorts : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.Low ws p) → Cat.PBC ws (Cat.cupPorts ws ps)
  | [], _ => pbc_identity low_empty
  | [p], h => pbc_cup (h p (List.mem_singleton_self _))
  | p :: q :: qs, h => ⟨pbc_cup (h p (List.mem_cons_self ..)), pbc_identity (h p (List.mem_cons_self ..)),
      pbc_cupPorts (q :: qs) (fun p' hp' => h p' (List.mem_cons_of_mem _ hp')),
      pbc_identity (p := (p.1, !p.2)) (h p (List.mem_cons_self ..))⟩

theorem pbc_capPorts : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.Low ws p) → Cat.PBC ws (Cat.capPorts ws ps)
  | [], _ => pbc_identity low_empty
  | [p], h => pbc_cap (h p (List.mem_singleton_self _))
  | p :: q :: qs, h =>
      have hq : ∀ p' ∈ q :: qs, Cat.Low ws p' := fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
      ⟨⟨pbc_idPorts _ (low_dualPorts hq), pbc_cap (h p (List.mem_cons_self ..)), pbc_idPorts _ hq⟩,
        pbc_capPorts (q :: qs) hq⟩

theorem pbc_crossP (s c : Bool) {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PBC ws (Cat.crossProgram ws s c p) := by
  have hl := Cat.le_length_plusProgram ws
  have h' : p.1 < Cat.n1 ws := h
  refine ⟨?_, ?_⟩ <;>
  · simp only [catAddr, colourIndex]
    cases p.2 <;> cases s <;> cases c <;> simp <;> omega

theorem pbc_crossPinv (s c : Bool) {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PBC ws (Cat.crossPinv ws s c p) :=
  ⟨⟨pbc_cup h, pbc_identity (low_colourPort s c), pbc_identity h⟩,
    ⟨pbc_identity h, pbc_crossP s c (p := (p.1, !p.2)) h, pbc_identity h⟩,
    pbc_identity h, pbc_identity (low_colourPort s c), pbc_cap h⟩

theorem pbc_crossLeft1 (s c : Bool) {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PBC ws (Cat.crossLeft1 ws s c p) :=
  pbc_crossP s c h

theorem pbc_crossRight1 (s c : Bool) {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PBC ws (Cat.crossRight1 ws s c p) :=
  pbc_crossPinv s c h

theorem pbc_crossLeftRev (s c : Bool) :
    ∀ qs : List (ℕ × Bool), (∀ q ∈ qs, Cat.Low ws q) → Cat.PBC ws (Cat.crossLeftRev ws s c qs)
  | [], _ => pbc_identity (low_colourPort s c)
  | q :: rest, h =>
      have hr : ∀ q' ∈ rest, Cat.Low ws q' := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      ⟨⟨pbc_idPorts _ (fun q' hq' => hr q' (List.mem_reverse.mp hq')), pbc_crossLeft1 s c (h q (List.mem_cons_self ..))⟩,
        pbc_crossLeftRev s c rest hr, pbc_identity (h q (List.mem_cons_self ..))⟩

theorem pbc_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) (h : ∀ q ∈ ps, Cat.Low ws q) :
    Cat.PBC ws (Cat.crossLeft ws s c ps) :=
  pbc_crossLeftRev s c _ (fun q hq => h q (List.mem_reverse.mp hq))

theorem pbc_crossRight (s c : Bool) :
    ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Cat.Low ws q) → Cat.PBC ws (Cat.crossRight ws s c ps)
  | [], _ => pbc_identity (low_colourPort s c)
  | p :: ps, h =>
      have hr : ∀ q' ∈ ps, Cat.Low ws q' := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      ⟨⟨pbc_crossRight1 s c (h p (List.mem_cons_self ..)), pbc_idPorts _ hr⟩, pbc_identity (h p (List.mem_cons_self ..)),
        pbc_crossRight s c ps hr⟩

theorem pbc_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, Cat.PBC ws (lg o a)) :
    ∀ (offset : ℕ) (w : Word), Cat.PBC ws (Cat.readsAt ws lg offset w)
  | _, [] => pbc_identity low_empty
  | offset, a :: rest => ⟨hlg offset a, pbc_readsAt lg hlg (offset + 1) rest⟩

theorem pbc_stdLeg (starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) : Cat.PBC ws (Cat.stdLeg ws starts i j o a) := by
  unfold stdLeg
  split
  · exact pbc_read _
  · show Cat.leafAddr ws a < (Cat.plusProgram ws).length
    have h1 := low_leaf_le (Cat := Cat) (ws := ws) a
    have h2 : 1 ≤ Cat.n1 ws := by simp only [n1]; omega
    have := Cat.le_length_plusProgram ws; omega

theorem pbc_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    Cat.PBC ws (Cat.stdLegS ws sel starts i j o a) := by
  unfold stdLegS
  split
  · trivial
  · exact pbc_stdLeg starts i j o a

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (hleg : ∀ i j o a, Cat.PBC ws (leg i j o a))
include hleg

theorem pbc_occSelAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occSelAt ws leg i j k u v = some c → Cat.PBC ws c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact ⟨pbc_readsAt _ (hleg i j) _ _, pbc_occ _, pbc_readsAt _ (hleg i j) _ _⟩

theorem pbc_occAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occAt ws leg i j k u v = some c → Cat.PBC ws c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact ⟨pbc_readsAt _ (hleg i j) _ _, pbc_occ _, pbc_readsAt _ (hleg i j) _ _⟩

theorem pbc_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ), Cat.ReadoutCovered ws s k d p → ∀ c, Cat.readoutMap ws leg i s k d p j = some c → Cat.PBC ws c
  | 0, _, j, _, c, h => pbc_occSelAt leg hleg i j _ _ _ c h
  | d + 1, p, j, hc, c, h => by
      obtain ⟨x, z, hxz, hx, _, hz⟩ := hc
      simp only [readoutMap, hxz, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨inner, hin, rfl⟩ := h
      have lx := low_flatAddr (Cat := Cat) x hx false
      have lxd := low_flatAddr (Cat := Cat) x hx true
      exact ⟨⟨pbc_identity (low_colourPort s false), pbc_cup lxd⟩,
        ⟨pbc_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact lxd), pbc_identity lx⟩,
        pbc_identity lxd, pbc_readoutMap i s k d z j hz inner hin, pbc_identity lx⟩

mutual
theorem pbc_treeMap (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ), Cat.TreeCovered ws s t →
      ∀ c : CExpr P.R.signature × ℕ, Cat.treeMap ws leg i s t j = some c → Cat.PBC ws c.1
  | .equality cs, j, hc, c, h => by
      simp only [treeMap] at h
      exact pbc_forestMap i s cs j (by simpa [TreeCovered] using hc) c h
  | .crossing _ p inv ch, j, hc, c, h => by
      simp only [TreeCovered] at hc
      obtain ⟨hp, hch⟩ := hc
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      have hg := pbc_treeMap i s ch j hch cj hcj
      have ly := low_flatAddr (Cat := Cat) p hp false
      have lyd := low_flatAddr (Cat := Cat) p hp true
      cases inv
      · exact ⟨⟨pbc_identity (low_colourPort s false), pbc_cup lyd⟩,
          ⟨pbc_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact lyd), pbc_identity ly⟩,
          pbc_identity lyd, hg, pbc_identity ly⟩
      · exact ⟨⟨pbc_identity (low_colourPort s false), pbc_cup ly⟩,
          ⟨pbc_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact ly), pbc_identity lyd⟩,
          pbc_identity ly, hg, pbc_identity lyd⟩
  | .readout _ k p d, j, hc, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      simp only [TreeCovered] at hc
      exact pbc_readoutMap leg hleg i s k d p j hc.2 e he
  | .corner _, j, hc, c, h => by simp [TreeCovered] at hc

theorem pbc_forestMap (i : ℕ) (s : Bool) :
    ∀ (f : RForest) (j : ℕ), Cat.ForestCovered ws s f →
      ∀ c : CExpr P.R.signature × ℕ, Cat.forestMap ws leg i s f j = some c → Cat.PBC ws c.1
  | .nil, j, hc, c, h => by simp [ForestCovered] at hc
  | .cons t .nil, j, hc, c, h => by
      simp only [forestMap] at h
      exact pbc_treeMap i s t j (by simpa [ForestCovered] using hc) c h
  | .cons t (.cons t' rest), j, hc, c, h => by
      simp only [ForestCovered] at hc
      obtain ⟨_, ht, hr⟩ := hc
      simp only [forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      exact ⟨pbc_occAt leg hleg i j _ _ _ dup hdup, pbc_forestMap i s (.cons t' rest) tj.2 hr rj hrj,
        pbc_treeMap i s t (j + 1) ht tj htj⟩
end

omit hleg in
theorem pbc_transB {a : ℕ × Bool} (ha : Cat.Low ws a) {M : ℕ} (hM : (M, false) ∈ Cat.letters)
    (hN : (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false) ∈ Cat.letters) : Cat.PBC ws (Cat.transB ws a M) :=
  ⟨⟨transAddr_lt ha _ hM _, transAddr_lt ha _ hN _⟩, pbc_read _, pbc_identity ha⟩

omit hleg in
theorem pbc_transF (hcl : Cat.BankClosed) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), (∀ q ∈ D, Cat.Low ws q) → Cat.bank M → Cat.PBC ws (Cat.transF ws D M)
  | [], M, _, hM => pbc_identity (low_leaf _ (hcl [] M hM).2)
  | [a], M, hD, hM => pbc_transB (hD a List.mem_cons_self) (hcl [] M hM).2
      ((hcl [] _ (hcl _ M hM).1).2)
  | a :: b :: L, M, hD, hM =>
      ⟨⟨pbc_identity (hD a List.mem_cons_self),
          pbc_transF hcl (b :: L) M (fun q hq => hD q (List.mem_cons_of_mem _ hq)) hM⟩,
        ⟨pbc_transB (hD a List.mem_cons_self) (hcl [] _ (Cat.bank_trF (ws := ws) hcl (b :: L) M hM)).2
            (hcl [] _ (hcl _ _ (Cat.bank_trF (ws := ws) hcl (b :: L) M hM)).1).2,
          pbc_idPorts _ (fun q hq => hD q (List.mem_cons_of_mem _ hq))⟩⟩

omit hleg in
theorem pbc_sideE (hcl : Cat.BankClosed) {D : List (ℕ × Bool)} (hD : ∀ q ∈ D, Cat.Low ws q) {ok : Bool} {wires : List Item}
    {tgtWires : List Item} {x : CExpr P.R.signature} (hx : Cat.PBC ws x) : Cat.PBC ws (Cat.sideE ws D ok wires tgtWires x) := by
  unfold sideE
  split_ifs with hok
  swap
  · exact hx
  unfold sideCore
  split
  · exact pbc_idPorts _ hD
  · rename_i a b
    have hW : ∀ y, Cat.wl a = [y] → y ∈ Cat.letters := fun y hy =>
      Cat.wl_listed a _ (by rw [hy]; exact List.mem_singleton_self _)
    split
    · rename_i N hN
      split_ifs with hc
      · obtain ⟨-, hbM, hrt, -⟩ := hc
        have hNt := hW _ hN
        have hMf := (hcl [] _ hbM).2
        have hMt : (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true) ∈ Cat.letters :=
          by simpa using Cat.letters_dual _ hMf
        have hNf : (N, false) ∈ Cat.letters := by simpa using Cat.letters_dual _ hNt
        exact ⟨⟨pbc_identity (low_leaf _ hNt), pbc_idPorts _ hD, pbc_cup (low_leaf _ hMf)⟩,
          ⟨pbc_identity (low_leaf _ hNt), pbc_transF hcl D _ hD hbM, pbc_identity (low_leaf _ hMt)⟩,
          pbc_cap (low_leaf _ hNf), pbc_idPorts _ hD, pbc_identity (low_leaf _ hMt)⟩
      · exact hx
    · rename_i M hM
      split_ifs with hb'
      · have hb := hb'.1
        have hMl := hW _ hM
        have hNl := (hcl [] _ (Cat.bank_trF (ws := ws) hcl (dualPorts D) M hb)).2
        exact ⟨⟨pbc_cupPorts _ hD, pbc_identity (low_leaf _ hMl), pbc_idPorts _ hD⟩,
          ⟨pbc_idPorts _ hD, pbc_transF hcl (dualPorts D) M (low_dualPorts hD) hb, pbc_idPorts _ hD⟩,
          pbc_idPorts _ hD, pbc_identity (low_leaf _ hNl), pbc_capPorts _ hD⟩
      · exact hx
    · exact hx
  · exact hx

variable (K : RecordKit)

theorem pbc_nodePlus (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j c, env j = some c → Cat.PBC ws c)
    (hlegs : ∀ j la, legs j = some la → ∀ it ∈ la.1 ++ la.2, it.InProgram ws) (i : ℕ) :
    ∀ (e : ENode), Cat.NodeCovered ws K e → ∀ c, Cat.nodePlus ws leg K legs env i e = some c → Cat.PBC ws c := by
  intro e hcov c h
  have hl1 : ∀ {j la}, legs j = some la → ∀ it ∈ la.1, it.InProgram ws :=
    fun hj it hit => hlegs _ _ hj it (List.mem_append_left _ hit)
  have hl2 : ∀ {j la}, legs j = some la → ∀ it ∈ la.2, it.InProgram ws :=
    fun hj it hit => hlegs _ _ hj it (List.mem_append_right _ hit)
  cases e with
  | fixed t s g => exact pbc_occSelAt leg hleg i 0 _ _ _ c h
  | fixedMap t s g => exact pbc_occSelAt leg hleg i 0 _ _ _ c h
  | cup p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact pbc_cup (low_flatAddr p hcov false)
  | ident p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact pbc_identity (low_flatAddr p hcov false)
  | rotMap tR tL j k =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt, rfl⟩ := h
      obtain ⟨hJ1, hJ2⟩ := low_ports_split (hl2 hlJ) hcJ
      obtain ⟨hR1, _⟩ := low_ports_split (hl1 hlR) hcR
      obtain ⟨hL1, _⟩ := low_ports_split (hl1 hlL) hc_l
      obtain ⟨_, hLt2⟩ := low_ports_split (hl2 hlL) hcLt
      have hU : ∀ q ∈ Cat.ports ws (cR.1 ++ cL.1), Cat.Low ws q := by
        intro q hq
        simp only [ports, List.flatMap_append, List.mem_append] at hq
        rcases hq with hq | hq
        · exact hR1 q hq
        · exact hL1 q hq
      exact ⟨⟨pbc_idPorts _ hU, pbc_cupPorts _ (low_dualPorts hJ1)⟩,
        ⟨⟨⟨pbc_idPorts _ hR1, pbc_sideE hcov.1 (low_dualPorts hJ1) (henv _ _ hxL)⟩,
          pbc_sideE hcov.1 (low_dualPorts hJ1) (henv _ _ hxR), pbc_idPorts _ hLt2⟩, pbc_idPorts _ hJ1⟩,
        ⟨pbc_idPorts _ (low_dualPorts hJ1), henv _ _ hxJ, pbc_idPorts _ hJ1⟩, pbc_capPorts _ hJ1,
        pbc_idPorts _ (fun q hq => (List.mem_append.mp hq).elim (hJ2 q) (hJ1 q))⟩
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
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      obtain ⟨h1, h2⟩ := low_ports_split (hl2 hla) hcc
      exact ⟨henv _ _ hx, pbc_idPorts _ h1, pbc_cup (low_flatAddr p hcov false), pbc_idPorts _ h2⟩
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      obtain ⟨h1, h2⟩ := low_ports_split (hl2 hla) hcc
      exact ⟨pbc_cupPorts _ (low_dualPorts h1), ⟨pbc_idPorts _ (low_dualPorts h1), henv _ _ hx, pbc_idPorts _ h1⟩,
        pbc_capPorts _ h1, pbc_idPorts _ (fun q hq => (List.mem_append.mp hq).elim (h2 q) (h1 q))⟩
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := h
      obtain ⟨h1, h2⟩ := low_ports_split (hl2 hla) hcc
      have hcc2 : ∀ it ∈ cc.2, it.InProgram ws := by
        intro it hit
        refine hl2 hla it ?_
        rw [← splitItems_append n la.2 cc.1 cc.2 hcc]; simp [hit]
      obtain ⟨_, h3⟩ := low_ports_split hcc2 hdd
      exact ⟨henv _ _ hx, pbc_idPorts _ h1, pbc_cap (low_flatAddr p hcov true), pbc_idPorts _ h3⟩
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      obtain ⟨h1, h2⟩ := low_ports_split (hl1 hla) hcc
      exact ⟨⟨pbc_cupPorts _ (low_dualPorts h1), pbc_idPorts _ h2⟩, pbc_idPorts _ (low_dualPorts h1), henv _ _ hx⟩
  | transport p w inv =>
      have hp : p < ws.length := hcov.1
      have hX : ∀ q ∈ Cat.ports ws [Item.node p false], Cat.Low ws q :=
        low_ports _ (by simp only [List.mem_singleton]; rintro it rfl; exact hp)
      simp only [nodePlus] at h
      have hfp := low_flatAddr (Cat := Cat) p hp false
      have hfp1 : Cat.flatAddr ws p < Cat.n1 ws := hfp
      have hlen := Cat.le_length_plusProgram ws
      have tlt : ∀ b (a : Letter), a ∈ Cat.letters → ∀ after,
          Cat.transAddr ws (Cat.flatAddr ws p) b a after < (Cat.plusProgram ws).length := by
        intro b a ha after
        have hidx : Cat.letters.idxOf a < Cat.letters.length := List.idxOf_lt_length_iff.mpr ha
        have hle : 4 * Cat.letters.length * (Cat.flatAddr ws p + 1) ≤ 4 * Cat.letters.length * Cat.n1 ws :=
          Nat.mul_le_mul_left _ hfp1
        have hlen' : 18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws ≤ (Cat.plusProgram ws).length := by
          rw [plusProgram_eq0, List.length_append, Cat.length_plusProgram0 ws]
          simp [List.length_flatMap, Cat.length_transNodes]; nlinarith
        simp only [transAddr]
        cases b <;> cases after <;> simp <;> nlinarith
      have hW : ∀ x, Cat.wl (K.wire w) = [x] → x ∈ Cat.letters := fun x hx =>
        Cat.wl_listed (K.wire w) _ (by rw [hx]; simp)
      split at h
      · rename_i M hmatch
        have hM := hW _ hmatch
        split_ifs at h with hbk hinv
        · cases h
          obtain ⟨nn, hnn⟩ : ∃ nn, Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.flatW (ws.word p))) M, false)] := by
            rcases hcov.2 with ⟨M', nn, hm', -, -, hnn⟩ | ⟨N, nn, -, -, hN, -⟩
            · rw [hm'] at hmatch
              simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hmatch
              subst hmatch
              exact ⟨nn, by rw [hnn]; simp [hinv]⟩
            · rw [hN] at hmatch; simp at hmatch
          have hNl := Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
          exact ⟨⟨pbc_cup (low_flatAddr p hp false), pbc_identity (low_leaf _ hM), pbc_identity hfp⟩,
            ⟨pbc_identity hfp, ⟨⟨tlt _ _ hM _, tlt _ _ hNl _⟩, pbc_read _, pbc_identity (low_flatAddr p hp true)⟩,
              pbc_identity hfp⟩, pbc_identity hfp, pbc_identity (low_leaf _ hNl), pbc_cap hfp⟩
        · cases h
          obtain ⟨nn, hnn⟩ : ∃ nn, Cat.wl nn = [(Cat.trW (Cat.flatW (ws.word p)) M, false)] := by
            rcases hcov.2 with ⟨M', nn, hm', -, -, hnn⟩ | ⟨N, nn, -, -, hN, -⟩
            · rw [hm'] at hmatch
              simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hmatch
              subst hmatch
              exact ⟨nn, by rw [hnn]; simp [hinv]⟩
            · rw [hN] at hmatch; simp at hmatch
          have hNl := Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
          exact ⟨⟨tlt _ _ hM _, tlt _ _ hNl _⟩, pbc_read _, pbc_identity hfp⟩
      · rename_i N hmatch
        have hN := hW _ hmatch
        split_ifs at h with hc
        · cases h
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
          exact ⟨⟨pbc_identity (low_leaf _ hN), pbc_identity hfp, pbc_cup (low_leaf _ hMf)⟩,
            ⟨pbc_identity (low_leaf _ hN), ⟨⟨tlt _ _ hMf _, tlt _ _ hNf _⟩, pbc_read _, pbc_identity hfp⟩,
              pbc_identity (low_leaf _ hMt)⟩, pbc_cap (low_leaf _ hNf), pbc_identity hfp, pbc_identity (low_leaf _ hMt)⟩
      · cases h
  | detached t w =>
      obtain ⟨m, hm, _, _, _, htc⟩ := hcov
      simp only [nodePlus] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, hl, rfl⟩ := h
        rename_i m' hm'
        have hmm : m' = m := by rw [hm] at hm'; exact (List.singleton_inj.mp hm').symm
        subst hmm
        have hY := low_ports (Cat := Cat) (dualItems l) (by
          intro it hit
          simp only [dualItems, List.mem_map, List.mem_reverse] at hit
          obtain ⟨it', h1, rfl⟩ := hit
          have := items_inProgram _ t htc l hl it' h1
          cases it' <;> simpa [Item.dual, Item.InProgram] using this)
        exact ⟨pbc_occAt leg hleg i 0 _ _ _ incl hincl,
          ⟨pbc_identity (low_colourPort _ _), ⟨pbc_occAt leg hleg i 1 _ _ _ one hone,
            pbc_treeMap leg hleg i _ t 2 htc tm htm⟩, pbc_identity (low_colourPort _ _)⟩,
          ⟨pbc_identity (low_colourPort _ _), pbc_crossLeft _ _ _ hY⟩, pbc_occAt leg hleg i _ _ _ _ two htwo,
          pbc_idPorts _ hY⟩
      · cases h

theorem pbc_plusFrom (legs : ℕ → Option (List Item × List Item))
    (hlegs : ∀ j la, legs j = some la → ∀ it ∈ la.1 ++ la.2, it.InProgram ws) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
      (∀ e ∈ es, Cat.NodeCovered ws K e) → (∀ c ∈ acc, ∀ x, c = some x → Cat.PBC ws x) →
        ∀ c ∈ Cat.plusFrom ws leg K legs i acc es, ∀ x, c = some x → Cat.PBC ws x
  | _, acc, [], _, hacc => hacc
  | i, acc, e :: rest, hes, hacc => by
      simp only [plusFrom]
      refine pbc_plusFrom legs hlegs (i + 1) _ rest (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine pbc_nodePlus leg hleg K legs _ ?_ hlegs i e (hes e (List.mem_cons_self ..)) x hx
        intro j c' hc'
        rcases Nat.lt_or_ge j acc.length with hj | hj
        · rw [List.getD_eq_getElem _ _ hj] at hc'
          exact hacc _ (List.getElem_mem hj) c' hc'
        · rw [List.getD_eq_default _ _ hj] at hc'; cases hc'

end PlusCatalogue

/-- **Every port of the expansion of a well-typed covered record is an address of the program of the expansion**,
for legs whose ports are. -/
theorem Record.plusWithG_cupsLow (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (hleg : ∀ i j o a, Cat.PBC r.program (leg i j o a))
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) :
    CupsBelow (Cat.n1 r.program) (Record.plusWithG Cat leg K r).1.length (Record.plusWithG Cat leg K r).2 := by
  simp only [Record.plusWithG]
  cases hx : (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none with
  | none => exact PlusCatalogue.pbc_identity PlusCatalogue.low_empty
  | some x =>
      simp only [Option.getD_some]
      have hall := PlusCatalogue.pbc_plusFrom leg hleg K (r.exprLegs K) (Record.exprLegs_inProgram K r hwt) 0 []
        r.exprs hcov (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).length
        with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

/-- **Every port of the expansion with readers at the starts of the runs is an address of its program.** -/
theorem Record.plusWith_cupsLow (Cat : PlusCatalogue P) (starts : ℕ → ℕ → ℕ → Bool) (K : RecordKit) (r : Record)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) :
    CupsBelow (Cat.n1 r.program) (Record.plusWith Cat starts K r).1.length (Record.plusWith Cat starts K r).2 :=
  Record.plusWithG_cupsLow Cat K r _ (fun i j o a => PlusCatalogue.pbc_stdLegS _ starts i j o a) hwt hcov

end SymPlGH.Paper.Section14Record
