module

public import SymPlGH.Paper.Section14RecordPlusPorts
public import SymPlGH.Paper.Section14RecordPlusEvalLayout

/-!
# The ports of the evaluation expression lie in the evaluation program (Section 14.10)

Every port of the evaluation expression of a well-typed covered record (`Record.evalWithG_portsBelow`,
`Record.evalWith_portsBelow`) is an address of the evaluation program, when the ports of the letters and of the bank
wires are addresses of the program of `D⁺`. A port below a bound is below every larger bound
(`CExpr.portsBelow_mono`), so the nodes of `D⁺` keep their ports below the evaluation program when the evaluations of
the earlier nodes have theirs there (`PlusCatalogue.portsBelowM_nodePlus`). The island core of a detached node reads
the ports of the letters, the empty word, the bank port and the words of its port lists, which are written inside the
evaluation program (`evalIsland_portsBelow`); a fixed tensor read at its outputs reads the program of `D⁺`
(`evalFixed_portsBelow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Monotonicity in the bound -/

theorem portsBelow_mono_aux {n : ℕ} {S : CouponSignature n} {m M : ℕ} (hmM : m ≤ M) :
    ∀ c : CExpr S, c.PortsBelow m → c.PortsBelow M
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .table _ _ _, hc => ⟨lt_of_lt_of_le hc.1 hmM, lt_of_lt_of_le hc.2 hmM⟩
  | .identity _, hc => lt_of_lt_of_le hc hmM
  | .cup _, hc => lt_of_lt_of_le hc hmM
  | .cap _, hc => lt_of_lt_of_le hc hmM
  | .select _, _ => trivial
  | .comp f g, hc => ⟨portsBelow_mono_aux hmM f hc.1, portsBelow_mono_aux hmM g hc.2⟩
  | .tensor f g, hc => ⟨portsBelow_mono_aux hmM f hc.1, portsBelow_mono_aux hmM g hc.2⟩

/-- **A port below a bound is below every larger bound.** -/
theorem _root_.SymPlGH.Record.Direct.CExpr.portsBelow_mono {n : ℕ} {S : CouponSignature n} {m M : ℕ}
    (hmM : m ≤ M) {c : CExpr S} (hc : c.PortsBelow m) : c.PortsBelow M :=
  portsBelow_mono_aux hmM c hc

/-! ## The nodes of `D⁺` at a larger bound -/

namespace PlusCatalogue

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The side expression keeps the ports below a bound** above the program of `D⁺`. -/
theorem portsBelowM_sideE {M : ℕ} (hM : (Cat.plusProgram ws).length ≤ M) (hcl : Cat.BankClosed)
    {D : List (ℕ × Bool)} (hD : ∀ q ∈ D, Cat.Low ws q) {ok : Bool} {wires tgtWires : List Item}
    {x : CExpr P.R.signature} (hx : x.PortsBelow M) : (Cat.sideE ws D ok wires tgtWires x).PortsBelow M := by
  unfold sideE
  split_ifs with hok
  swap
  · exact hx
  unfold sideCore
  split
  · exact CExpr.portsBelow_mono hM (pb_idPorts _ hD)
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
        refine CExpr.portsBelow_mono hM ?_
        exact ⟨⟨pb_identity (low_leaf _ hNt), pb_idPorts _ hD, pb_cup (low_leaf _ hMf)⟩,
          ⟨pb_identity (low_leaf _ hNt), pb_transF hcl D _ hD hbM, pb_identity (low_leaf _ hMt)⟩,
          pb_cap (low_leaf _ hNf), pb_idPorts _ hD, pb_identity (low_leaf _ hMt)⟩
      · exact hx
    · rename_i M' hM'
      split_ifs with hb'
      · have hb := hb'.1
        have hMl := hW _ hM'
        have hNl := (hcl [] _ (Cat.bank_trF (ws := ws) hcl (dualPorts D) M' hb)).2
        refine CExpr.portsBelow_mono hM ?_
        exact ⟨⟨pb_cupPorts _ hD, pb_identity (low_leaf _ hMl), pb_idPorts _ hD⟩,
          ⟨pb_idPorts _ hD, pb_transF hcl (dualPorts D) M' (low_dualPorts hD) hb, pb_idPorts _ hD⟩,
          pb_idPorts _ hD, pb_identity (low_leaf _ hNl), pb_capPorts _ hD⟩
      · exact hx
    · exact hx
  · exact hx

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (hleg : ∀ i j o a, Cat.PB ws (leg i j o a))
  (K : RecordKit)
include hleg

/-- **A node of `D⁺` has its ports below a bound** above the program of `D⁺` when the expressions of its environment
have theirs there. -/
theorem portsBelowM_nodePlus {M : ℕ} (hM : (Cat.plusProgram ws).length ≤ M)
    (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j c, env j = some c → c.PortsBelow M)
    (hlegs : ∀ j la, legs j = some la → ∀ it ∈ la.1 ++ la.2, it.InProgram ws) (i : ℕ) :
    ∀ (e : ENode), Cat.NodeCovered ws K e → ∀ c, Cat.nodePlus ws leg K legs env i e = some c →
      c.PortsBelow M := by
  intro e hcov c h
  have h0 : Cat.nodePlus ws leg K legs (fun _ => none) i e = some c → c.PortsBelow M := fun h' =>
    CExpr.portsBelow_mono hM (pb_nodePlus leg hleg K legs (fun _ => none) (fun _ _ hn => by cases hn) hlegs i e hcov c h')
  have mo : ∀ {d : CExpr P.R.signature}, Cat.PB ws d → d.PortsBelow M := fun hd => CExpr.portsBelow_mono hM hd
  have hl1 : ∀ {j la}, legs j = some la → ∀ it ∈ la.1, it.InProgram ws :=
    fun hj it hit => hlegs _ _ hj it (List.mem_append_left _ hit)
  have hl2 : ∀ {j la}, legs j = some la → ∀ it ∈ la.2, it.InProgram ws :=
    fun hj it hit => hlegs _ _ hj it (List.mem_append_right _ hit)
  cases e with
  | fixed t s g => exact h0 h
  | fixedMap t s g => exact h0 h
  | cup p => exact h0 h
  | ident p => exact h0 h
  | transport p w inv => exact h0 h
  | detached t w => exact h0 h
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
      exact ⟨⟨mo (pb_idPorts _ hU), mo (pb_cupPorts _ (low_dualPorts hJ1))⟩,
        ⟨⟨⟨mo (pb_idPorts _ hR1), portsBelowM_sideE hM hcov.1 (low_dualPorts hJ1) (henv _ _ hxL)⟩,
          portsBelowM_sideE hM hcov.1 (low_dualPorts hJ1) (henv _ _ hxR), mo (pb_idPorts _ hLt2)⟩,
          mo (pb_idPorts _ hJ1)⟩,
        ⟨mo (pb_idPorts _ (low_dualPorts hJ1)), henv _ _ hxJ, mo (pb_idPorts _ hJ1)⟩, mo (pb_capPorts _ hJ1),
        mo (pb_idPorts _ (fun q hq => (List.mem_append.mp hq).elim (hJ2 q) (hJ1 q)))⟩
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
      exact ⟨henv _ _ hx, mo (pb_idPorts _ h1), mo (pb_cup (low_flatAddr p hcov false)), mo (pb_idPorts _ h2)⟩
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      obtain ⟨h1, h2⟩ := low_ports_split (hl2 hla) hcc
      exact ⟨mo (pb_cupPorts _ (low_dualPorts h1)),
        ⟨mo (pb_idPorts _ (low_dualPorts h1)), henv _ _ hx, mo (pb_idPorts _ h1)⟩,
        mo (pb_capPorts _ h1), mo (pb_idPorts _ (fun q hq => (List.mem_append.mp hq).elim (h2 q) (h1 q)))⟩
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := h
      obtain ⟨h1, h2⟩ := low_ports_split (hl2 hla) hcc
      have hcc2 : ∀ it ∈ cc.2, it.InProgram ws := by
        intro it hit
        refine hl2 hla it ?_
        rw [← splitItems_append n la.2 cc.1 cc.2 hcc]; simp [hit]
      obtain ⟨_, h3⟩ := low_ports_split hcc2 hdd
      exact ⟨henv _ _ hx, mo (pb_idPorts _ h1), mo (pb_cap (low_flatAddr p hcov true)), mo (pb_idPorts _ h3)⟩
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      obtain ⟨h1, h2⟩ := low_ports_split (hl1 hla) hcc
      exact ⟨⟨mo (pb_cupPorts _ (low_dualPorts h1)), mo (pb_idPorts _ h2)⟩, mo (pb_idPorts _ (low_dualPorts h1)),
        henv _ _ hx⟩

end PlusCatalogue

/-! ## The island cores -/

/-- The written addresses lie in the written nodes, or are `0` past the end of the port lists. -/
theorem crossSeqAddress_eq_zero_or_lt (addr : ℕ → ℕ) :
    ∀ (n : ℕ) (ξs : List (List (ℕ × Bool))) (k : ℕ),
      crossSeqAddress addr n ξs k = 0 ∨ crossSeqAddress addr n ξs k < n + (crossNodesSeq addr n ξs).length
  | _, [], k => Or.inl (by cases k <;> rfl)
  | n, ξ :: ξs, 0 => Or.inr (crossSeqAddress_lt addr n (ξ :: ξs) 0 (by simp)).2
  | n, ξ :: ξs, k + 1 => by
      rcases crossSeqAddress_eq_zero_or_lt addr (n + (crossNodes addr n ξ).length) ξs k with h | h
      · left; simpa only [crossSeqAddress] using h
      · right
        simp only [crossSeqAddress, crossNodesSeq, List.length_append]
        omega

section IslandPorts

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S) {M : ℕ}
  (haV : I.aV.1 < M) (ha : I.a < M) (hem : I.empty.1 < M) (hlg : I.leg.1 < M) (hlg2 : I.leg2.1 < M)
  (hwp : ∀ k, (I.wp k).1 < M)
include haV ha hem hlg hlg2 hwp

/-- **The enlarged recursion of a tree has its ports below a bound** when the ports of the island core are. -/
theorem islandBody_portsBelow : ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e → e.PortsBelow M
  | .unit, _, _, h => by simp [islandBody] at h
  | .prod a b, k, e, h => by
      unfold islandBody at h
      cases hA : islandBody I a k with
      | none =>
          cases hB : islandBody I b (k + a.islandWords) with
          | none => rw [hA, hB] at h; simp at h
          | some eb =>
              rw [hA, hB] at h
              cases h
              exact islandBody_portsBelow b _ _ hB
      | some ea =>
          cases hB : islandBody I b (k + a.islandWords) with
          | none =>
              rw [hA, hB] at h
              cases h
              exact islandBody_portsBelow a _ _ hA
          | some eb =>
              rw [hA, hB] at h
              cases h
              exact ⟨⟨hlg, hlg2⟩, islandBody_portsBelow a _ _ hA, islandBody_portsBelow b _ _ hB⟩
  | .strip Y c, k, e, h => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨⟨hlg, hwp (k + 2)⟩, hwp k, islandBody_portsBelow c _ _ he', hwp (k + 1)⟩
  | .dec l Z, k, e, h => by
      unfold islandBody at h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨⟨haV, ⟨⟨⟨trivial, trivial, trivial, ha⟩, haV⟩, hwp k, haV, hem⟩, ha⟩, hwp (k + 1), hwp k⟩

/-- **The island core of a tree has its ports below a bound** when the ports of the island core and the port of the
bank current are. -/
theorem islandCore_portsBelow (hroot : I.root.1 < M) {pN : ℕ × Bool} (hpN : pN.1 < M) {g : GTree} {e : CExpr S}
    (h : islandCore I pN g = some e) : e.PortsBelow M := by
  unfold islandCore at h
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨⟨hpN, hroot⟩, ⟨hroot, hlg⟩, islandBody_portsBelow I haV ha hem hlg hlg2 hwp g 0 e' he'⟩

end IslandPorts

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (r : Record)

/-- The program of `D⁺` is a prefix of the evaluation program. -/
theorem length_plusProgram_le_evalProgram :
    (Cat.plusProgram r.program).length ≤ (Record.evalProgram Cat Ev K r).length := by
  obtain ⟨m, hm⟩ := evalWords_prefix Cat Ev K r.program (Cat.plusProgram r.program) r.exprs
  unfold Record.evalProgram
  rw [hm, List.length_append]
  omega

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The island core of a detached node has its ports in the evaluation program**, when the legs read the program
of `D⁺` and the ports of the letters and of the bank wires are addresses of the program of `D⁺`. -/
theorem evalIsland_portsBelow (hleg : ∀ i j o a, (leg i j o a).PortsBelow (Cat.plusProgram r.program).length)
    (hleaf : ∀ a, (Ev.leafP r.program a).1 < (Cat.plusProgram r.program).length)
    (hbank : ∀ b, (Ev.bankP r.program b).1 < (Cat.plusProgram r.program).length)
    {i : ℕ} {t : RTree} {w : ℕ} (hlt : i < r.exprs.length) (hi : r.exprs.getD i (.cup 0) = .detached t w)
    {c : CExpr P.R.signature} (h : evalIsland Cat Ev K leg r i t w = some c) :
    c.PortsBelow (Record.evalProgram Cat Ev K r).length := by
  unfold evalIsland at h
  obtain ⟨sg, hsg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨core, hcore, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨m, hm⟩ := evalProgram_at_detached Cat Ev K r hlt hi hsg
  have hN := length_plusProgram_le_evalProgram Cat Ev K r
  have hemp : Cat.emptyAddr r.program < (Cat.plusProgram r.program).length :=
    PlusCatalogue.pb_identity (Cat := Cat) (ws := r.program) PlusCatalogue.low_empty
  have hbase : evalBase Cat Ev K r i + (crossNodesSeq id (evalBase Cat Ev K r i)
      (islandPortLists (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2)).length ≤
      (Record.evalProgram Cat Ev K r).length := by
    rw [hm]
    simp only [List.length_append]
    unfold evalBase
    omega
  have haddr : ∀ k, islandAddr (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1)
      (evalBase Cat Ev K r i) sg.2.2 k < (Record.evalProgram Cat Ev K r).length := by
    intro k
    unfold islandAddr
    rcases crossSeqAddress_eq_zero_or_lt id (evalBase Cat Ev K r i)
      (islandPortLists (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2) k with h0 | h0
    · rw [h0]; omega
    · omega
  have hl : ∀ a, (Ev.leafP r.program a).1 < (Record.evalProgram Cat Ev K r).length :=
    fun a => lt_of_lt_of_le (hleaf a) hN
  refine ⟨lt_of_lt_of_le hemp hN, CExpr.portsBelow_mono hN
    (PlusCatalogue.pb_readsAt (Cat := Cat) (ws := r.program) (leg i 0) (fun o a => hleg i 0 o a) 0 _), ?_⟩
  exact islandCore_portsBelow _ (hl _) (hl _) (lt_of_lt_of_le hemp hN) (haddr 1) (haddr 2)
    (fun k => haddr (3 + k)) (haddr 0) (lt_of_lt_of_le (hbank _) hN) hcore

/-- **A fixed tensor read at its outputs has its ports in the program of `D⁺`**, when the legs read it. -/
theorem evalFixed_portsBelow (ws : WordProgram) (hleg : ∀ i j o a, (leg i j o a).PortsBelow (Cat.plusProgram ws).length)
    (i t : ℕ) (s g : List ℕ) {c : CExpr P.R.signature} (h : evalFixed Cat leg ws i t s g = some c) :
    c.PortsBelow (Cat.plusProgram ws).length := by
  unfold evalFixed at h
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨PlusCatalogue.pb_readsAt (Cat := Cat) (ws := ws) (leg i 0) (fun o a => hleg i 0 o a) 0 _, trivial, trivial⟩

/-! ## The evaluation expression -/

/-- **A property holds at the evaluations of a list of nodes** written after a prefix whose evaluations have it, when
it holds at the evaluation of every node at its index whose earlier evaluations have it. -/
theorem evalFrom_all_at (Q : CExpr P.R.signature → Prop) (legs : ℕ → Option (List Item × List Item))
    (hnode : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode) (c : CExpr P.R.signature),
      i < r.exprs.length → r.exprs.getD i (.cup 0) = e →
      (∀ j c', env j = some c' → Q c') → evalNode Cat Ev K leg r legs env i e = some c → Q c) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode), r.exprs.drop i = es →
      (∀ c ∈ acc, ∀ x, c = some x → Q x) → ∀ c ∈ evalFrom Cat Ev K leg r legs i acc es, ∀ x, c = some x → Q x
  | _, acc, [], _, hacc => hacc
  | i, acc, e :: rest, hes, hacc => by
      have hlt : i < r.exprs.length := by
        by_contra hge
        rw [List.drop_eq_nil_of_le (by omega)] at hes
        cases hes
      rw [List.drop_eq_getElem_cons hlt] at hes
      have hget : r.exprs.getD i (.cup 0) = e := by
        rw [List.getD_eq_getElem _ _ hlt]; exact (List.cons.inj hes).1
      simp only [evalFrom]
      refine evalFrom_all_at Q legs hnode (i + 1) _ rest (List.cons.inj hes).2 ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine hnode _ i e x hlt hget ?_ hx
        intro j c' hc'
        have hmem : acc.getD j none ∈ acc ∨ acc.getD j none = none := by
          rcases Nat.lt_or_ge j acc.length with hj | hj
          · left; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          · right; exact List.getD_eq_default _ _ hj
        rcases hmem with hm | hm
        · exact hacc _ hm c' hc'
        · rw [hm] at hc'; cases hc'

/-- **Every port of the evaluation expression of a well-typed covered record is an address of the evaluation
program**, for legs whose ports are addresses of the program of `D⁺`, when the ports of the letters and of the bank
wires are. -/
theorem Record.evalWithG_portsBelow
    (hleg : ∀ i j o a, (leg i j o a).PortsBelow (Cat.plusProgram r.program).length)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hleaf : ∀ a, (Ev.leafP r.program a).1 < (Cat.plusProgram r.program).length)
    (hbank : ∀ b, (Ev.bankP r.program b).1 < (Cat.plusProgram r.program).length) :
    (Record.evalWithG Cat Ev K leg r).2.PortsBelow (Record.evalWithG Cat Ev K leg r).1.length := by
  have hN := length_plusProgram_le_evalProgram Cat Ev K r
  have hnode : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode) (c : CExpr P.R.signature),
      i < r.exprs.length → r.exprs.getD i (.cup 0) = e →
      (∀ j c', env j = some c' → c'.PortsBelow (Record.evalProgram Cat Ev K r).length) →
      evalNode Cat Ev K leg r (r.exprLegs K) env i e = some c →
        c.PortsBelow (Record.evalProgram Cat Ev K r).length := by
    intro env i e c hlt hget henv h
    have hmem : e ∈ r.exprs := by
      rw [← hget, List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    have hplus : Cat.nodePlus r.program leg K (r.exprLegs K) env i e = some c →
        c.PortsBelow (Record.evalProgram Cat Ev K r).length :=
      PlusCatalogue.portsBelowM_nodePlus leg hleg K hN (r.exprLegs K) env henv
        (Record.exprLegs_inProgram K r hwt) i e (hcov e hmem) c
    cases e with
    | detached t w => exact evalIsland_portsBelow Cat Ev K r leg hleg hleaf hbank hlt hget h
    | fixed t s g => exact CExpr.portsBelow_mono hN (evalFixed_portsBelow Cat leg r.program hleg i t s g h)
    | fixedMap t s g => exact CExpr.portsBelow_mono hN (evalFixed_portsBelow Cat leg r.program hleg i t s g h)
    | _ => exact hplus h
  show ((evalFrom Cat Ev K leg r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).getD
      (.identity (Cat.emptyAddr r.program, false)) |>.PortsBelow (Record.evalProgram Cat Ev K r).length
  cases hx : (evalFrom Cat Ev K leg r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none with
  | none =>
      exact CExpr.portsBelow_mono hN (PlusCatalogue.pb_identity (Cat := Cat) (ws := r.program) PlusCatalogue.low_empty)
  | some x =>
      simp only [Option.getD_some]
      have hall := evalFrom_all_at Cat Ev K r leg _ (r.exprLegs K) hnode 0 [] r.exprs (List.drop_zero)
        (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode (evalFrom Cat Ev K leg r (r.exprLegs K) 0 [] r.exprs).length with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

/-- **Every port of the evaluation expression of `D⁺` of a well-typed covered record is an address of the evaluation
program**, when the ports of the letters and of the bank wires are addresses of the program of `D⁺`. -/
theorem Record.evalWith_portsBelow (starts : ℕ → ℕ → ℕ → Bool) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hleaf : ∀ a, (Ev.leafP r.program a).1 < (Cat.plusProgram r.program).length)
    (hbank : ∀ b, (Ev.bankP r.program b).1 < (Cat.plusProgram r.program).length) :
    (Record.evalWith Cat Ev K starts r).2.PortsBelow (Record.evalProgram Cat Ev K r).length :=
  Record.evalWithG_portsBelow Cat Ev K r _
    (fun i j o a => PlusCatalogue.pb_stdLegS _ starts i j o a) hwt hcov hleaf hbank

end SymPlGH.Paper.Section14Record
