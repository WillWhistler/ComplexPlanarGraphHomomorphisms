module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkPlusShape

/-!
# The leaves of the expansion `D⁺` of a node outside the island cores, the identities and cups at a class of ports
(Section 14.10)

As `leavesOut_nodePlus`, with the property `Lf` of the leaves asked at the identities and the cups only at the ports
of a class `Pid` containing the class `Pok`, the empty word, and the leaf ports of the bank currents and of the
letters of the wire types (`leavesOut_nodePlusP`): the expansion of `D⁺` at a covered node other than a detached tree
and a fixed tensor has its identities and cups at such ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} (ws : WordProgram)
  {island : CExpr P.R.signature → Bool} {Lf Core : CExpr P.R.signature → Prop}
  (Pok : ℕ × Bool → Prop)
  (Pid : ℕ × Bool → Prop) (hid : ∀ p, Pid p → Lf (.identity p)) (hcup : ∀ p, Pid p → Lf (.cup p))
  (hread : ∀ (Y : Word) (M : ℕ), Cat.bank M → Lf (.read (P.X.letterOf (Cat.trW Y M, false))))
  (hcapP : ∀ q, Pok q → Lf (.cap q))
  (hflip : ∀ q, Pok q → Pok (q.1, !q.2)) (hPid : ∀ q, Pok q → Pid q) (hPidE : Pid (Cat.emptyAddr ws, false))

namespace PlusCatalogue

include hid in
theorem leavesOut_idPortsP (hE : Pid (Cat.emptyAddr ws, false)) :
    ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Pid q) → LeavesOut island Lf Core (Cat.idPorts ws ps)
  | [], _ => hid _ hE
  | [_], h => hid _ (h _ (List.mem_singleton_self _))
  | _ :: q :: qs, h => LeavesOut.tensor (hid _ (h _ List.mem_cons_self))
      (leavesOut_idPortsP hE (q :: qs) (fun r hr => h r (List.mem_cons_of_mem _ hr)))

include hflip hPid in
theorem pid_dualPorts {ps : List (ℕ × Bool)} (h : ∀ q ∈ ps, Pok q) : ∀ q ∈ dualPorts ps, Pid q := by
  intro q hq
  simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  exact hPid _ (hflip q' (h q' hq'))

include hflip in
theorem pok_dualPorts {ps : List (ℕ × Bool)} (h : ∀ q ∈ ps, Pok q) : ∀ q ∈ dualPorts ps, Pok q := by
  intro q hq
  simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  exact hflip q' (h q' hq')

include hid hcup hflip hPid hPidE in
theorem leavesOut_cupPortsP : ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Pok q) →
    LeavesOut island Lf Core (Cat.cupPorts ws ps)
  | [], _ => hid _ hPidE
  | [_], h => hcup _ (hPid _ (h _ (List.mem_singleton_self _)))
  | p :: q :: qs, h => LeavesOut.comp (hcup _ (hPid _ (h _ List.mem_cons_self)))
      (LeavesOut.tensor (hid _ (hPid _ (h _ List.mem_cons_self)))
        (LeavesOut.tensor (leavesOut_cupPortsP (q :: qs) (fun r hr => h r (List.mem_cons_of_mem _ hr)))
          (hid _ (hPid _ (hflip _ (h _ List.mem_cons_self))))))

include hid hcapP hflip hPid hPidE in
theorem leavesOut_capPortsP : ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Pok q) →
    LeavesOut island Lf Core (Cat.capPorts ws ps)
  | [], _ => hid _ hPidE
  | [_], h => hcapP _ (h _ (List.mem_singleton_self _))
  | p :: q :: qs, h => LeavesOut.comp
      (LeavesOut.tensor (leavesOut_idPortsP ws Pid hid hPidE _
          (pid_dualPorts Pok Pid hflip hPid (fun r hr => h r (List.mem_cons_of_mem _ hr))))
        (LeavesOut.tensor (hcapP _ (h _ List.mem_cons_self))
          (leavesOut_idPortsP ws Pid hid hPidE _ (fun r hr => hPid _ (h r (List.mem_cons_of_mem _ hr))))))
      (leavesOut_capPortsP (q :: qs) (fun r hr => h r (List.mem_cons_of_mem _ hr)))

variable (htrB : ∀ (a : ℕ × Bool) (M : ℕ) (Y : Word), Pok a → Cat.bank M →
    Lf (.table Cat.transLabel (Cat.transAddr ws a.1 a.2 (M, false) true, false)
      (Cat.transAddr ws a.1 a.2 (Cat.trW Y M, false) false, false)))
  (hPidB : ∀ M b, Cat.bank M → Pid (Cat.leafAddr ws (M, b), false))

include hid hread htrB hPid in
theorem leavesOut_transBP (a : ℕ × Bool) (M : ℕ) (ha : Pok a) (hM : Cat.bank M) :
    LeavesOut island Lf Core (Cat.transB ws a M) :=
  LeavesOut.comp (htrB a M _ ha hM) (LeavesOut.tensor (hread _ _ hM) (hid _ (hPid _ ha)))

include hid hread htrB hPid hPidE hPidB in
theorem leavesOut_transFP (hcl : Cat.BankClosed) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), (∀ q ∈ D, Pok q) → Cat.bank M →
      LeavesOut island Lf Core (Cat.transF ws D M)
  | [], M, _, hM => hid _ (hPidB M false hM)
  | [a], M, hD, hM => leavesOut_transBP ws Pok Pid hid hread hPid htrB a M (hD a (List.mem_singleton_self _)) hM
  | a :: b :: L, M, hD, hM => LeavesOut.comp
      (LeavesOut.tensor (hid _ (hPid _ (hD a List.mem_cons_self)))
        (leavesOut_transFP hcl (b :: L) M (fun q hq => hD q (List.mem_cons_of_mem _ hq)) hM))
      (LeavesOut.tensor (leavesOut_transBP ws Pok Pid hid hread hPid htrB a _ (hD a List.mem_cons_self)
        (Cat.bank_trF (ws := ws) hcl (b :: L) M hM))
        (leavesOut_idPortsP ws Pid hid hPidE _ (fun q hq => hPid _ (hD q (List.mem_cons_of_mem _ hq)))))

variable (hcapW : ∀ (a : Letter) (x : Letter), x ∈ Cat.wl a → Lf (.cap (Cat.leafAddr ws (x.1, false), false)))
  (hPidW : ∀ (a x : Letter), x ∈ Cat.wl a → Pid (Cat.leafAddr ws x, false))

include hid hcup hread hcapP hflip hPid hPidE htrB hPidB hcapW hPidW in
theorem leavesOut_sideEP (hcl : Cat.BankClosed) (D : List (ℕ × Bool)) (hD : ∀ q ∈ D, Pok q) (ok : Bool)
    (wires tgtWires : List Item) {x : CExpr P.R.signature} (hx : LeavesOut island Lf Core x) :
    LeavesOut island Lf Core (Cat.sideE ws D ok wires tgtWires x) := by
  have hDi : ∀ q ∈ D, Pid q := fun q hq => hPid _ (hD q hq)
  unfold sideE
  split_ifs with hok
  swap
  · exact hx
  unfold sideCore
  split
  · exact leavesOut_idPortsP ws Pid hid hPidE _ hDi
  · rename_i a b
    split
    · rename_i N hN
      split_ifs with hc
      · obtain ⟨-, hbM, -, hwb⟩ := hc
        have hNw : (N, true) ∈ Cat.wl a := by rw [hN]; exact List.mem_singleton_self _
        exact LeavesOut.comp (LeavesOut.tensor (hid _ (hPidW a _ hNw))
            (LeavesOut.tensor (leavesOut_idPortsP ws Pid hid hPidE _ hDi) (hcup _ (hPidB _ false hbM))))
          (LeavesOut.comp (LeavesOut.tensor (hid _ (hPidW a _ hNw)) (LeavesOut.tensor
              (leavesOut_transFP ws Pok Pid hid hread hPid hPidE htrB hPidB hcl D _ hD hbM)
              (hid _ (hPidB _ true hbM))))
            (LeavesOut.tensor (hcapW a (N, true) hNw)
              (LeavesOut.tensor (leavesOut_idPortsP ws Pid hid hPidE _ hDi) (hid _ (hPidB _ true hbM)))))
      · exact hx
    · rename_i M hM
      split_ifs with hb'
      · have hMw : (M, false) ∈ Cat.wl a := by rw [hM]; exact List.mem_singleton_self _
        have hNw : (Cat.trF ws (dualPorts D) M, false) ∈ Cat.wl b := by rw [hb'.2]; exact List.mem_singleton_self _
        exact LeavesOut.comp (LeavesOut.tensor (leavesOut_cupPortsP ws Pok Pid hid hcup hflip hPid hPidE _ hD)
            (LeavesOut.tensor (hid _ (hPidW a _ hMw)) (leavesOut_idPortsP ws Pid hid hPidE _ hDi)))
          (LeavesOut.comp (LeavesOut.tensor (leavesOut_idPortsP ws Pid hid hPidE _ hDi)
              (LeavesOut.tensor (leavesOut_transFP ws Pok Pid hid hread hPid hPidE htrB hPidB hcl _ M
                (pok_dualPorts Pok hflip hD) hb'.1)
                (leavesOut_idPortsP ws Pid hid hPidE _ hDi)))
            (LeavesOut.tensor (leavesOut_idPortsP ws Pid hid hPidE _ hDi) (LeavesOut.tensor (hid _ (hPidW b _ hNw))
              (leavesOut_capPortsP ws Pok Pid hid hcapP hflip hPid hPidE D hD))))
      · exact hx
    · exact hx
  · exact hx

omit hcapP hflip in
theorem pok_portsP {l : List Item} (h : ∀ it ∈ l, ∀ q ∈ Cat.itemPorts ws it, Pok q) :
    ∀ q ∈ Cat.ports ws l, Pok q := by
  intro q hq
  simp only [ports, List.mem_flatMap] at hq
  obtain ⟨it, hit, hq⟩ := hq
  exact h it hit q hq

omit hcapP hflip in
theorem pok_split {L a b : List Item} {n : ℕ} (h : ∀ it ∈ L, ∀ q ∈ Cat.itemPorts ws it, Pok q)
    (hs : splitItems ws n L = some (a, b)) : (∀ q ∈ Cat.ports ws a, Pok q) ∧ ∀ q ∈ Cat.ports ws b, Pok q := by
  have he := splitItems_append (ws := ws) n L a b hs
  exact ⟨pok_portsP ws Pok (fun it hit => h it (by rw [← he]; exact List.mem_append_left _ hit)),
    pok_portsP ws Pok (fun it hit => h it (by rw [← he]; exact List.mem_append_right _ hit))⟩

theorem pok_append {l₁ l₂ : List (ℕ × Bool)} (h₁ : ∀ q ∈ l₁, Pok q) (h₂ : ∀ q ∈ l₂, Pok q) :
    ∀ q ∈ l₁ ++ l₂, Pok q := fun q hq => (List.mem_append.mp hq).elim (h₁ q) (h₂ q)

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)

include hid hcup hread hcapP hflip hPid hPidE htrB hPidB hcapW hPidW in
/-- **The expansion of `D⁺` at a covered node other than a detached tree and a fixed tensor has its leaves outside
the island cores with `Lf`**, its identities and cups at ports of the class `Pid`, when the expansions of the earlier
nodes have. -/
theorem leavesOut_nodePlusP (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j c, env j = some c → LeavesOut island Lf Core c)
    (hPitem : ∀ j l, legs j = some l → ∀ it ∈ l.1 ++ l.2, ∀ q ∈ Cat.itemPorts ws it, Pok q)
    (hPflat : ∀ p b, p < ws.length → Pok (Cat.flatAddr ws p, b)) (i : ℕ) (e : ENode) (hcov : Cat.NodeCovered ws K e)
    (hdet : ∀ t w, e ≠ .detached t w) (hfx : ∀ t s g, e ≠ .fixed t s g) (hfm : ∀ t s g, e ≠ .fixedMap t s g)
    (c : CExpr P.R.signature)
    (h : Cat.nodePlus ws leg K legs env i e = some c) : LeavesOut island Lf Core c := by
  have hI1 : ∀ {j l}, legs j = some l → ∀ it ∈ l.1, ∀ q ∈ Cat.itemPorts ws it, Pok q :=
    fun hj it hit => hPitem _ _ hj it (List.mem_append_left _ hit)
  have hI2 : ∀ {j l}, legs j = some l → ∀ it ∈ l.2, ∀ q ∈ Cat.itemPorts ws it, Pok q :=
    fun hj it hit => hPitem _ _ hj it (List.mem_append_right _ hit)
  have hid' : ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Pok q) → LeavesOut island Lf Core (Cat.idPorts ws ps) :=
    fun ps hps => leavesOut_idPortsP ws Pid hid hPidE ps (fun q hq => hPid _ (hps q hq))
  cases e with
  | fixed t s g => exact absurd rfl (hfx t s g)
  | fixedMap t s g => exact absurd rfl (hfm t s g)
  | cup p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact hcup _ (hPid _ (hPflat p false hcov))
  | ident p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact hid _ (hPid _ (hPflat p false hcov))
  | rotMap tR tL j k =>
      obtain ⟨hcl, -⟩ := hcov
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt,
        rfl⟩ := h
      have hJ := pok_split ws Pok (hI2 hlJ) hcJ
      have hR := pok_split ws Pok (hI1 hlR) hcR
      have hL := pok_split ws Pok (hI1 hlL) hc_l
      have hLt := pok_split ws Pok (hI2 hlL) hcLt
      have hQp := pok_dualPorts Pok hflip hJ.1
      have hRL : ∀ q ∈ Cat.ports ws (cR.1 ++ cL.1), Pok q := by
        intro q hq
        simp only [ports, List.flatMap_append] at hq
        exact (List.mem_append.mp hq).elim (hR.1 q) (hL.1 q)
      exact LeavesOut.comp (LeavesOut.tensor (hid' _ hRL)
          (leavesOut_cupPortsP ws Pok Pid hid hcup hflip hPid hPidE _ hQp))
        (LeavesOut.comp (LeavesOut.tensor (LeavesOut.comp
            (LeavesOut.tensor (hid' _ hR.1)
              (leavesOut_sideEP ws Pok Pid hid hcup hread hcapP hflip hPid hPidE htrB hPidB hcapW hPidW hcl _ hQp _
                _ _ (henv _ _ hxL)))
            (LeavesOut.tensor (leavesOut_sideEP ws Pok Pid hid hcup hread hcapP hflip hPid hPidE htrB hPidB hcapW
              hPidW hcl _ hQp _ _ _ (henv _ _ hxR)) (hid' _ hLt.2))) (hid' _ hJ.1))
          (LeavesOut.comp (LeavesOut.tensor (hid' _ hQp)
              (LeavesOut.tensor (henv _ _ hxJ) (hid' _ hJ.1)))
            (LeavesOut.tensor (leavesOut_capPortsP ws Pok Pid hid hcapP hflip hPid hPidE _ hJ.1)
              (hid' _ (pok_append Pok hJ.2 hJ.1)))))
  | juxt a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact LeavesOut.tensor (henv _ _ hx) (henv _ _ hy)
  | mtensor a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact LeavesOut.tensor (henv _ _ hx) (henv _ _ hy)
  | apply m a =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact LeavesOut.comp (henv _ _ hx) (henv _ _ hy)
  | mcomp a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact LeavesOut.comp (henv _ _ hx) (henv _ _ hy)
  | scalar _ a =>
      simp only [nodePlus] at h
      exact henv _ _ h
  | placeCup p a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      have hc := pok_split ws Pok (hI2 hla) hcc
      exact LeavesOut.comp (henv _ _ hx) (LeavesOut.tensor (hid' _ hc.1)
        (LeavesOut.tensor (hcup _ (hPid _ (hPflat p false hcov))) (hid' _ hc.2)))
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      have hc := pok_split ws Pok (hI2 hla) hcc
      exact LeavesOut.comp (leavesOut_cupPortsP ws Pok Pid hid hcup hflip hPid hPidE _ (pok_dualPorts Pok hflip hc.1))
        (LeavesOut.comp (LeavesOut.tensor (hid' _ (pok_dualPorts Pok hflip hc.1))
            (LeavesOut.tensor (henv _ _ hx) (hid' _ hc.1)))
          (LeavesOut.tensor (leavesOut_capPortsP ws Pok Pid hid hcapP hflip hPid hPidE _ hc.1)
            (hid' _ (pok_append Pok hc.2 hc.1))))
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := h
      have hc := pok_split ws Pok (hI2 hla) hcc
      have hd := pok_split ws Pok (fun it hit => by
        have he := splitItems_append (ws := ws) n la.2 cc.1 cc.2 hcc
        exact hI2 hla it (by rw [← he]; exact List.mem_append_right _ hit)) hdd
      exact LeavesOut.comp (henv _ _ hx) (LeavesOut.tensor (hid' _ hc.1)
        (LeavesOut.tensor (hcapP _ (hPflat p true hcov)) (hid' _ hd.2)))
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      have hc := pok_split ws Pok (hI1 hla) hcc
      exact LeavesOut.comp (LeavesOut.tensor (leavesOut_cupPortsP ws Pok Pid hid hcup hflip hPid hPidE _
          (pok_dualPorts Pok hflip hc.1)) (hid' _ hc.2))
        (LeavesOut.tensor (hid' _ (pok_dualPorts Pok hflip hc.1)) (henv _ _ hx))
  | transport p w inv =>
      have hp := hcov.1
      have hf : ∀ b, Pid (Cat.flatAddr ws p, b) := fun b => hPid _ (hPflat p b hp)
      simp only [nodePlus] at h
      split at h
      · rename_i M hM
        split at h
        · rename_i hb
          split at h
          · rename_i hinv
            cases h
            have hN : Pid (Cat.leafAddr ws (Cat.trW (WordNode.dualWord (Cat.flatW (ws.word p))) M, false), false) := by
              rcases hcov.2 with ⟨M', nn, hw, -, hV, hnn⟩ | ⟨N', nn, hi, -, hw, -⟩
              · rw [hM] at hw
                obtain rfl : M = M' := by injection hw with h1; injection h1 with h1
                simp only [hinv, ↓reduceIte] at hnn
                exact hPidW nn _ (by rw [hnn]; exact List.mem_singleton_self _)
              · rw [hM] at hw
                cases hw
            exact LeavesOut.comp (LeavesOut.tensor (hcup _ (hf false)) (LeavesOut.tensor
                (hid _ (hPidB M false hb)) (hid _ (hf false))))
              (LeavesOut.comp (LeavesOut.tensor (hid _ (hf false)) (LeavesOut.tensor
                  (LeavesOut.comp (htrB (Cat.flatAddr ws p, true) M _ (hPflat p true hp) hb)
                    (LeavesOut.tensor (hread _ _ hb) (hid _ (hf true)))) (hid _ (hf false))))
                (LeavesOut.tensor (hid _ (hf false)) (LeavesOut.tensor (hid _ hN)
                  (hcapP _ (hPflat p false hp)))))
          · cases h
            exact LeavesOut.comp (htrB (Cat.flatAddr ws p, false) M _ (hPflat p false hp) hb)
              (LeavesOut.tensor (hread _ _ hb) (hid _ (hf false)))
        · cases h
      · rename_i N hN
        split at h
        · rename_i hc
          cases h
          have hNw : (N, true) ∈ Cat.wl (K.wire w) := by rw [hN]; exact List.mem_singleton_self _
          exact LeavesOut.comp (LeavesOut.tensor (hid _ (hPidW _ _ hNw)) (LeavesOut.tensor (hid _ (hf false))
              (hcup _ (hPidB _ false hc.2.2.1))))
            (LeavesOut.comp (LeavesOut.tensor (hid _ (hPidW _ _ hNw)) (LeavesOut.tensor
                (LeavesOut.comp (by
                  have h := htrB (Cat.flatAddr ws p, false) _ (Cat.flatW (ws.word p)) (hPflat p false hp) hc.2.2.1
                  rw [hc.2.2.2] at h
                  exact h)
                  (LeavesOut.tensor (hc.2.2.2 ▸ hread _ _ hc.2.2.1) (hid _ (hf false)))) (hid _ (hPidB _ true hc.2.2.1))))
              (LeavesOut.tensor (hcapW _ (N, true) hNw)
                (LeavesOut.tensor (hid _ (hf false)) (hid _ (hPidB _ true hc.2.2.1)))))
        · cases h
      · cases h
  | detached t w => exact absurd rfl (hdet t w)

end PlusCatalogue

end SymPlGH.Paper.Section14Record
