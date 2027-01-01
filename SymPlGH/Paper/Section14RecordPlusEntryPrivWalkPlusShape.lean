module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkEvalShape
public import SymPlGH.Paper.Section14RecordPlusCovered
public import SymPlGH.Paper.Section14RecordPlusPorts

/-!
# The leaves of the expansion `D⁺` of a node outside the island cores (Section 14.10)

The expansion of `D⁺` at a node other than a detached tree and a fixed tensor (`nodePlus`) writes, besides the
expansions of the earlier nodes, identities, cups, readers, caps of ports and transports of bank currents past ports.
When a property `Lf` of the leaves holds at the identities, the cups and the readers, at the caps of the ports of a
class `Pok` (closed under duality, holding at the ports of the items of the legs and at the ports of the nodes of the
program) and of the leaves of the letters of the wire types, and at the transport tables of bank currents past ports
of the class, the expansion of a covered node has its leaves outside the island cores with `Lf`, when the expansions
of the earlier nodes have (`leavesOut_nodePlus`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} (ws : WordProgram)
  {island : CExpr P.R.signature → Bool} {Lf Core : CExpr P.R.signature → Prop}
  (Pok : ℕ × Bool → Prop)
  (hid : ∀ p, Lf (.identity p)) (hcup : ∀ p, Lf (.cup p)) (hread : ∀ a, Lf (.read a))
  (hcapP : ∀ q, Pok q → Lf (.cap q))
  (hflip : ∀ q, Pok q → Pok (q.1, !q.2))

namespace PlusCatalogue

include hid in
theorem leavesOut_idPorts : ∀ ps : List (ℕ × Bool), LeavesOut island Lf Core (Cat.idPorts ws ps)
  | [] => hid _
  | [_] => hid _
  | _ :: _ :: _ => LeavesOut.tensor (hid _) (leavesOut_idPorts _)

include hid hcup in
theorem leavesOut_cupPorts : ∀ ps : List (ℕ × Bool), LeavesOut island Lf Core (Cat.cupPorts ws ps)
  | [] => hid _
  | [_] => hcup _
  | _ :: q :: qs => LeavesOut.comp (hcup _)
      (LeavesOut.tensor (hid _) (LeavesOut.tensor (leavesOut_cupPorts (q :: qs)) (hid _)))

include hid hcapP hflip in
theorem leavesOut_capPorts : ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Pok q) →
    LeavesOut island Lf Core (Cat.capPorts ws ps)
  | [], _ => hid _
  | [_], h => hcapP _ (h _ (List.mem_singleton_self _))
  | p :: q :: qs, h => LeavesOut.comp
      (LeavesOut.tensor (leavesOut_idPorts ws hid _)
        (LeavesOut.tensor (hcapP _ (h _ List.mem_cons_self)) (leavesOut_idPorts ws hid _)))
      (leavesOut_capPorts (q :: qs) (fun r hr => h r (List.mem_cons_of_mem _ hr)))

variable (htrB : ∀ (a : ℕ × Bool) (M : ℕ) (N : Letter), Pok a → Cat.bank M →
    Lf (.table Cat.transLabel (Cat.transAddr ws a.1 a.2 (M, false) true, false)
      (Cat.transAddr ws a.1 a.2 N false, false)))

include hid hread htrB in
theorem leavesOut_transB (a : ℕ × Bool) (M : ℕ) (ha : Pok a) (hM : Cat.bank M) :
    LeavesOut island Lf Core (Cat.transB ws a M) :=
  LeavesOut.comp (htrB a M _ ha hM) (LeavesOut.tensor (hread _) (hid _))

include hid hread htrB in
theorem leavesOut_transF (hcl : Cat.BankClosed) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), (∀ q ∈ D, Pok q) → Cat.bank M →
      LeavesOut island Lf Core (Cat.transF ws D M)
  | [], _, _, _ => hid _
  | [a], M, hD, hM => leavesOut_transB ws Pok hid hread htrB a M (hD a (List.mem_singleton_self _)) hM
  | a :: b :: L, M, hD, hM => LeavesOut.comp
      (LeavesOut.tensor (hid _) (leavesOut_transF hcl (b :: L) M (fun q hq => hD q (List.mem_cons_of_mem _ hq)) hM))
      (LeavesOut.tensor (leavesOut_transB ws Pok hid hread htrB a _ (hD a List.mem_cons_self)
        (Cat.bank_trF (ws := ws) hcl (b :: L) M hM)) (leavesOut_idPorts ws hid _))

variable (hcapW : ∀ (a : Letter) (x : Letter), x ∈ Cat.wl a → Lf (.cap (Cat.leafAddr ws (x.1, false), false)))

include hid hcup hread hcapP hflip htrB hcapW in
theorem leavesOut_sideE (hcl : Cat.BankClosed) (D : List (ℕ × Bool)) (hD : ∀ q ∈ D, Pok q) (ok : Bool)
    (wires tgtWires : List Item) {x : CExpr P.R.signature} (hx : LeavesOut island Lf Core x) :
    LeavesOut island Lf Core (Cat.sideE ws D ok wires tgtWires x) := by
  unfold sideE
  split_ifs with hok
  swap
  · exact hx
  unfold sideCore
  split
  · exact leavesOut_idPorts ws hid _
  · rename_i a b
    split
    · rename_i N hN
      split_ifs with hc
      · obtain ⟨-, hbM, -, -⟩ := hc
        exact LeavesOut.comp (LeavesOut.tensor (hid _) (LeavesOut.tensor (leavesOut_idPorts ws hid _) (hcup _)))
          (LeavesOut.comp (LeavesOut.tensor (hid _) (LeavesOut.tensor
              (leavesOut_transF ws Pok hid hread htrB hcl D _ hD hbM) (hid _)))
            (LeavesOut.tensor (hcapW a (N, true) (by rw [hN]; exact List.mem_singleton_self _))
              (LeavesOut.tensor (leavesOut_idPorts ws hid _) (hid _))))
      · exact hx
    · rename_i M hM
      split_ifs with hb'
      · have hD' : ∀ q ∈ dualPorts D, Pok q := by
          intro q hq
          simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
          obtain ⟨q', hq', rfl⟩ := hq
          exact hflip q' (hD q' hq')
        exact LeavesOut.comp (LeavesOut.tensor (leavesOut_cupPorts ws hid hcup _)
            (LeavesOut.tensor (hid _) (leavesOut_idPorts ws hid _)))
          (LeavesOut.comp (LeavesOut.tensor (leavesOut_idPorts ws hid _)
              (LeavesOut.tensor (leavesOut_transF ws Pok hid hread htrB hcl _ M hD' hb'.1)
                (leavesOut_idPorts ws hid _)))
            (LeavesOut.tensor (leavesOut_idPorts ws hid _) (LeavesOut.tensor (hid _)
              (leavesOut_capPorts ws Pok hid hcapP hflip D hD))))
      · exact hx
    · exact hx
  · exact hx

omit hcapP hflip in
theorem pok_ports {l : List Item} (h : ∀ it ∈ l, ∀ q ∈ Cat.itemPorts ws it, Pok q) :
    ∀ q ∈ Cat.ports ws l, Pok q := by
  intro q hq
  simp only [ports, List.mem_flatMap] at hq
  obtain ⟨it, hit, hq⟩ := hq
  exact h it hit q hq

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)

include hid hcup hread hcapP hflip htrB hcapW in
/-- **The expansion of `D⁺` at a covered node other than a detached tree and a fixed tensor has its leaves outside
the island cores with `Lf`**, when the expansions of the earlier nodes have. -/
theorem leavesOut_nodePlus (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j c, env j = some c → LeavesOut island Lf Core c)
    (hPitem : ∀ j l, legs j = some l → ∀ it ∈ l.1 ++ l.2, ∀ q ∈ Cat.itemPorts ws it, Pok q)
    (hPflat : ∀ p b, p < ws.length → Pok (Cat.flatAddr ws p, b)) (i : ℕ) (e : ENode) (hcov : Cat.NodeCovered ws K e)
    (hdet : ∀ t w, e ≠ .detached t w) (hfx : ∀ t s g, e ≠ .fixed t s g) (hfm : ∀ t s g, e ≠ .fixedMap t s g)
    (c : CExpr P.R.signature)
    (h : Cat.nodePlus ws leg K legs env i e = some c) : LeavesOut island Lf Core c := by
  have hP2 : ∀ {j l}, legs j = some l → ∀ {n a b}, splitItems ws n l.2 = some (a, b) → ∀ q ∈ Cat.ports ws a, Pok q :=
    fun hj n a b hs => pok_ports ws Pok (fun it hit q hq => hPitem _ _ hj it
      (List.mem_append_right _ (by rw [← splitItems_append n _ a b hs]; exact List.mem_append_left _ hit)) q hq)
  cases e with
  | fixed t s g => exact absurd rfl (hfx t s g)
  | fixedMap t s g => exact absurd rfl (hfm t s g)
  | cup p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact hcup _
  | ident p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact hid _
  | rotMap tR tL j k =>
      obtain ⟨hcl, -⟩ := hcov
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, _, lL, _, lJ, hlJ, cJ, hcJ, cR, _, cL, _, cLt, _, cRt, _, rfl⟩ := h
      have hPp := hP2 hlJ hcJ
      have hQp : ∀ q ∈ dualPorts (Cat.ports ws cJ.1), Pok q := by
        intro q hq
        simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
        obtain ⟨q', hq', rfl⟩ := hq
        exact hflip q' (hPp q' hq')
      exact LeavesOut.comp (LeavesOut.tensor (leavesOut_idPorts ws hid _) (leavesOut_cupPorts ws hid hcup _))
        (LeavesOut.comp (LeavesOut.tensor (LeavesOut.comp
            (LeavesOut.tensor (leavesOut_idPorts ws hid _)
              (leavesOut_sideE ws Pok hid hcup hread hcapP hflip htrB hcapW hcl _ hQp _ _ _ (henv _ _ hxL)))
            (LeavesOut.tensor (leavesOut_sideE ws Pok hid hcup hread hcapP hflip htrB hcapW hcl _ hQp _ _ _
              (henv _ _ hxR)) (leavesOut_idPorts ws hid _))) (leavesOut_idPorts ws hid _))
          (LeavesOut.comp (LeavesOut.tensor (leavesOut_idPorts ws hid _)
              (LeavesOut.tensor (henv _ _ hxJ) (leavesOut_idPorts ws hid _)))
            (LeavesOut.tensor (leavesOut_capPorts ws Pok hid hcapP hflip _ hPp) (leavesOut_idPorts ws hid _))))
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
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      exact LeavesOut.comp (henv _ _ hx) (LeavesOut.tensor (leavesOut_idPorts ws hid _)
        (LeavesOut.tensor (hcup _) (leavesOut_idPorts ws hid _)))
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      exact LeavesOut.comp (leavesOut_cupPorts ws hid hcup _)
        (LeavesOut.comp (LeavesOut.tensor (leavesOut_idPorts ws hid _)
            (LeavesOut.tensor (henv _ _ hx) (leavesOut_idPorts ws hid _)))
          (LeavesOut.tensor (leavesOut_capPorts ws Pok hid hcapP hflip _ (hP2 hla hcc)) (leavesOut_idPorts ws hid _)))
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, dd, _, rfl⟩ := h
      exact LeavesOut.comp (henv _ _ hx) (LeavesOut.tensor (leavesOut_idPorts ws hid _)
        (LeavesOut.tensor (hcapP _ (hPflat p true hcov)) (leavesOut_idPorts ws hid _)))
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      exact LeavesOut.comp (LeavesOut.tensor (leavesOut_cupPorts ws hid hcup _) (leavesOut_idPorts ws hid _))
        (LeavesOut.tensor (leavesOut_idPorts ws hid _) (henv _ _ hx))
  | transport p w inv =>
      have hp := hcov.1
      simp only [nodePlus] at h
      split at h
      · split at h
        · rename_i M hM hb
          split at h
          · cases h
            exact LeavesOut.comp (LeavesOut.tensor (hcup _) (LeavesOut.tensor (hid _) (hid _)))
              (LeavesOut.comp (LeavesOut.tensor (hid _) (LeavesOut.tensor
                  (LeavesOut.comp (htrB (Cat.flatAddr ws p, true) M _ (hPflat p true hp) hb)
                    (LeavesOut.tensor (hread _) (hid _))) (hid _)))
                (LeavesOut.tensor (hid _) (LeavesOut.tensor (hid _) (hcapP _ (hPflat p false hp)))))
          · cases h
            exact LeavesOut.comp (htrB (Cat.flatAddr ws p, false) M _ (hPflat p false hp) hb)
              (LeavesOut.tensor (hread _) (hid _))
        · cases h
      · rename_i N hN
        split at h
        · rename_i hc
          cases h
          exact LeavesOut.comp (LeavesOut.tensor (hid _) (LeavesOut.tensor (hid _) (hcup _)))
            (LeavesOut.comp (LeavesOut.tensor (hid _) (LeavesOut.tensor
                (LeavesOut.comp (htrB (Cat.flatAddr ws p, false) _ _ (hPflat p false hp) hc.2.2.1)
                  (LeavesOut.tensor (hread _) (hid _))) (hid _)))
              (LeavesOut.tensor (hcapW _ (N, true) (by rw [hN]; exact List.mem_singleton_self _))
                (LeavesOut.tensor (hid _) (hid _))))
        · cases h
      · cases h
  | detached t w => exact absurd rfl (hdet t w)

end PlusCatalogue

end SymPlGH.Paper.Section14Record
