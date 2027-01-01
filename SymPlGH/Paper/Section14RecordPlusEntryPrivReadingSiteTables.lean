module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSiteLits
public import SymPlGH.Paper.Section14RecordPlusBendPorts

/-!
# The tables of the ordinary nodes of `D⁺` are transports of currents of banks (Section 14.10; Lemma 14.37)

The literal tokens of the template of a node of `D⁺` other than a detached tree or a fixed tensor contain, as tables,
only transports of currents of banks past ports below the duals (`litOK_nodeTemplate`): the crossings of the colour
wires occur only in the detached trees. So the table of a word node of `D⁺` under the site map has as new letter the
current of a bank (`privSiteMap_table`), which is no colour letter at the kit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A token of a transport of a current of a bank**: a table token whose target is the concatenation of the
current `(N, false)` of a bank with a port below the duals, the current first. -/
def TransTok (τ : CToken) : Prop :=
  ∃ q b N, q < Cat.n1 ws ∧ Cat.bank N ∧ τ.2.2.2 = (Cat.transAddr ws q b (N, false) false, false)

/-- **Every table token of a list is a transport of a current of a bank.** -/
def LitOK (L : List CToken) : Prop := ∀ τ ∈ L, τ.1 = 2 → TransTok Cat ws τ

/-- **Every table of an expression is a transport of a current of a bank.** -/
def TransTabs : CExpr P.R.signature → Prop
  | .table _ _ t => ∃ q b N, q < Cat.n1 ws ∧ Cat.bank N ∧ t = (Cat.transAddr ws q b (N, false) false, false)
  | .comp f g => TransTabs f ∧ TransTabs g
  | .tensor f g => TransTabs f ∧ TransTabs g
  | _ => True

variable {Cat ws}

theorem litOK_append {A B : List CToken} (hA : LitOK Cat ws A) (hB : LitOK Cat ws B) : LitOK Cat ws (A ++ B) := by
  intro τ hτ h2
  rcases List.mem_append.mp hτ with h | h
  · exact hA τ h h2
  · exact hB τ h h2

theorem litOK_cons {t : CToken} {A : List CToken} (ht : t.1 ≠ 2) (hA : LitOK Cat ws A) : LitOK Cat ws (t :: A) := by
  intro τ hτ h2
  rcases List.mem_cons.mp hτ with h | h
  · subst h; exact absurd h2 ht
  · exact hA τ h h2

theorem litOK_nil : LitOK Cat ws [] := fun τ hτ => by cases hτ

theorem litOK_codes {A : List CToken} (h : ∀ τ ∈ A, τ.1 ≠ 2) : LitOK Cat ws A :=
  fun τ hτ h2 => absurd h2 (h τ hτ)

theorem litOK_tokens : ∀ c : CExpr P.R.signature, TransTabs Cat ws c → LitOK Cat ws c.tokens
  | .table l s t, h => by
      intro τ hτ _
      simp only [CExpr.tokens, List.mem_singleton] at hτ
      subst hτ
      exact h
  | .comp f g, h => litOK_append (litOK_append (litOK_tokens f h.1) (litOK_tokens g h.2))
      (litOK_codes (by simp))
  | .tensor f g, h => litOK_append (litOK_append (litOK_tokens f h.1) (litOK_tokens g h.2))
      (litOK_codes (by simp))
  | .occ _, _ => litOK_codes (by simp [CExpr.tokens])
  | .read _, _ => litOK_codes (by simp [CExpr.tokens])
  | .identity _, _ => litOK_codes (by simp [CExpr.tokens])
  | .cup _, _ => litOK_codes (by simp [CExpr.tokens])
  | .cap _, _ => litOK_codes (by simp [CExpr.tokens])
  | .select _, _ => litOK_codes (by simp [CExpr.tokens])

theorem transTabs_idPorts : ∀ ps : List (ℕ × Bool), TransTabs Cat ws (Cat.idPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: qs => ⟨trivial, transTabs_idPorts (q :: qs)⟩

theorem transTabs_cupPorts : ∀ ps : List (ℕ × Bool), TransTabs Cat ws (Cat.cupPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: qs => ⟨trivial, trivial, transTabs_cupPorts (q :: qs), trivial⟩

theorem transTabs_capPorts : ∀ ps : List (ℕ × Bool), TransTabs Cat ws (Cat.capPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: qs => ⟨⟨transTabs_idPorts _, trivial, transTabs_idPorts _⟩, transTabs_capPorts (q :: qs)⟩

theorem litOK_idPortsT (ps : List (ℕ × Bool)) : LitOK Cat ws (idPortsT (Cat.emptyAddr ws) ps) := by
  rw [← tokens_idPorts]; exact litOK_tokens _ (transTabs_idPorts ps)

theorem litOK_cupPortsT (ps : List (ℕ × Bool)) : LitOK Cat ws (cupPortsT (Cat.emptyAddr ws) ps) := by
  rw [← tokens_cupPorts]; exact litOK_tokens _ (transTabs_cupPorts ps)

theorem litOK_capPortsT (ps : List (ℕ × Bool)) : LitOK Cat ws (capPortsT (Cat.emptyAddr ws) ps) := by
  rw [← tokens_capPorts]; exact litOK_tokens _ (transTabs_capPorts ps)

theorem transTabs_transB {a : ℕ × Bool} (ha : a.1 < Cat.n1 ws) {M : ℕ}
    (hN : Cat.bank (Cat.trW (portWordAt (Cat.plusProgram ws) a) M)) : TransTabs Cat ws (Cat.transB ws a M) :=
  ⟨⟨a.1, a.2, _, ha, hN, rfl⟩, trivial, trivial⟩

theorem transTabs_transF (hcl : Cat.BankClosed) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), (∀ q ∈ D, q.1 < Cat.n1 ws) → Cat.bank M → TransTabs Cat ws (Cat.transF ws D M)
  | [], _, _, _ => trivial
  | [a], M, hD, hM => transTabs_transB (hD a List.mem_cons_self) (hcl _ M hM).1
  | a :: b :: L, M, hD, hM =>
      ⟨⟨trivial, transTabs_transF hcl (b :: L) M (fun q hq => hD q (List.mem_cons_of_mem _ hq)) hM⟩,
        ⟨transTabs_transB (hD a List.mem_cons_self) (hcl _ _ (Cat.bank_trF (ws := ws) hcl (b :: L) M hM)).1,
          transTabs_idPorts _⟩⟩

theorem transTabs_sideCore (hcl : Cat.BankClosed) {D : List (ℕ × Bool)} (hD : ∀ q ∈ D, q.1 < Cat.n1 ws)
    (wires tgtWires : List Item) {x : CExpr P.R.signature} (hx : TransTabs Cat ws x) :
    TransTabs Cat ws (Cat.sideCore ws D wires tgtWires x) := by
  unfold PlusCatalogue.sideCore
  split
  · exact transTabs_idPorts _
  · split
    · split_ifs with hc
      · exact ⟨⟨trivial, transTabs_idPorts _, trivial⟩, ⟨trivial, transTabs_transF hcl D _ hD hc.2.1, trivial⟩,
          trivial, transTabs_idPorts _, trivial⟩
      · exact hx
    · split_ifs with hb
      · have hD' : ∀ q ∈ dualPorts D, q.1 < Cat.n1 ws := by
          intro q hq
          simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
          obtain ⟨q', hq', rfl⟩ := hq
          exact hD q' hq'
        exact ⟨⟨transTabs_cupPorts _, trivial, transTabs_idPorts _⟩,
          ⟨transTabs_idPorts _, transTabs_transF hcl (dualPorts D) _ hD' hb.1, transTabs_idPorts _⟩,
          transTabs_idPorts _, trivial, transTabs_capPorts _⟩
      · exact hx
    · exact hx
  · exact hx

/-- Close a goal `LitOK` of literal token lists of ports, cups, caps and constructors. -/
macro "lit_ok" : tactic => `(tactic| repeat (first
  | exact litOK_idPortsT _ | exact litOK_cupPortsT _ | exact litOK_capPortsT _
  | exact litOK_nil
  | refine litOK_append ?_ ?_ | refine litOK_cons (by simp) ?_))

section Nodes

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)

/-- **The tables of the expansion of a transport are transports of currents of banks.** -/
theorem transTabs_transport (hcl : Cat.BankClosed) (legs : ℕ → Option (List Item × List Item))
    (env : ℕ → Option (CExpr P.R.signature)) (i p w : ℕ) (inv : Bool) (hp : p < ws.length) {c : CExpr P.R.signature}
    (h : Cat.nodePlus ws leg K legs env i (.transport p w inv) = some c) : TransTabs Cat ws c := by
  have hfp : Cat.flatAddr ws p < Cat.n1 ws := PlusCatalogue.low_flatAddr (Cat := Cat) p hp false
  simp only [PlusCatalogue.nodePlus] at h
  split at h
  · rename_i M hmatch
    split_ifs at h with hbk hinv
    · cases h
      exact ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, ⟨⟨_, _, _, hfp, (hcl _ M hbk).1, rfl⟩, trivial, trivial⟩, trivial⟩,
        trivial, trivial, trivial⟩
    · cases h
      exact ⟨⟨_, _, _, hfp, (hcl _ M hbk).1, rfl⟩, trivial, trivial⟩
  · rename_i N hmatch
    split_ifs at h with hc
    · cases h
      obtain ⟨-, -, hbM, hN⟩ := hc
      have hbN : Cat.bank N := by rw [← hN]; exact (hcl _ _ hbM).1
      exact ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, ⟨⟨_, _, _, hfp, hbN, rfl⟩, trivial, trivial⟩, trivial⟩,
        trivial, trivial, trivial⟩
  · cases h

theorem litAt_mem {tm : Option (List Seg)} {s j : ℕ} {τ : CToken} (h : litAt tm s j = some τ) :
    ∃ segs, tm = some segs ∧ ∃ L, Sum.inl L ∈ segs ∧ τ ∈ L := by
  unfold litAt at h
  obtain ⟨segs, hs, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨segs, hs, ?_⟩
  split at h
  · rename_i L hL
    exact ⟨L, List.mem_of_getElem? hL, List.mem_of_getElem? h⟩
  · cases h

/-- **The literal tokens of the template of an ordinary node contain, as tables, only transports of currents of
banks**: the crossings of the colour wires occur only in the detached trees. -/
theorem litOK_nodeTemplate (hcl : Cat.BankClosed) (legs : ℕ → Option (List Item × List Item))
    (hlegs : ∀ j la, legs j = some la → ∀ it ∈ la.1 ++ la.2, it.InProgram ws) (i : ℕ) (e : ENode)
    (hsp : (match e with | .detached _ _ => true | .fixed _ _ _ => true | .fixedMap _ _ _ => true | _ => false) =
      false)
    (hcov : ∀ p w inv, e = .transport p w inv → p < ws.length)
    {segs : List Seg} (h : Cat.nodeTemplate ws leg K legs i e = some segs) :
    ∀ L, Sum.inl L ∈ segs → LitOK Cat ws L := by
  have hc9 : ∀ τ ∈ [tensTok], τ.1 ≠ 2 := by simp
  have hc8 : ∀ τ ∈ [compTok], τ.1 ≠ 2 := by simp
  cases e with
  | juxt a b | mtensor a b =>
      simp only [PlusCatalogue.nodeTemplate, Option.some.injEq] at h
      subst h; intro L hL; simp at hL; subst hL; lit_ok
  | apply m a | mcomp a b =>
      simp only [PlusCatalogue.nodeTemplate, Option.some.injEq] at h
      subst h; intro L hL; simp at hL; subst hL; lit_ok
  | scalar _ a =>
      simp only [PlusCatalogue.nodeTemplate, Option.some.injEq] at h
      subst h; intro L hL; simp at hL
  | placeCup p a n =>
      simp only [PlusCatalogue.nodeTemplate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨la, -, c, -, rfl⟩ := h
      intro L hL; simp at hL; subst hL
      lit_ok
  | rotate a n =>
      simp only [PlusCatalogue.nodeTemplate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨la, -, c, -, rfl⟩ := h
      intro L hL; simp at hL
      rcases hL with rfl | rfl
      · lit_ok
      · lit_ok
  | close a n p =>
      simp only [PlusCatalogue.nodeTemplate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨la, -, c, -, d, -, rfl⟩ := h
      intro L hL; simp at hL; subst hL
      lit_ok
  | bend a n =>
      simp only [PlusCatalogue.nodeTemplate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨la, -, c, -, rfl⟩ := h
      intro L hL; simp at hL
      rcases hL with rfl | rfl
      · lit_ok
      · lit_ok
  | cup p =>
      simp only [PlusCatalogue.nodeTemplate, PlusCatalogue.nodePlus, Option.map_some, Option.some.injEq] at h
      subst h; intro L hL; simp at hL; subst hL; exact litOK_codes (by simp [CExpr.tokens])
  | ident p =>
      simp only [PlusCatalogue.nodeTemplate, PlusCatalogue.nodePlus, Option.map_some, Option.some.injEq] at h
      subst h; intro L hL; simp at hL; subst hL; exact litOK_codes (by simp [CExpr.tokens])
  | transport p w inv =>
      simp only [PlusCatalogue.nodeTemplate, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      intro L hL; simp at hL; subst hL
      exact litOK_tokens _ (transTabs_transport leg K hcl legs _ i p w inv (hcov p w inv rfl) hx)
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodeTemplate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, -, cL, -, cLt, -, cRt, -, rfl⟩ := h
      have hJ := (PlusCatalogue.low_ports_split (Cat := Cat)
        (fun it hit => hlegs _ _ hlJ it (List.mem_append_right _ hit)) hcJ).1
      have hD : ∀ q ∈ dualPorts (Cat.ports ws cJ.1), q.1 < Cat.n1 ws :=
        PlusCatalogue.low_dualPorts hJ
      have hside : ∀ (ok : Bool) (wires tgtWires : List Item) (t : ℕ) L,
          Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) ok wires tgtWires t = Sum.inl L → LitOK Cat ws L := by
        intro ok wires tgtWires t L hs
        unfold PlusCatalogue.sideSeg at hs
        split_ifs at hs
        cases hs
        exact litOK_tokens _ (transTabs_sideCore hcl hD wires tgtWires trivial)
      intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · cases h1
        lit_ok
      · exact hside _ _ _ _ _ h1.symm
      · cases h1; lit_ok
      · exact hside _ _ _ _ _ h1.symm
      · cases h1
        lit_ok
      · cases h1
      · cases h1
        lit_ok
  | detached t w => simp at hsp
  | fixed t s g => simp at hsp
  | fixedMap t s g => simp at hsp

end Nodes

end SymPlGH.Paper.Section14Record
