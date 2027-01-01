module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleOpen
public import SymPlGH.Paper.Section14RecordPlusEntryDecoPorts

/-!
# The shape facts of the walk on the expansion `D⁺` (Lemma 14.37)

The walk of the entries on `D⁺` asks shape facts of the expression it reads. Every local tensor of `D⁺` carries
positions (a leaf of the renumbering tree, or the reader at the start of a run), and `D⁺` has no island cores and no
layers of readers:

* every expression has the condition of the occurrences when every coupon carries positions
  (`occReadOI_carriesAll`);
* a condition at every leaf (`LeavesAll`) passes to the renamed ports when it does at the leaves
  (`leavesAll_mapPorts`); an expression without layers of readers has short layers (`layersLE_of_leavesAll`);
* without island cores the conditions of the walk at the nodes and at the blocks are the conditions at every node and
  at every leaf (`nodesFitB_noIsland`, `blocksFit_noIsland`);
* without strip labels no node is a strip coupon (`isStripT_noStrip`); a table leaf with the transport label is read by
  the programs at the lifts (`tdLeafOK_of_transportLeaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record

section Leaves

variable {n : ℕ} {S : CouponSignature n}

/-- **Every coupon carries positions**: every expression has the condition of the occurrences. -/
theorem occReadOI_carriesAll (island : CExpr S → Bool) :
    ∀ c : CExpr S, CExpr.OccReadOI (fun _ => true) island c
  | .comp f g => Or.inr (Or.inr ⟨occReadOI_carriesAll island f, occReadOI_carriesAll island g⟩)
  | .tensor f g => ⟨occReadOI_carriesAll island f, occReadOI_carriesAll island g⟩
  | .occ _ => rfl
  | .read _ => trivial
  | .select _ => trivial
  | .table _ _ _ => trivial
  | .identity _ => trivial
  | .cup _ => trivial
  | .cap _ => trivial

/-- **A condition at every leaf** of a compressed expression (every node other than a composite and a tensor
product). -/
def LeavesAll (Q : CExpr S → Prop) : CExpr S → Prop
  | .comp f g => LeavesAll Q f ∧ LeavesAll Q g
  | .tensor f g => LeavesAll Q f ∧ LeavesAll Q g
  | s => Q s

/-- A condition at every leaf is weakened leaf by leaf. -/
theorem LeavesAll.mono {Q Q' : CExpr S → Prop} (h : ∀ s, Q s → Q' s) :
    ∀ {c : CExpr S}, LeavesAll Q c → LeavesAll Q' c
  | .comp _ _, hc => ⟨LeavesAll.mono h hc.1, LeavesAll.mono h hc.2⟩
  | .tensor _ _, hc => ⟨LeavesAll.mono h hc.1, LeavesAll.mono h hc.2⟩
  | .occ _, hc => h _ hc
  | .read _, hc => h _ hc
  | .select _, hc => h _ hc
  | .table _ _ _, hc => h _ hc
  | .identity _, hc => h _ hc
  | .cup _, hc => h _ hc
  | .cap _, hc => h _ hc

/-- **Renaming the ports keeps a condition at every leaf** when the condition passes to each renamed leaf. -/
theorem leavesAll_mapPorts {Q : CExpr S → Prop} (r : ℕ × Bool → ℕ × Bool)
    (hQ : ∀ s : CExpr S, Q s → Q (s.mapPorts r)) :
    ∀ {c : CExpr S}, LeavesAll Q c → LeavesAll Q (c.mapPorts r)
  | .comp _ _, hc => ⟨leavesAll_mapPorts r hQ hc.1, leavesAll_mapPorts r hQ hc.2⟩
  | .tensor _ _, hc => ⟨leavesAll_mapPorts r hQ hc.1, leavesAll_mapPorts r hQ hc.2⟩
  | .occ _, hc => hQ _ hc
  | .read _, hc => hQ _ hc
  | .select _, hc => hQ _ hc
  | .table _ _ _, hc => hQ _ hc
  | .identity _, hc => hQ _ hc
  | .cup _, hc => hQ _ hc
  | .cap _, hc => hQ _ hc

/-- **No layer of readers**: a leaf that is not a layer of readers. -/
def NotSelect (s : CExpr S) : Prop := ∀ ls, s ≠ .select ls

/-- Renaming the ports of a leaf that is no layer of readers gives no layer of readers. -/
theorem notSelect_mapPorts (r : ℕ × Bool → ℕ × Bool) :
    ∀ s : CExpr S, NotSelect s → NotSelect (s.mapPorts r)
  | .select ls, h => absurd rfl (h ls)
  | .comp _ _, _ => fun _ h => nomatch h
  | .tensor _ _, _ => fun _ h => nomatch h
  | .occ _, _ => fun _ h => nomatch h
  | .read _, _ => fun _ h => nomatch h
  | .table _ _ _, _ => fun _ h => nomatch h
  | .identity _, _ => fun _ h => nomatch h
  | .cup _, _ => fun _ h => nomatch h
  | .cap _, _ => fun _ h => nomatch h

/-- **An expression without layers of readers has short layers.** -/
theorem layersLE_of_leavesAll (m : ℕ) :
    ∀ {c : CExpr S}, LeavesAll NotSelect c → c.LayersLE m
  | .comp _ _, hc => ⟨layersLE_of_leavesAll m hc.1, layersLE_of_leavesAll m hc.2⟩
  | .tensor _ _, hc => ⟨layersLE_of_leavesAll m hc.1, layersLE_of_leavesAll m hc.2⟩
  | .select ls, hc => absurd rfl (hc ls)
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

/-- **No strip coupon** without strip labels. -/
theorem isStripT_noStrip (trLabel : ℕ) (s : CExpr S) : isStripT (fun _ => false) trLabel s = false := by
  cases s <;> simp [isStripT]

/-- **A transport leaf**: a table leaf has the transport label. -/
def TransportLeaf (trLabel : ℕ) (s : CExpr S) : Prop := ∀ l a b, s = .table l a b → l = trLabel

/-- Renaming the ports of a transport leaf gives a transport leaf. -/
theorem transportLeaf_mapPorts (trLabel : ℕ) (r : ℕ × Bool → ℕ × Bool) :
    ∀ s : CExpr S, TransportLeaf trLabel s → TransportLeaf trLabel (s.mapPorts r)
  | .table l a b, h => fun l' _ _ e => by
      cases e
      exact h l a b rfl
  | .comp _ _, _ => fun _ _ _ h => nomatch h
  | .tensor _ _, _ => fun _ _ _ h => nomatch h
  | .occ _, _ => fun _ _ _ h => nomatch h
  | .read _, _ => fun _ _ _ h => nomatch h
  | .select _, _ => fun _ _ _ h => nomatch h
  | .identity _, _ => fun _ _ _ h => nomatch h
  | .cup _, _ => fun _ _ _ h => nomatch h
  | .cap _, _ => fun _ _ _ h => nomatch h

/-- **The leaves read by the programs at the lifts**: a transport leaf is read by them (`TDLeafOK`); a composite or a
tensor product is too. -/
theorem tdLeafOK_of_transportLeaf {trLabel : ℕ} : ∀ {s : CExpr S}, TransportLeaf trLabel s → TDLeafOK trLabel s
  | .table l a b, h => h l a b rfl
  | .comp _ _, _ => trivial
  | .tensor _ _, _ => trivial
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

end Leaves

section Fit

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H)

/-- **Without island cores the condition outside the cores is the condition at every node.** -/
theorem nodesFitB_noIsland {Q Q' : CExpr S → List (Fin d) → ℕ → H → Prop} (c : CExpr S) (y : List (Fin d))
    (off : ℕ) (ρ : H) (h : NodesFit outP Q c y off ρ) : NodesFitB outP (fun _ => false) Q Q' c y off ρ :=
  nodesFitB_of_nodesFit outP (fun _ => false) c y off ρ (fun _ _ hi => absurd hi Bool.false_ne_true) h

/-- **Without island cores and with every coupon carrying positions the conditions at the blocks are the conditions at
the leaves.** -/
theorem blocksFit_noIsland {Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop} :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFit outP Qb c y off ρ →
      BlocksFit outP (fun _ => true) (fun _ => false) Qb Qo c y off ρ
  | .comp f g, y, off, ρ, h => by
      have hn : occReadNode (fun _ => true) f g = false := by
        unfold occReadNode
        split <;> rfl
      unfold BlocksFit
      simp only [Bool.false_eq_true, ↓reduceIte, hn]
      exact ⟨blocksFit_noIsland f _ _ _ h.2.1, blocksFit_noIsland g _ _ _ h.2.2⟩
  | .tensor f g, y, off, ρ, h => ⟨blocksFit_noIsland f _ _ _ h.2.1, blocksFit_noIsland g _ _ _ h.2.2⟩
  | .occ _, _, _, _, h => h
  | .read _, _, _, _, h => h
  | .select _, _, _, _, h => h
  | .table _ _ _, _, _, _, h => h
  | .identity _, _, _, _, h => h
  | .cup _, _, _, _, h => h
  | .cap _, _, _, _, h => h

end Fit

end SymPlGH.Paper.Section14Record
