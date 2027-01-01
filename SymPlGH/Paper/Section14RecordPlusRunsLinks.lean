module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveTransfer
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRerootItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContentRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormAbsorbRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseTransfer
public import SymPlGH.Paper.Section14RecordPlusRunsSameDiagram
public import SymPlGH.Paper.Section14RecordPlusRunsMoveTransferNewLeaf

/-!
# Operations in a row keep the runs of the diagram (Lemma 14.39(d), Lemma 14.40)

A move on records is written as a row of operations, each of which acts on the runs in one of the ways of
Lemma 14.39(d). `Record.RunLink s s'` collects the operations from `s` to `s'` that are known to keep the runs of
the diagram:

* an operation that transfers the runs once the runs of `s` are known (`Record.RunTransfer`: a subdivision by cups
  and a crossing, a closing against a crossing, two faces merged into one);
* a renaming of the letters (`Record.RunIso`);
* a growth of the program and the expressions (`Record.ExtOK`);
* a re-rooting of trees (`Record.RerootItems`);
* a content rotated in its face (`Record.RotContent`);
* two crossings merged, or a crossing absorbed into a readout leaf (`Record.MergeItems`, `Record.AbsorbItems`);
* a record with the same diagram (`Record.SameDiagram`);
* an operation that transfers the runs, removes some and writes new leaves on created runs, once the runs of `s` are
  known (`Record.RunTransferN`: a content replaced through the map of its stored form).

Each keeps the runs of the diagram (`Record.RunLink.plusRunInvW`), and so does a row of them
(`plusRunInvW_of_links`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **An operation from `s` to `s'` that keeps the runs of the diagram** (see the head of the file). -/
def Record.RunLink (s s' : Record) : Prop :=
  (PlusRunInvW Cat K s → ∃ (back fwd : WPos → WPos) (New : WPos → Prop) (Old : ℕ → Prop),
      Record.RunTransfer Cat K s s' back fwd New Old) ∨
  (∃ (Φ : WPos → WPos) (back fwd : ℕ → WBlock → WBlock) (Old : ℕ → Prop), Record.RunIso Cat K s s' Φ back fwd Old) ∨
  Record.ExtOK Cat K s s' ∨
  (∃ (B : ℕ) (N : List ℕ), Record.RerootItems B N s s') ∨
  (∃ (fi : ℕ) (Y C : List (ℕ × Bool)), Record.RotContent Cat K s s' fi Y C) ∨
  (∃ key k₁ k₂ n₁ n₂ p₁ p₂ Q D : ℕ, Record.MergeItems Cat K s s' key k₁ k₂ n₁ n₂ p₁ p₂ Q D) ∨
  (∃ key kc kr n m pc z d dx x N₀ N₁ Q : ℕ, Record.AbsorbItems Cat K s s' key kc kr n m pc z d dx x N₀ N₁ Q) ∨
  Record.SameDiagram Cat K s s' ∨
  (PlusRunInvW Cat K s → ∃ (back fwd : WPos → WPos) (New Gone : WPos → Prop) (Old NewLeaf : ℕ → Prop),
      Record.RunTransferN Cat K s s' back fwd New Gone Old NewLeaf)

variable {Cat K}

namespace Record.RunLink

variable {s s' : Record}

theorem transfer
    (h : PlusRunInvW Cat K s → ∃ (back fwd : WPos → WPos) (New : WPos → Prop) (Old : ℕ → Prop),
      Record.RunTransfer Cat K s s' back fwd New Old) : Record.RunLink Cat K s s' := .inl h

theorem iso {Φ : WPos → WPos} {back fwd : ℕ → WBlock → WBlock} {Old : ℕ → Prop}
    (h : Record.RunIso Cat K s s' Φ back fwd Old) : Record.RunLink Cat K s s' := .inr (.inl ⟨Φ, back, fwd, Old, h⟩)

theorem extend (h : Record.ExtOK Cat K s s') : Record.RunLink Cat K s s' := .inr (.inr (.inl h))

theorem reroot {B : ℕ} {N : List ℕ} (h : Record.RerootItems B N s s') : Record.RunLink Cat K s s' :=
  .inr (.inr (.inr (.inl ⟨B, N, h⟩)))

theorem rot {fi : ℕ} {Y C : List (ℕ × Bool)} (h : Record.RotContent Cat K s s' fi Y C) : Record.RunLink Cat K s s' :=
  .inr (.inr (.inr (.inr (.inl ⟨fi, Y, C, h⟩))))

theorem merge {key k₁ k₂ n₁ n₂ p₁ p₂ Q D : ℕ} (h : Record.MergeItems Cat K s s' key k₁ k₂ n₁ n₂ p₁ p₂ Q D) :
    Record.RunLink Cat K s s' :=
  .inr (.inr (.inr (.inr (.inr (.inl ⟨key, k₁, k₂, n₁, n₂, p₁, p₂, Q, D, h⟩)))))

theorem absorb {key kc kr n m pc z d dx x N₀ N₁ Q : ℕ}
    (h : Record.AbsorbItems Cat K s s' key kc kr n m pc z d dx x N₀ N₁ Q) : Record.RunLink Cat K s s' :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨key, kc, kr, n, m, pc, z, d, dx, x, N₀, N₁, Q, h⟩))))))

theorem same (h : Record.SameDiagram Cat K s s') : Record.RunLink Cat K s s' :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))

theorem transferN
    (h : PlusRunInvW Cat K s → ∃ (back fwd : WPos → WPos) (New Gone : WPos → Prop) (Old NewLeaf : ℕ → Prop),
      Record.RunTransferN Cat K s s' back fwd New Gone Old NewLeaf) : Record.RunLink Cat K s s' :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))

/-- **An operation of the row keeps the runs of the diagram.** -/
theorem plusRunInvW (h : Record.RunLink Cat K s s') (hr : PlusRunInvW Cat K s) : PlusRunInvW Cat K s' := by
  rcases h with h | ⟨_, _, _, _, h⟩ | h | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ | h | h
  · obtain ⟨_, _, _, _, ht⟩ := h hr
    exact plusRunInvW_of_runTransfer ht hr
  · exact plusRunInvW_of_runIso (Cat := Cat) (K := K) h hr
  · exact plusRunInvW_extend (Cat := Cat) (K := K) h hr
  · exact plusRunInvW_reroot (Cat := Cat) (K := K) h hr
  · exact h.plusRunInvW hr
  · exact plusRunInvW_merge (Cat := Cat) (K := K) h hr
  · exact plusRunInvW_absorb (Cat := Cat) (K := K) h hr
  · exact h.plusRunInvW hr
  · obtain ⟨_, _, _, _, _, _, ht⟩ := h hr
    exact plusRunInvW_of_runTransferN ht hr

end Record.RunLink

/-- **A row of operations keeps the runs of the diagram**: from `s` through the records `rs`, each reached from the
one before by a `Record.RunLink`. -/
theorem plusRunInvW_of_links : ∀ {s : Record} {rs : List Record}, PlusRunInvW Cat K s →
    List.IsChain (Record.RunLink Cat K) (s :: rs) → PlusRunInvW Cat K (rs.getLastD s)
  | _, [], hr, _ => hr
  | _, _ :: rs, hr, .cons_cons h hc => by
    rw [List.getLastD_cons]
    exact plusRunInvW_of_links (rs := rs) (h.plusRunInvW hr) hc

end SymPlGH.Paper.Section14Record
