module

public import PlanarHom.LocalProgramBridge
public import PlanarHom.ListMutationMachines
public import PlanarHom.ListReverseMachines
public import PlanarHom.ListFlattenMachines
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting
public import Mathlib.Tactic

/-!
# Local framed lists to source escaped lists

The source codec begins with a binary length header and escapes each item.
The local codec has two-bit payload and delimiter tokens. This module
reconstructs the source list word by a costed fold over the local list.
-/

@[expose] public section

namespace PlanarHom.SourceListRecode

open PlanarHom.Complexity
open PlanarHom.ListFlattenMachines
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private theorem tokenCount_eq {α : Type} (e : PlanarHom.Complexity.BitEncoding α)
    (xs : List α) :
    listEncodingTokenCount e.toFinEncoding xs =
      1 + xs.length + (xs.map fun x => (e.encode x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listEncodingTokenCount, List.length_cons,
      List.map_cons, List.sum_cons]
    change (e.encode x).length + 1 +
      listEncodingTokenCount e.toFinEncoding xs = _
    rw [ih]
    omega

private theorem payload_le_localListSize {α : Type} (e : PlanarHom.Complexity.BitEncoding α)
    (xs : List α) :
    payloadSize e xs ≤
      (listBitEncoding e.toFinEncoding).size xs := by
  rw [payloadSize_eq, listBitEncoding_size, tokenCount_eq]
  omega

private theorem stateAfter_cons {α : Type}
    (initial consumed : List α) :
    stateAfter (fun p : List α × α => p.2 :: p.1)
      initial consumed = consumed.reverse ++ initial := by
  simp [stateAfter]

theorem cons_prefixBound {α : Type} (e : PlanarHom.Complexity.BitEncoding α) :
    IntermediateStateSizeBound e.list.toFinEncoding e.toFinEncoding
      (fun p : List α × α => p.2 :: p.1)
      (SymPlGH.Complexity.monomialMajorant 4 1) := by
  intro initial entries consumed remaining hsplit
  have hword := word_length_le_payload e
    (consumed.reverse ++ initial)
  have hinitial := payloadSize_le_word e initial
  have hentries := payload_le_localListSize e entries
  have hconsumed : payloadSize e consumed ≤ payloadSize e entries := by
    rw [hsplit, payloadSize_append]
    omega
  have hreverse : payloadSize e consumed.reverse =
      payloadSize e consumed := by
    simp [payloadSize_eq, List.map_reverse]
  rw [stateAfter_cons]
  simp only [SymPlGH.Complexity.monomialMajorant_eval,
    pow_one, inputEncoding, prodBitEncoding_size]
  rw [payloadSize_append, hreverse] at hword
  change (e.list.encode (consumed.reverse ++ initial)).length ≤
    4 * (2 * (e.list.encode initial).length + 1 +
      (listBitEncoding e.toFinEncoding).size entries + 1)
  omega

/-- One local state/entry pair is printed as the canonical source list with
the entry inserted at its front. -/
noncomputable def consProgram {α : Type} (e : PlanarHom.Complexity.BitEncoding α) :
    Program (List α × α) (List α)
      (prodBitEncoding e.list.toFinEncoding e.toFinEncoding)
      e.list.toFinEncoding := by
  let E := e.list.toFinEncoding
  let A := e.toFinEncoding
  let P := prodBitEncoding E A
  have hstateLocal :
      FP (BitEncoding.ofLocal P) (BitEncoding.ofLocal E)
        (fun p : List α × α => p.1) :=
    FP.ofLocalProgram (projectFirst E A)
  have hitemLocal :
      FP (BitEncoding.ofLocal P) (BitEncoding.ofLocal A)
        (fun p : List α × α => p.2) :=
    FP.ofLocalProgram (projectSecond E A)
  have hstate :
      FP (BitEncoding.ofLocal P) e.list
        (fun p : List α × α => p.1) :=
    hstateLocal.transportOutput (by intro _; rfl)
  have hitem :
      FP (BitEncoding.ofLocal P) e
        (fun p : List α × α => p.2) :=
    hitemLocal.transportOutput (by intro _; rfl)
  have hcons : FP (BitEncoding.ofLocal P) e.list
      (fun p : List α × α => p.2 :: p.1) :=
    (hitem.pair hstate).comp (PlanarHom.ListMutationMachines.fp_cons e)
  exact hcons.toLocalProgram E (by intro _; rfl)

/-- Recode a local framed list as the source's binary-header and escaped-item
list using a polynomial-time standard TM2. Every intermediate source list is
bounded by four times the complete local input word length plus a constant. -/
noncomputable def program {α : Type} (e : PlanarHom.Complexity.BitEncoding α) :
    Program (List α) (List α)
      (listBitEncoding e.toFinEncoding) e.list.toFinEncoding := by
  let E := e.list.toFinEncoding
  let A := e.toFinEncoding
  let L := listBitEncoding A
  let folded := threadedListFold E A (consProgram e) 4 1
    (cons_prefixBound e)
  let prepared := (constant L E []).fanout (Program.identity L)
  let reversed : Program (List α) (List α) E E :=
    (PlanarHom.ListReverseMachines.fp_reverse e).toLocalProgram
      E (by intro _; rfl)
  exact (reversed.comp (folded.comp prepared)).transport id
    (fun entries => by
      change (entries.foldl
        (fun state entry => entry :: state) []).reverse = entries
      simp [List.foldl_flip_cons_eq_append'])

@[simp] theorem program_run {α : Type} (e : PlanarHom.Complexity.BitEncoding α)
    (xs : List α) : (program e).run xs = xs := rfl

/-- The same concrete standard TM2 is exposed through the source FP
interface for composition with the source list machines. -/
theorem fp_recode {α : Type} (e : PlanarHom.Complexity.BitEncoding α) :
    FP (BitEncoding.ofLocal (listBitEncoding e.toFinEncoding))
      e.list id := by
  have h := FP.ofLocalProgram (program e)
  exact h.transportOutput (by intro _; rfl)

end PlanarHom.SourceListRecode
