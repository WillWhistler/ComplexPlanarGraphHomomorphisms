module

public import SymPlGH.Paper.Section44ExtendBelowIds
public import SymPlGH.Paper.Section44WrapDims
public import SymPlGH.Paper.Section44ExtendValidGP
public import SymPlGH.Paper.Section44WithinBoundsInv

/-!
# Rule (VB1) at a certificate with the recorded dimensions appended (Theorem 44.4)

A certificate within rule (VB1) whose further identities after the header are identities that validity asks for
stays within (VB1) when the slots of the recorded dimensions of its conjugates and their identities are appended
(`vb1At_appendSI`): the tables of slots and the slots named by the layout and the grading part stay below the number
of the matrices, which grows by at most one slot for each conjugate; the new slots are within the bound on the slots
and carry no literal; the identities that validity asks for persist (`reqIdsAll_appendSI_sublist`); and the appended
identities are those of the recorded dimensions.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

variable {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay : Cols.ColsLayout} {dGr : ℕ}
  {vs : List DSlot} {ids : List (List MTok × List MTok)}

/-- The shape on which the layout is read, with appended slots and identities. -/
theorem layShape_appendSI : layShape (s.appendSI vs ids) g = (layShape s g).appendSI vs ids := by
  unfold layShape
  split_ifs
  · exact fillUniv_appendSI' s vs ids
  · rw [fillUniv_appendSI' s vs ids]
    rfl

/-- **Rule (VB1) at the certificate with the recorded dimensions appended**: from (VB1) at the certificate with
only required identities after the header, at most one appended slot for each conjugate, within the bound on the
slots and without literal, the appended identities among those of the recorded dimensions at the appended shape,
and the keys of the required queries and rows unchanged. -/
theorem vb1At_appendSI (h : VB1At c w s g lay dGr)
    (hrest : ∃ rest, s.extra = headerPair (Encodable.encode lay) :: rest ∧
      ListIn (reqIdsAll c w s g lay) (reqIdsAll c w s g lay).length rest)
    (hm0 : s.mats.length ≤ matsN0 c w + s.kdim + 2 * s.kdim * g.outer.length + gSlotCount g)
    (hv : vs.length ≤ g.wraps.length)
    (hent : ∀ v ∈ vs, v.1 ≤ slotSizeB c w ∧ v.2.1 ≤ slotSizeB c w ∧ v.2.2.1 = none)
    (hids : ListIn (dimIdsAll (s.appendSI vs ids).fillUniv g) (dimIdsAll (s.appendSI vs ids).fillUniv g).length ids)
    (hqk : reqQueryKeys w (s.appendSI vs ids).fillUniv g lay = reqQueryKeys w s.fillUniv g lay)
    (hnrm : ∀ e ∈ s.queries, Prog.nrm (s.appendSI vs ids).fillUniv e.1 = Prog.nrm s.fillUniv e.1) :
    VB1At c w (s.appendSI vs ids) g lay dGr := by
  have hlen : (s.appendSI vs ids).mats.length = s.mats.length + vs.length := by
    rw [Shape.mats_appendSI, List.length_append, List.length_map]
  have hle : s.mats.length ≤ (s.appendSI vs ids).mats.length := by rw [hlen]; omega
  have hlt : ∀ k, k < s.mats.length → k < (s.appendSI vs ids).mats.length := fun k hk => hk.trans_le hle
  obtain ⟨rest, hex, hin⟩ := hrest
  exact
    { queries_bare := h.queries_bare
      mems_nil := h.mems_nil
      queries_req := ⟨h.queries_req.1, fun e he => by
        rw [hnrm e he, hqk]; exact h.queries_req.2 e he⟩
      header := ⟨rest ++ ids, by rw [Shape.extra_appendSI, hex]; rfl, by
        rw [List.length_append, List.length_append]
        exact Nat.add_le_add (hin.1.trans (reqIdsAll_appendSI_sublist vs ids).length_le) hids.1, fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_left _ ((reqIdsAll_appendSI_sublist vs ids).subset (hin.2 x hx))
        · exact List.mem_append_right _ (hids.2 x hx)⟩
      mats_len := by rw [hlen, show (s.appendSI vs ids).kdim = s.kdim from rfl]; omega
      mats_entries := fun m hm => by
        rw [Shape.mats_appendSI] at hm
        rcases List.mem_append.1 hm with hm | hm
        · exact h.mats_entries m hm
        · obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hm
          obtain ⟨h1, h2, h3⟩ := hent v hv'
          exact ⟨h1, h2, Or.inl h3⟩
      swaps := h.swaps.mono_range hle
      remPass := h.remPass.mono_range hle
      actL := h.actL.mono_range hle
      actR := h.actR.mono_range hle
      bmaps := fun b hb => ⟨(h.bmaps b hb).1, (h.bmaps b hb).2.1, hlt _ (h.bmaps b hb).2.2⟩
      eblocks := ⟨h.eblocks.1, fun row hr => ⟨(h.eblocks.2 row hr).1, fun blk hb x hx =>
        ⟨((h.eblocks.2 row hr).2 blk hb x hx).1, hlt _ ((h.eblocks.2 row hr).2 blk hb x hx).2⟩⟩⟩
      symGens := fun t ht => ⟨hlt _ (h.symGens t ht).1, (h.symGens t ht).2⟩
      symToks := h.symToks
      catGens := by
        rw [sharpItems_appendSI]
        exact ⟨h.catGens.1, fun e he => ⟨hlt _ (h.catGens.2 e he).1, (h.catGens.2 e he).2⟩⟩
      layBasis := ⟨h.layBasis.1, fun i hi => hlt _ (h.layBasis.2 i hi)⟩
      rep_le := h.rep_le
      layCups := h.layCups
      layLits := h.layLits
      layImages := h.layImages
      layCols := ⟨h.layCols.1, fun a ha => hlt _ (h.layCols.2 a ha)⟩
      layRows := ⟨h.layRows.1, fun r hr => ⟨(h.layRows.2 r hr).1, fun t ht => hlt _ ((h.layRows.2 r hr).2 t ht)⟩⟩
      slots_lt := ⟨fun k hk => hlt _ (h.slots_lt.1 k hk), fun k hk => hlt _ (h.slots_lt.2 k hk)⟩
      layWords := by rw [layShape_appendSI]; exact h.layWords
      layRowKeys := by
        rw [layShape_appendSI, Shape.appendSI, Shape.extend_eq_withMEQ, reqRowKeys_withMEQ]
        exact h.layRowKeys
      gKeys := h.gKeys
      lets := h.lets
      basis := h.basis
      wraps := h.wraps
      rules := h.rules
      outer := h.outer
      ans := h.ans
      presLen := h.presLen
      proof := h.proof }

end SymPlGH.Paper.PrintedRows
