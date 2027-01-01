module

public import SymPlGH.Paper.Section14CompositeSourcesMoveLeaf
public import SymPlGH.Paper.Section14RecordRotSidesEntrance
public import SymPlGH.Paper.Section14RecordEntranceFormsSoundFaces

/-!
# The sources of the nodes of the entrance (Lemma 14.15; Section 14.10, Lemma 14.43, 'A port is bounded')

The record of `D₀` with its forms (`entranceWithForms`) is written by boxes with their completed maps, cups, rotations,
closings, fixed scalars and juxtapositions with the gathering maps of the kit. The maps of the boxes and the gathering
maps stand on the leaves of at most two bank wires, which read those wires where the leaves lie in the program
(`mapW_bankNodes`); the leaves lie in the program because the record is typed. Read in a final record whose items of
the first `N` nodes lie in the program of `D₀` (`EFrame`), every step of the entrance grows the node with its form
(`EPGrow`, `EBGrow`), so the entrance has its nodes checked (`entranceWithForms_through`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable (K : RecordKit) (banks : List ℕ) (base₀ : ℕ) (ws : WordProgram) (N : ℕ)

/-- **A final record read on the program `ws` of the entrance**: the program extends it, and the items of the sources
of the first `N` nodes lie in it. -/
structure EFrame (Rf : Record) : Prop where
  word : ∀ p, p < ws.length → Rf.program.word p = ws.word p
  inProg : ∀ j S T, j < N → Rf.exprLegs K j = some (S, T) → ∀ it ∈ S, it.InProgram ws

/-- **A step of the entrance grows a node with its form**, read in every final record on the program `ws`. -/
structure EPGrow (rf rf' : Record × BVForm) : Prop where
  ext : rf.1.Extends rf'.1
  step : ∀ Rf, rf'.1.Extends Rf → rf'.1.exprs.length ≤ N → EFrame K ws N Rf →
    (∀ i, i < rf'.1.exprs.length → RotAt Rf i) → FormW K Rf rf.2 → FormW K Rf rf'.2 ∧ CritOK K Rf rf.1 rf'.1

/-- **A step of the entrance writes a node with its form from a record.** -/
structure EBGrow (r : Record) (rf' : Record × BVForm) : Prop where
  ext : r.Extends rf'.1
  step : ∀ Rf, rf'.1.Extends Rf → rf'.1.exprs.length ≤ N → EFrame K ws N Rf →
    (∀ i, i < rf'.1.exprs.length → RotAt Rf i) → FormW K Rf rf'.2 ∧ CritOK K Rf r rf'.1

variable {K banks base₀ ws N}

theorem EPGrow.ofP {rf rf' : Record × BVForm} (h : PGrow K rf rf') : EPGrow K ws N rf rf' :=
  ⟨h.ext, fun Rf hR _ _ hrot hF => h.step Rf hR hrot hF⟩

theorem EPGrow.trans {rf rf' rf'' : Record × BVForm} (h : EPGrow K ws N rf rf') (h' : EPGrow K ws N rf' rf'') :
    EPGrow K ws N rf rf'' := by
  refine ⟨extends_trans h.ext h'.ext, fun Rf hR hN hΦ hrot hF => ?_⟩
  have hl := h'.ext.length_le
  obtain ⟨hF', hc⟩ := h.step Rf (extends_trans h'.ext hR) (by omega) hΦ (fun i hi => hrot i (by omega)) hF
  obtain ⟨hF'', hc'⟩ := h'.step Rf hR hN hΦ hrot hF'
  exact ⟨hF'', critOK_trans hl hc hc'⟩

theorem EBGrow.then {r : Record} {rf' rf'' : Record × BVForm} (h : EBGrow K ws N r rf')
    (h' : EPGrow K ws N rf' rf'') : EBGrow K ws N r rf'' := by
  refine ⟨extends_trans h.ext h'.ext, fun Rf hR hN hΦ hrot => ?_⟩
  have hl := h'.ext.length_le
  obtain ⟨hF', hc⟩ := h.step Rf (extends_trans h'.ext hR) (by omega) hΦ (fun i hi => hrot i (by omega))
  obtain ⟨hF'', hc'⟩ := h'.step Rf hR hN hΦ hrot hF'
  exact ⟨hF'', critOK_trans hl hc hc'⟩

/-! ## The leaves of the bank wires -/

variable (hbank : ∀ b ∈ banks, ws.word (bankNode banks base₀ b) = [K.wire b])
  (hlen : ws.length ≤ base₀ + banks.length)
include hbank hlen

/-- **A fixed map on the leaves of two optional bank wires** has a source of at most two displacement wires. -/
theorem mapW_bankNodes {Rf : Record} (hΦ : EFrame K ws N Rf) {j t : ℕ} {Rw Lw : Option ℕ} {g : List ℕ}
    (hj : j < N) (he : Rf.exprs[j]? = some (.fixedMap t (bankNodes banks base₀ Rw Lw) g)) : Record.MapW K Rf 2 j := by
  intro S T hL
  have hL' := hL
  rw [legs_at he] at hL'
  simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL'
  obtain ⟨hS, -⟩ := hL'
  have hin := hΦ.inProg j S T hj hL
  have hw : WireNodes K Rf.program (bankNodes banks base₀ Rw Lw) := by
    intro p hp
    have hpin : p < ws.length := by
      have := hin (Item.node p false) (by rw [← hS]; exact List.mem_map_of_mem hp)
      exact this
    simp only [bankNodes, List.mem_map] at hp
    obtain ⟨b, -, rfl⟩ := hp
    have hb : b ∈ banks := by
      by_contra hb
      have : banks.idxOf b = banks.length := List.idxOf_eq_length hb
      simp only [bankNode] at hpin; omega
    exact ⟨b, by rw [hΦ.word _ hpin]; exact hbank b hb⟩
  rw [← hS]
  exact (wireSrc_nodes hw).mono (length_bankNodes banks base₀ Rw Lw)

/-- **A box with its completed map** writes a form with its sources. -/
theorem eBGrow_boxStep (Rw Lw : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) :
    EBGrow K ws N r (boxStep banks base₀ Rw Lw tag t g r) := by
  have hn : (r.pushExprs [.fixedMap tag (bankNodes banks base₀ Rw Lw) g, .fixed t [] g]).exprs =
      r.exprs ++ [.fixedMap tag (bankNodes banks base₀ Rw Lw) g, .fixed t [] g] := Record.pushExprs_exprs _ _
  refine ⟨⟨⟨[], by simp [boxStep, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩, fun Rf hR hN hΦ _ => ?_⟩
  have a0 := at_new hn hR (i := 0) (by simp)
  have a1 := at_new hn hR (i := 1) (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1
  have hlN : r.exprs.length + 1 < N + 1 := by
    have : (r.pushExprs [.fixedMap tag (bankNodes banks base₀ Rw Lw) g, .fixed t [] g]).exprs.length ≤ N := hN
    rw [hn] at this; simp at this; omega
  have h0 : Record.MapW K Rf 2 r.exprs.length := mapW_bankNodes hbank hlen hΦ (by omega) a0
  have h1 : Record.MapW K Rf 0 (r.exprs.length + 1) := mapW_fixed a1 (fun p hp => by cases hp)
  refine ⟨⟨h0, h1⟩, fun j hj1 hj2 e he _ => ?_⟩
  have hj2' : j < (r.pushExprs [.fixedMap tag (bankNodes banks base₀ Rw Lw) g, .fixed t [] g]).exprs.length := hj2
  rw [hn] at hj2'; simp at hj2'
  have : j = r.exprs.length ∨ j = r.exprs.length + 1 := by omega
  rcases this with rfl | rfl
  · exact (h0.mono (by omega)).srcOK
  · exact (h1.mono (by omega)).srcOK

omit hbank hlen in
/-- **A cup as its own map.** -/
theorem eBGrow_cupStep (p : ℕ) (r : Record) : EBGrow K ws N r (cupStep p r) := by
  have hn : (r.pushExprs [.cup p, .cup p]).exprs = r.exprs ++ [.cup p, .cup p] := Record.pushExprs_exprs _ _
  refine ⟨⟨⟨[], by simp [cupStep, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩, fun Rf hR _ _ _ => ?_⟩
  have a0 := at_new hn hR (i := 0) (by simp)
  have a1 := at_new hn hR (i := 1) (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1
  refine ⟨⟨mapW_cup a0, mapW_cup a1⟩, critOK_of_none hn hR fun e he => ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl <;> simp [ENode.Critical]

section Juxt

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The juxtaposition of two nodes with their forms**, by the gathering map on the leaves of the bank wires. -/
theorem juxtStep_grow (f₁ : BVForm) (rf : Record × BVForm) :
    rf.1.Extends (juxtStep banks base₀ ops f₁ rf).1 ∧ ∀ Rf, (juxtStep banks base₀ ops f₁ rf).1.Extends Rf →
      (juxtStep banks base₀ ops f₁ rf).1.exprs.length ≤ N → EFrame K ws N Rf → FormW K Rf f₁ →
      FormW K Rf rf.2 → FormW K Rf (juxtStep banks base₀ ops f₁ rf).2 ∧
        CritOK K Rf rf.1 (juxtStep banks base₀ ops f₁ rf).1 := by
  set f₂ := rf.2
  set gR := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set gL := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set new : List ENode := [.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left) (bankNodes banks base₀ gR gL)
      (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ f₂.right f₂.left)] ++
    juxtNodes (rf.1.exprs.length + 1) f₁ f₂ rf.1.exprs.length (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)
  have hn : (juxtStep banks base₀ ops f₁ rf).1.exprs = rf.1.exprs ++ new := by
    simp [juxtStep, Record.pushExprs_exprs, Record.pushExpr, new, f₂, gR, gL]
  have hp : (juxtStep banks base₀ ops f₁ rf).1.program = rf.1.program := by
    simp [juxtStep, Record.pushExprs_program, Record.pushExpr]
  have hf : (juxtStep banks base₀ ops f₁ rf).2 = ⟨rf.1.exprs.length + 4, gR, gL, rf.1.exprs.length + 3⟩ := by
    simp [juxtStep, Record.pushExpr, gR, gL, f₂]
  refine ⟨⟨⟨[], by simp [hp]⟩, ⟨_, hn⟩⟩, fun Rf hR hN hΦ hF₁ hF₂ => ?_⟩
  set g := rf.1.exprs.length
  have a0 := at_new hn hR (i := 0) (by simp [new, juxtNodes])
  have a1 := at_new hn hR (i := 1) (by simp [new, juxtNodes])
  have a2 := at_new hn hR (i := 2) (by simp [new, juxtNodes])
  have a3 := at_new hn hR (i := 3) (by simp [new, juxtNodes])
  have a4 := at_new hn hR (i := 4) (by simp [new, juxtNodes])
  simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
    Nat.add_zero] at a0 a1 a2 a3 a4
  have hlN : g + 4 < N := by
    rw [hn] at hN; simp [new, juxtNodes] at hN; omega
  have hG : Record.MapW K Rf 2 g := mapW_bankNodes hbank hlen hΦ (by omega) a0
  have hT : Record.MapW K Rf 4 (g + 1) := mapW_mtensor hF₁.1 hF₂.1 a1
  have hC : Record.MapW K Rf 2 (g + 2) := mapW_mcomp hG a2
  have hS : Record.MapW K Rf 2 (g + 3) := mapW_scalar hC a3
  have hJ : Record.MapW K Rf 0 (g + 4) := mapW_juxt hF₁.2 hF₂.2 a4
  refine ⟨by rw [hf]; exact ⟨hS, hJ⟩, fun j hj1 hj2 e he _ => ?_⟩
  rw [hn] at hj2
  simp only [List.length_append, new, juxtNodes, List.length_cons, List.length_nil] at hj2
  have : j = g ∨ j = g + 1 ∨ j = g + 2 ∨ j = g + 3 ∨ j = g + 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact (hG.mono (by omega)).srcOK
  · exact hT.srcOK
  · exact (hC.mono (by omega)).srcOK
  · exact (hS.mono (by omega)).srcOK
  · exact (hJ.mono (by omega)).srcOK

/-- A juxtaposition of a node with its form after a step that writes a form. -/
theorem eBGrow_juxt {r₀ : Record} {a : Record × BVForm} (ha : EBGrow K ws N r₀ a) {b : Record × BVForm}
    (hb : EBGrow K ws N a.1 b) : EBGrow K ws N r₀ (juxtStep banks base₀ ops a.2 b) := by
  obtain ⟨hJe, hJ⟩ := juxtStep_grow hbank hlen ops a.2 b
  refine ⟨extends_trans (extends_trans ha.ext hb.ext) hJe, fun Rf hR hN hΦ hrot => ?_⟩
  have hlj := hJe.length_le
  have hlb := hb.ext.length_le
  have hRb : b.1.Extends Rf := extends_trans hJe hR
  obtain ⟨hFb, hcb⟩ := hb.step Rf hRb (by omega) hΦ (fun i hi => hrot i (by omega))
  obtain ⟨hFa, hca⟩ := ha.step Rf (extends_trans hb.ext hRb) (by omega) hΦ (fun i hi => hrot i (by omega))
  obtain ⟨hFj, hcj⟩ := hJ Rf hR hN hΦ hFa hFb
  exact ⟨hFj, critOK_trans hlj (critOK_trans hlb hca hcb) hcj⟩

/-- The juxtaposition with a node with its form written first. -/
theorem ePGrow_juxt {rf : Record × BVForm} {b : Record × BVForm} (hb : EBGrow K ws N rf.1 b) :
    EPGrow K ws N rf (juxtStep banks base₀ ops rf.2 b) := by
  obtain ⟨hJe, hJ⟩ := juxtStep_grow hbank hlen ops rf.2 b
  refine ⟨extends_trans hb.ext hJe, fun Rf hR hN hΦ hrot hF => ?_⟩
  have hlj := hJe.length_le
  have hRb : b.1.Extends Rf := extends_trans hJe hR
  obtain ⟨hFb, hcb⟩ := hb.step Rf hRb (by omega) hΦ (fun i hi => hrot i (by omega))
  obtain ⟨hFj, hcj⟩ := hJ Rf hR hN hΦ hF hFb
  exact ⟨hFj, critOK_trans hlj hcb hcj⟩

end Juxt

end SymPlGH.Paper.Section14Composite
