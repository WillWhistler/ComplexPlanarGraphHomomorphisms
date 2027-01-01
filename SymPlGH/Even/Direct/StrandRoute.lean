module

public import SymPlGH.Even.Direct.StrandOwnerDir
public import SymPlGH.Even.Direct.TerminalStarts

/-!
# The searches of a strand at the owners

See Lemma 14.34. At the owners of a state with the facts of their segments, whose recipes are typed for their circles,
the programs compute the first place of the target on the strand of a letter (`portIndexProgram_run`), the first
letter of its strand (`strandRepProgram_run`) and its direction under the labelling of the owner
(`ownerDirProgram_run`). The ends of the target of an owner are as many as the places of its ports
(`tgtEnds_length_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

/-- **A letter of a recipe** is a place of a word of the recipe. -/
theorem mem_addresses_of_mem {ws : WordProgram} {r : Expr} {x : ℕ × ℕ}
    (hx : x ∈ r.addresses.flatMap (Expr.posWord ws)) : x.1 ∈ r.addresses ∧ x.2 < (ws.word x.1).length := by
  obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hx
  obtain ⟨rfl, hj⟩ := (Expr.mem_posWord ws).mp hxw
  exact ⟨hw, hj⟩

section Owners

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState} (hF : SegFacts listOne tsrc p)
  {v : MacroVertex} (hv : v ∈ p.1.2.2)

include hF hv

/-- **The labels of a port of an owner** are as many as its places. -/
theorem portLabels_length : ∀ q ∈ v.2, (portLabels p q).length = CutGraph.portLen p q :=
  fun q hq => CutGraph.length_portLabels hF (hF.wf.ports v hv q hq)

variable {r : Expr} (hr : v.1 = .inr r)

include hr

/-- **The labels of the ports of an owner** are as many as the places of the target of its recipe. -/
theorem length_portLabels_tgt : (v.2.flatMap (portLabels p)).length = (r.tgtPos p.1.1).length := by
  obtain ⟨hLT, -, ht⟩ := ownerLab_spec (listOne := listOne) (tsrc := tsrc) hF hv hr
  rw [← ht, Expr.lblTgt_eq p.1.1 listOne tsrc _ r hLT, List.length_map]

/-- **The ends of the target of an owner** are as many as the places of its ports. -/
theorem tgtEnds_length_eq : (Expr.tgtEnds p.1.1 r).length = (v.2.map (CutGraph.portLen p)).sum := by
  rw [Expr.tgtEnds, List.length_map, ← length_portLabels_tgt hF hv hr, List.length_flatMap]
  congr 1
  exact List.map_congr_left (portLabels_length hF hv)

end Owners

namespace StrandProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
  (listBitEncoding JoinProg.PieceB)) (listOneP : Program ℕ Bool NB BB) (argP : Program ℕ Bool NB BB)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)

/-- **The first place of the target on the strand of a letter of an owner** (Lemma 14.34), by the program. -/
theorem portIndexProgram_run (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) {p : MacroState} (hF : SegFacts listOne tsrc p) {v : MacroVertex}
    (hv : v ∈ p.1.2.2) {r : Expr} (hr : v.1 = .inr r) (hct : r.CircleTyped p.1.1 listOne tsrc) {x : ℕ × ℕ}
    (hx : x ∈ r.addresses.flatMap (Expr.posWord p.1.1)) :
    (portIndexProgram piecesP listOneP).run (p, x) = portIndex listOne tsrc p.1.1 r x := by
  have ha := addrRecipe_eq hF.nodup hv hr (mem_addresses_of_mem hx).1
  have hct' : (addrRecipe p x.1).CircleTyped p.1.1 listOne tsrc := by rw [ha]; exact hct
  have hx' : x ∈ Expr.positions p.1.1 (addrRecipe p x.1) := by rw [ha]; exact hx
  rw [portIndexProgram_run_find piecesP listOneP TP hP hL hct' hx', ha]
  exact Expr.portIndex_eq_blocks TP hct hx

/-- **The first letter of the strand of a letter of an owner** (Lemma 14.34), by the program. -/
theorem strandRepProgram_run (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) {p : MacroState} (hF : SegFacts listOne tsrc p) {v : MacroVertex}
    (hv : v ∈ p.1.2.2) {r : Expr} (hr : v.1 = .inr r) (hct : r.CircleTyped p.1.1 listOne tsrc) {x : ℕ × ℕ}
    (hx : x ∈ r.addresses.flatMap (Expr.posWord p.1.1)) :
    (strandRepProgram piecesP listOneP).run (p, x) = strandRep listOne tsrc p.1.1 r x := by
  have ha := addrRecipe_eq hF.nodup hv hr (mem_addresses_of_mem hx).1
  have hct' : (addrRecipe p x.1).CircleTyped p.1.1 listOne tsrc := by rw [ha]; exact hct
  have hx' : x ∈ Expr.positions p.1.1 (addrRecipe p x.1) := by rw [ha]; exact hx
  rw [strandRepProgram_run_find piecesP listOneP TP hP hL hct' hx', ha]
  exact Expr.strandRep_eq_blocks TP hct hx

/-- **The direction of a letter of an owner under the labelling of the owner** (Lemma 14.34), by the
program, the transports read off `argP`. -/
theorem ownerDirProgram_run (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l)
    (hA : ∀ l, argP.run l = true ↔ listOne l = true ∧ ∀ n m j, tsrc l n m j = if j = 0 then none else some (j - 1))
    {p : MacroState} (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Expr}
    (hr : v.1 = .inr r) (hct : r.CircleTyped p.1.1 listOne tsrc) {x : ℕ × ℕ}
    (hx : x ∈ r.addresses.flatMap (Expr.posWord p.1.1)) :
    (ownerDirProgram piecesP listOneP argP).run (p, x) = (Expr.labOf (ownerLab listOne tsrc p v) x).2.2 := by
  have hw := (mem_addresses_of_mem hx).1
  have ha := addrRecipe_eq hF.nodup hv hr hw
  have hav := addrVertex_eq hF.nodup hv hr hw
  have hct' : (addrRecipe p x.1).CircleTyped p.1.1 listOne tsrc := by rw [ha]; exact hct
  have hx' : x ∈ Expr.positions p.1.1 (addrRecipe p x.1) := by rw [ha]; exact hx
  rw [ownerDirProgram_run_search piecesP listOneP argP TP hP hL hct' hx'
      (by rw [ha, hav]; exact tgtEnds_length_eq hF hv hr)
      (fun k => ((portSegsZero p v).getD k (0, false, false, 0)).1) (fun y => (chainOccs p y.1).getD y.2 (0, false)),
    ha, hav, searchKey_eq TP hF hv hr hct (pd := pdOf p v)
      (fun k hk => pdOf_eq (portLabels_length hF hv) (by rw [length_portLabels_tgt hF hv hr]; exact hk))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun e e' _ _ => Expr.prefB_eq_decide (fun l => hA l) e e') hx]
  exact letterKey_dir p v r x

end StrandProg

end SymPlGH.Record.Direct
