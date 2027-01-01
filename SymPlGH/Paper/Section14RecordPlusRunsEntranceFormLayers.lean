module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFormSteps
public import SymPlGH.Paper.Section14RecordPlusRunsSimPrefix
public import SymPlGH.Paper.Section14RecordPlusRunsExprsAt

/-!
# The stored forms of the entrance: cups, fixed scalars and closings

`FormSimIs r f`: the map and the node of the form `f` of a record are expanded, the runs and the occurrences of the
map are simulated by those of the node, the source letters of the map are new and no target letter of either is new.
It holds for a box (`boxStep_formSim`) and a cup (`cupStep_formSim`), is kept by the extensions of the record
(`FormSimIs.ext`), by a fixed scalar (`scalarStep_formSim`) and by a closing whose node and map have the same target
items (`closeStep_formSim`): the closing puts the same layer after both; and by a juxtaposition of two forms
(`juxtStep_formSim`): the gathering map, all of new letters, before the juxtaposed maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open
open Classical

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (L : ℕ → Option (List Item × List Item))

/-- **The map of a form simulated by its node** (see the head of the file), for the occurrences of the nodes `GO`
(letters) and `GB` (blocks). -/
def FormSimIs (GO GB : ℕ → Prop) (r : Record) (f : BVForm) : Prop :=
  ∃ (A Bx : CExpr P.R.signature) (back : ℕ × ℕ → ℕ × ℕ) (NA NB : ℕ × ℕ → Prop) (bB bF : ℕ → OccBlock → OccBlock),
    EL Cat K L r f.map = some A ∧ EL Cat K L r f.node = some Bx ∧
    RunSim (Cat.plusProgram r.program) A Bx back NA NB ∧
    OccSim (Cat.plusProgram r.program) A Bx back NA NB (Cat.flatAddr r.program) GO GB bB bF ∧
    (∀ vb ∈ runSrc (Cat.plusProgram r.program) A 0, NA vb.1) ∧
    (∀ vb ∈ runTgt (Cat.plusProgram r.program) A 0, ¬ NA vb.1) ∧
    (∀ vb ∈ runTgt (Cat.plusProgram r.program) Bx 0, ¬ NB vb.1)

variable {Cat K L}

theorem EL_lt_of_some {r : Record} {i : ℕ} {c : CExpr P.R.signature} (h : EL Cat K L r i = some c) :
    i < r.exprs.length := by
  by_contra hi
  unfold EL at h
  rw [List.getD_eq_default _ _ (by rw [length_plusFrom']; simp; omega)] at h
  cases h

theorem FormSimIs.ext {GO GB : ℕ → Prop} {r r' : Record} (h : Extends r r') {f : BVForm}
    (hf : FormSimIs Cat K L GO GB r f) : FormSimIs Cat K L GO GB r' f := by
  obtain ⟨es, rfl⟩ := h
  obtain ⟨A, Bx, back, NA, NB, bB, bF, hA, hB, hR, hO, h1, h2, h3⟩ := hf
  refine ⟨A, Bx, back, NA, NB, bB, bF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [EL_push_lt r es (EL_lt_of_some hA), hA]
  · rw [EL_push_lt r es (EL_lt_of_some hB), hB]
  all_goals (rw [Record.pushExprs_program]; assumption)

theorem RunSim.tgt_length_eq {n : ℕ} {S : CouponSignature n} {W : WordProgram} {A B : CExpr S}
    {back : ℕ × ℕ → ℕ × ℕ} {NA NB : ℕ × ℕ → Prop} (h : RunSim W A B back NA NB)
    (hA : ∀ vb ∈ runTgt W A 0, ¬ NA vb.1) (hB : ∀ vb ∈ runTgt W B 0, ¬ NB vb.1) :
    (runTgt W A 0).length = (runTgt W B 0).length := by
  have e := congrArg List.length h.tgt
  rw [List.length_map, List.length_map, List.filter_eq_self.mpr (fun vb hvb => by simp [keepP, hA vb hvb]),
    List.filter_eq_self.mpr (fun vb hvb => by simp [keepP, hB vb hvb])] at e
  exact e

/-! ## Boxes and cups -/

section Steps

variable (banks : List ℕ) (base₀ : ℕ)

theorem boxStep_formSim (R Lo : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) {kA kB : Fin P.R.signature.coupons}
    (hkA : Cat.fixed tag (legWord r.program (bankNodes banks base₀ R Lo)) (legWord r.program g) = some kA)
    (hkB : Cat.fixed t (legWord r.program []) (legWord r.program g) = some kB) (GO GB : ℕ → Prop)
    (hG : ∀ q, (GO q ∨ GB q) → q < r.program.length ∧
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length) :
    FormSimIs Cat K L GO GB (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2 := by
  obtain ⟨A, Bx, back, NA, NB, bB, bF, hA, hB, hR, hO, h1, h2, h3⟩ :=
    boxStep_sim (K := K) (L := L) banks base₀ R Lo tag t g r hkA hkB GO GB hG
  have hp : (boxStep banks base₀ R Lo tag t g r).1.program = r.program := Record.pushExprs_program _ _
  exact ⟨A, Bx, back, NA, NB, bB, bF, hA, hB, by rw [hp]; exact hR, by rw [hp]; exact hO, by rw [hp]; exact h1,
    by rw [hp]; exact h2, by rw [hp]; exact h3⟩

theorem cupStep_formSim (p : ℕ) (r : Record) (GO GB : ℕ → Prop) :
    FormSimIs Cat K L GO GB (cupStep p r).1 (cupStep p r).2 := by
  have e1 : (cupStep p r).1 = r.pushExprs ([] ++ ENode.cup p :: [.cup p]) := rfl
  have e1' : (cupStep p r).1 = r.pushExprs ([.cup p] ++ ENode.cup p :: []) := rfl
  have hA : EL Cat K L (cupStep p r).1 (cupStep p r).2.map = some (.cup (Cat.flatAddr r.program p, false)) := by
    rw [show (cupStep p r).2.map = r.exprs.length + ([] : List ENode).length from rfl, e1, EL_push_mid, nodePlus_cup]
  have hB : EL Cat K L (cupStep p r).1 (cupStep p r).2.node = some (.cup (Cat.flatAddr r.program p, false)) := by
    rw [show (cupStep p r).2.node = r.exprs.length + [ENode.cup p].length from rfl, e1', EL_push_mid, nodePlus_cup]
  refine ⟨_, _, id, fun _ => False, fun _ => False, fun _ => id, fun _ => id, hA, hB, RunSim.refl _,
    OccSim.refl _ _ _ _, fun vb hvb => ?_, fun _ _ => id, fun _ _ => id⟩
  simp [runSrc] at hvb

end Steps

/-! ## Fixed scalars and closings -/

section Layers

theorem scalarStep_formSim (c : ℕ) {GO GB : ℕ → Prop} {rf : Record × BVForm}
    (h : FormSimIs Cat K L GO GB rf.1 rf.2) : FormSimIs Cat K L GO GB (scalarStep c rf).1 (scalarStep c rf).2 := by
  obtain ⟨A, Bx, back, NA, NB, bB, bF, hA, hB, hR, hO, h1, h2, h3⟩ := h
  have e1 : (scalarStep c rf).1 = rf.1.pushExprs ([] ++ ENode.scalar c rf.2.map :: [.scalar c rf.2.node]) := rfl
  have e1' : (scalarStep c rf).1 = rf.1.pushExprs ([.scalar c rf.2.map] ++ ENode.scalar c rf.2.node :: []) := rfl
  have hp : (scalarStep c rf).1.program = rf.1.program := Record.pushExprs_program _ _
  refine ⟨A, Bx, back, NA, NB, bB, bF, ?_, ?_, by rw [hp]; exact hR, by rw [hp]; exact hO, by rw [hp]; exact h1,
    by rw [hp]; exact h2, by rw [hp]; exact h3⟩
  · rw [show (scalarStep c rf).2.map = rf.1.exprs.length + ([] : List ENode).length from rfl, e1, EL_push_mid,
      nodePlus_scalar, EL_push_lt _ _ (EL_lt_of_some hA), hA]
  · rw [show (scalarStep c rf).2.node = rf.1.exprs.length + [ENode.scalar c rf.2.map].length from rfl, e1',
      EL_push_mid, nodePlus_scalar, EL_push_lt _ _ (EL_lt_of_some hB), hB]

/-- **A closing keeps the simulation** when the node and the map have the same target items and the closed letters
are the string of the node `p` and its dual. -/
theorem closeStep_formSim (i p : ℕ) {GO GB : ℕ → Prop} {rf : Record × BVForm} {Sm T : List Item}
    {c d : List Item × List Item}
    (h : FormSimIs Cat K L GO GB rf.1 rf.2) (hLm : L rf.2.map = some (Sm, T)) (hLn : L rf.2.node = some ([], T))
    (hc : splitItems rf.1.program i T = some c) (hd : splitItems rf.1.program (2 * (rf.1.program.word p).length) c.2 = some d)
    (hpos : ∀ q, GB q → 0 < ((Cat.plusProgram rf.1.program).word (Cat.flatAddr rf.1.program q)).length)
    (hlen : ∀ Bx, EL Cat K L rf.1 rf.2.node = some Bx →
      (runTgt (Cat.plusProgram rf.1.program) Bx 0).length = (runSrc (Cat.plusProgram rf.1.program)
        (CExpr.tensor (Cat.idPorts rf.1.program (Cat.ports rf.1.program c.1))
          (.tensor (.cap (Cat.flatAddr rf.1.program p, true)) (Cat.idPorts rf.1.program (Cat.ports rf.1.program d.2))))
        0).length) :
    FormSimIs Cat K L GO GB (closeStep i p rf).1 (closeStep i p rf).2 := by
  obtain ⟨A, Bx, back, NA, NB, bB, bF, hA, hB, hR, hO, h1, h2, h3⟩ := h
  set ws := rf.1.program
  set Q : CExpr P.R.signature := .tensor (Cat.idPorts ws (Cat.ports ws c.1))
    (.tensor (.cap (Cat.flatAddr ws p, true)) (Cat.idPorts ws (Cat.ports ws d.2)))
  have hlB := hlen Bx hB
  have hlA : (runTgt (Cat.plusProgram ws) A 0).length = (runSrc (Cat.plusProgram ws) Q 0).length := by
    rw [hR.tgt_length_eq h2 h3]; exact hlB
  have e1 : (closeStep i p rf).1 = rf.1.pushExprs ([] ++ ENode.close rf.2.map i p :: [.close rf.2.node i p]) := rfl
  have e1' : (closeStep i p rf).1 = rf.1.pushExprs ([.close rf.2.map i p] ++ ENode.close rf.2.node i p :: []) := rfl
  have hp : (closeStep i p rf).1.program = ws := Record.pushExprs_program _ _
  have hA' : EL Cat K L (closeStep i p rf).1 (closeStep i p rf).2.map = some (.comp A Q) := by
    rw [show (closeStep i p rf).2.map = rf.1.exprs.length + ([] : List ENode).length from rfl, e1, EL_push_mid]
    have := nodePlus_close (Cat := Cat) (ws := ws) (K := K) (legs := L)
      (env := EL Cat K L (rf.1.pushExprs [])) (rf.1.exprs.length + ([] : List ENode).length) rf.2.map i p
      (by rw [EL_push_lt _ _ (EL_lt_of_some hA)]; exact hA) hLm hc hd
    exact this
  have hB' : EL Cat K L (closeStep i p rf).1 (closeStep i p rf).2.node = some (.comp Bx Q) := by
    rw [show (closeStep i p rf).2.node = rf.1.exprs.length + [ENode.close rf.2.map i p].length from rfl, e1',
      EL_push_mid]
    have := nodePlus_close (Cat := Cat) (ws := ws) (K := K) (legs := L)
      (env := EL Cat K L (rf.1.pushExprs [ENode.close rf.2.map i p]))
      (rf.1.exprs.length + [ENode.close rf.2.map i p].length) rf.2.node i p
      (by rw [EL_push_lt _ _ (EL_lt_of_some hB)]; exact hB) hLn hc hd
    exact this
  refine ⟨_, _, _, _, _, _, _, hA', hB', by rw [hp]; exact hR.compSame Q h2 h3 hlA hlB,
    by rw [hp]; exact hO.compSame Q hpos h2 h3 hlA hlB, ?_, ?_, ?_⟩
  · rw [hp]
    intro vb hvb
    simp only [runSrc] at hvb
    have := h1 vb hvb
    have hlt : vb.1.1 < leafCount A := by
      have := (letterAt_range (runSrc_letter (ws := Cat.plusProgram ws) A 0 vb hvb)).2
      omega
    simp only [newC, hlt, if_true]
    exact this
  · rw [hp]
    intro vb hvb
    simp only [runTgt] at hvb
    rw [runTgt_offset] at hvb
    obtain ⟨vb', -, rfl⟩ := List.mem_map.mp hvb
    simp [newC, shiftLB, shiftL]
  · rw [hp]
    intro vb hvb
    simp only [runTgt] at hvb
    rw [runTgt_offset] at hvb
    obtain ⟨vb', -, rfl⟩ := List.mem_map.mp hvb
    simp [newC, shiftLB, shiftL]

end Layers

/-! ## Juxtapositions -/

section Parts

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

theorem mem_runTgt_tensor0 {f g : CExpr S} {vb : (ℕ × ℕ) × Bool} (h : vb ∈ runTgt W (.tensor f g) 0) :
    vb ∈ runTgt W f 0 ∨ ∃ vb' ∈ runTgt W g 0, vb = shiftLB (leafCount f) vb' := by
  simp only [runTgt, List.mem_append] at h
  rcases h with h | h
  · exact .inl h
  · rw [runTgt_offset] at h
    obtain ⟨vb', h', rfl⟩ := List.mem_map.mp h
    exact .inr ⟨vb', h', by simp⟩

theorem mem_runSrc_tensor0 {f g : CExpr S} {vb : (ℕ × ℕ) × Bool} (h : vb ∈ runSrc W (.tensor f g) 0) :
    vb ∈ runSrc W f 0 ∨ ∃ vb' ∈ runSrc W g 0, vb = shiftLB (leafCount f) vb' := by
  simp only [runSrc, List.mem_append] at h
  rcases h with h | h
  · exact .inl h
  · rw [runSrc_offset] at h
    obtain ⟨vb', h', rfl⟩ := List.mem_map.mp h
    exact .inr ⟨vb', h', by simp⟩

theorem tgt_not_new_tensor {f g : CExpr S} {N₁ N₂ : ℕ × ℕ → Prop} (h₁ : ∀ vb ∈ runTgt W f 0, ¬ N₁ vb.1)
    (h₂ : ∀ vb ∈ runTgt W g 0, ¬ N₂ vb.1) : ∀ vb ∈ runTgt W (.tensor f g) 0, ¬ newC (leafCount f) N₁ N₂ vb.1 := by
  intro vb hvb
  rcases mem_runTgt_tensor0 hvb with h | ⟨vb', h, rfl⟩
  · have := (letterAt_range (runTgt_letter (ws := W) f 0 vb h)).2
    rw [newC_lt (by omega)]; exact h₁ vb h
  · rw [show (shiftLB (leafCount f) vb').1 = shiftL (leafCount f) vb'.1 from rfl, newC_shift]; exact h₂ vb' h

theorem src_new_tensor {f g : CExpr S} {N₁ N₂ : ℕ × ℕ → Prop} (h₁ : ∀ vb ∈ runSrc W f 0, N₁ vb.1)
    (h₂ : ∀ vb ∈ runSrc W g 0, N₂ vb.1) : ∀ vb ∈ runSrc W (.tensor f g) 0, newC (leafCount f) N₁ N₂ vb.1 := by
  intro vb hvb
  rcases mem_runSrc_tensor0 hvb with h | ⟨vb', h, rfl⟩
  · have := (letterAt_range (runSrc_letter (ws := W) f 0 vb h)).2
    rw [newC_lt (by omega)]; exact h₁ vb h
  · rw [show (shiftLB (leafCount f) vb').1 = shiftL (leafCount f) vb'.1 from rfl, newC_shift]; exact h₂ vb' h

end Parts

section Juxt

variable (banks : List ℕ) (base₀ : ℕ) {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **A juxtaposition keeps the simulation**: the map of the juxtaposed form is the gathering map, all of whose
letters are new, before the juxtaposition of the two maps; its node is the juxtaposition of the two nodes. -/
theorem juxtStep_formSim (f₁ : BVForm) {GO GB : ℕ → Prop} {rf : Record × BVForm}
    (h₁ : FormSimIs Cat K L GO GB rf.1 f₁) (h₂ : FormSimIs Cat K L GO GB rf.1 rf.2)
    (hG : ∀ q, (GO q ∨ GB q) → q < rf.1.program.length ∧
      0 < ((Cat.plusProgram rf.1.program).word (Cat.flatAddr rf.1.program q)).length)
    {k : Fin P.R.signature.coupons}
    (hk : Cat.fixed (ops.gatherTag f₁.right f₁.left rf.2.right rf.2.left)
      (legWord rf.1.program (bankNodes banks base₀ (ops.gatherR f₁.right f₁.left rf.2.right rf.2.left)
        (ops.gatherL f₁.right f₁.left rf.2.right rf.2.left)))
      (legWord rf.1.program (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ rf.2.right rf.2.left)) =
        some k) :
    FormSimIs Cat K L GO GB (juxtStep banks base₀ ops f₁ rf).1 (juxtStep banks base₀ ops f₁ rf).2 := by
  obtain ⟨A₁, B₁, b₁, NA₁, NB₁, bB₁, bF₁, hA₁, hB₁, hR₁, hO₁, s₁, t₁, u₁⟩ := h₁
  obtain ⟨A₂, B₂, b₂, NA₂, NB₂, bB₂, bF₂, hA₂, hB₂, hR₂, hO₂, s₂, t₂, u₂⟩ := h₂
  obtain ⟨e1, e2⟩ := juxtStep_eq banks base₀ ops f₁ rf
  set R := (juxtStep banks base₀ ops f₁ rf).1
  set ws := rf.1.program
  set n := rf.1.exprs.length
  have hp : R.program = ws := by rw [e1, Record.pushExprs_program]
  have hm : (juxtStep banks base₀ ops f₁ rf).2.map = n + 3 := by
    simp [juxtStep, Record.pushExpr, n]
  have hn : (juxtStep banks base₀ ops f₁ rf).2.node = n + 4 := by rw [e2]; simp [juxtPre, n]
  have hex : R.exprs = rf.1.exprs ++ (juxtPre banks base₀ ops f₁ rf ++ [ENode.juxt f₁.node rf.2.node]) := by
    rw [e1, Record.pushExprs_exprs]
  have hlen : R.exprs.length = n + 5 := by rw [hex]; simp [juxtPre, n]
  have at_ : ∀ j (hj : j < 5), R.exprs[n + j]'(by omega) =
      (juxtPre banks base₀ ops f₁ rf ++ [ENode.juxt f₁.node rf.2.node])[j]'(by simp [juxtPre]; omega) := by
    intro j hj
    simp only [hex]
    rw [List.getElem_append_right (by omega)]
    simp [n]
  have old : ∀ {i : ℕ}, i < n → EL Cat K L R i = EL Cat K L rf.1 i := fun hi => by
    rw [e1]; exact EL_push_lt _ _ hi
  have look : ∀ {i j : ℕ} {c : CExpr P.R.signature}, i < n → EL Cat K L rf.1 i = some c → i < j →
      (if i < j then EL Cat K L R i else none) = some c := fun hi hc hij => by rw [if_pos hij, old hi, hc]
  set u := Cat.flatW (legWord ws (bankNodes banks base₀ (ops.gatherR f₁.right f₁.left rf.2.right rf.2.left)
    (ops.gatherL f₁.right f₁.left rf.2.right rf.2.left)))
  set v := Cat.flatW (legWord ws (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ rf.2.right rf.2.left))
  set G : CExpr P.R.signature := Cat.wrapOcc ws (Cat.legTag ws n 0) k u v
  have lA₁ := EL_lt_of_some hA₁
  have lA₂ := EL_lt_of_some hA₂
  have lB₁ := EL_lt_of_some hB₁
  have lB₂ := EL_lt_of_some hB₂
  have g0 : EL Cat K L R n = some G := by
    rw [EL_at (Cat := Cat) K L R (by omega), show R.exprs[n] = R.exprs[n + 0] from rfl, at_ 0 (by omega), hp]
    simp only [juxtPre, List.cons_append, List.getElem_cons_zero, PlusCatalogue.nodePlus, PlusCatalogue.occSelAt,
      PlusCatalogue.occAt]
    rw [show Cat.fixed (ops.gatherTag f₁.right f₁.left rf.2.right rf.2.left)
      (legWord ws (bankNodes banks base₀ (ops.gatherR f₁.right f₁.left rf.2.right rf.2.left)
        (ops.gatherL f₁.right f₁.left rf.2.right rf.2.left)))
      (legWord ws (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ rf.2.right rf.2.left)) =
        some k from hk, Option.map_some]
  have g1 : EL Cat K L R (n + 1) = some (.tensor A₁ A₂) := by
    rw [EL_at (Cat := Cat) K L R (by omega), at_ 1 (by omega)]
    simp only [juxtPre, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, PlusCatalogue.nodePlus]
    rw [look (j := n + 1) lA₁ hA₁ (by omega), look (j := n + 1) lA₂ hA₂ (by omega)]
    rfl
  have g2 : EL Cat K L R (n + 2) = some (.comp G (.tensor A₁ A₂)) := by
    rw [EL_at (Cat := Cat) K L R (by omega), at_ 2 (by omega)]
    simp only [juxtPre, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, PlusCatalogue.nodePlus]
    rw [if_pos (show n < n + 2 by omega), if_pos (show n + 1 < n + 2 by omega), g0, g1]
    rfl
  have g3 : EL Cat K L R (n + 3) = some (.comp G (.tensor A₁ A₂)) := by
    rw [EL_at (Cat := Cat) K L R (by omega), at_ 3 (by omega)]
    simp only [juxtPre, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, PlusCatalogue.nodePlus]
    rw [if_pos (show n + 1 + 1 < n + 3 by omega), show n + 1 + 1 = n + 2 by omega, g2]
  have g4 : EL Cat K L R (n + 4) = some (.tensor B₁ B₂) := by
    rw [EL_at (Cat := Cat) K L R (by omega), at_ 4 (by omega)]
    simp only [juxtPre, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, List.singleton_append,
      List.nil_append, PlusCatalogue.nodePlus]
    rw [look (j := n + 4) lB₁ hB₁ (by omega), look (j := n + 4) lB₂ hB₂ (by omega)]
    rfl
  set W := Cat.plusProgram ws
  have hpos : ∀ q, GB q → 0 < (W.word (Cat.flatAddr ws q)).length := fun q hq => (hG q (.inr hq)).2
  have hRX := hR₁.tensor hR₂
  have hOX := hO₁.tensor hO₂ hpos hR₁.tgtN_length hR₁.srcN_length
  have hsX := src_new_tensor (W := W) s₁ s₂
  have hGo : ∀ q, (GO q ∨ GB q) → ∀ β, ¬ OccAt W G (Cat.flatAddr ws q) β := fun q hq β => by
    obtain ⟨hq1, hq2⟩ := hG q hq
    exact not_occAt_wrapOcc ws n k u v (PlusCatalogue.flatW_listed _) (PlusCatalogue.flatW_listed _)
      (Cat.flatAddr_lt ws q hq1) hq2 β
  refine ⟨_, _, _, _, _, _, _, by rw [hm]; exact g3, by rw [hn]; exact g4, by rw [hp]; exact hRX.prefixNew G hsX,
    by rw [hp]; exact hOX.prefixNew G hRX hsX hGo, ?_, ?_, by rw [hp]; exact tgt_not_new_tensor u₁ u₂⟩
  · rw [hp]
    intro vb hvb
    simp only [runSrc] at hvb
    have := (letterAt_range (runSrc_letter (ws := W) G 0 vb hvb)).2
    rw [newC_lt (by omega)]
    trivial
  · rw [hp]
    intro vb hvb
    change vb ∈ runTgt (Cat.plusProgram ws) (.tensor A₁ A₂) (0 + leafCount G) at hvb
    rw [runTgt_offset] at hvb
    obtain ⟨vb', h', rfl⟩ := List.mem_map.mp hvb
    rw [show (shiftLB (0 + leafCount G) vb').1 = shiftL (leafCount G) vb'.1 by simp [shiftLB], newC_shift]
    exact tgt_not_new_tensor t₁ t₂ vb' h'

end Juxt

end SymPlGH.Paper.Section14Record
