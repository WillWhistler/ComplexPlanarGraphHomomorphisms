module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseBlocks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlots
public import SymPlGH.Paper.Section14RecordPlusRunsExprsAt

/-!
# The ports of a target carried by identity leaves (Lemma 14.40, the occurrences)

`PortsOut ws c W`: wherever the leaves of `c` are numbered from, its target reads the ports `W` one after the other,
each port `w` by the letters of one identity leaf on `w` itself. Identities on a list of ports have it
(`portsOut_idPorts`), a cap on the empty list, a juxtaposition on the juxtaposed lists (`PortsOut.tensor`), and a
composite whatever its first arm (`PortsOut.comp`); so a closing has it on the surviving ports.

A node of the expressions whose expansion ends in a closing, a juxtaposition of such nodes, a fixed scalar times one,
or a box without target (`ClosedOut`) has an expansion with `PortsOut` on the ports of its target items
(`ClosedOut.portsOut`). At a face whose content has it, every occurrence in a port of the target stands at an
occurrence of the diagram at the letters of the target (`slotOcc_of_portsOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Targets read by identity leaves -/

/-- **The target of `c` reads the ports `W` by identity leaves**: wherever its leaves are numbered from, its target
has the letters of `W`, and the letters of each port `w` of `W` are those of one identity leaf on `w`, in order. -/
def PortsOut (c : CExpr P.R.signature) (W : List (ℕ × Bool)) : Prop :=
  ∀ o, (tgtL (Cat.plusProgram ws) c o).length = Cat.pLen ws W ∧
    ∀ L w R, W = L ++ w :: R → ∃ a, (a, (CExpr.identity w : CExpr P.R.signature)) ∈ leavesFrom c o ∧
      ∀ j < Cat.plen ws w, (tgtL (Cat.plusProgram ws) c o)[Cat.pLen ws L + j]? = some (a, j)

variable {Cat ws}

theorem portsOut_idPorts (W : List (ℕ × Bool)) : PortsOut Cat ws (Cat.idPorts ws W) W := by
  intro o
  refine ⟨length_tgtL_idPorts'' Cat ws W o, fun L w R hW => ?_⟩
  have hne : W ≠ [] := by rw [hW]; simp
  have hi : L.length < W.length := by rw [hW]; simp
  have hw : W[L.length] = w := by simp [hW]
  have htake : W.take L.length = L := by rw [hW]; simp
  refine ⟨o + L.length, ?_, fun j hj => ?_⟩
  · rw [leavesFrom_idPorts Cat ws W hne o]
    have := mem_mapIdx_leaf W o L.length hi (fun p => (CExpr.identity p : CExpr P.R.signature))
    rwa [hw] at this
  · have := tgtL_idPorts_at Cat ws W o L.length j hi (by rw [hw]; exact hj)
    rwa [htake] at this

theorem portsOut_cap (y : ℕ × Bool) : PortsOut Cat ws (.cap y) [] := by
  intro o
  refine ⟨by simp [tgtL, runTgt, PlusCatalogue.pLen], fun L w R hW => absurd hW.symm (by simp)⟩

theorem PortsOut.comp (f : CExpr P.R.signature) {g : CExpr P.R.signature} {W : List (ℕ × Bool)}
    (hg : PortsOut Cat ws g W) : PortsOut Cat ws (.comp f g) W := by
  intro o
  obtain ⟨hl, h⟩ := hg (o + leafCount f)
  refine ⟨by rw [tgtL_comp]; exact hl, fun L w R hW => ?_⟩
  obtain ⟨a, ha, hj⟩ := h L w R hW
  exact ⟨a, by simp only [leavesFrom]; exact List.mem_append_right _ ha,
    fun j hj' => by rw [tgtL_comp]; exact hj j hj'⟩

theorem PortsOut.tensor {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)}
    (hf : PortsOut Cat ws f W₁) (hg : PortsOut Cat ws g W₂) : PortsOut Cat ws (.tensor f g) (W₁ ++ W₂) := by
  intro o
  obtain ⟨hlf, hf'⟩ := hf o
  obtain ⟨hlg, hg'⟩ := hg (o + leafCount f)
  refine ⟨by rw [tgtL_tensor, List.length_append, hlf, hlg, pLen_append], fun L w R hW => ?_⟩
  have right : ∀ c', L = W₁ ++ c' → W₂ = c' ++ w :: R → ∃ a,
      (a, (CExpr.identity w : CExpr P.R.signature)) ∈ leavesFrom (.tensor f g) o ∧
      ∀ j < Cat.plen ws w, (tgtL (Cat.plusProgram ws) (.tensor f g) o)[Cat.pLen ws L + j]? = some (a, j) := by
    intro c' hL hW₂
    obtain ⟨a, ha, hj⟩ := hg' c' w R hW₂
    refine ⟨a, by simp only [leavesFrom]; exact List.mem_append_right _ ha, fun j hj' => ?_⟩
    rw [tgtL_tensor, hL, pLen_append, Nat.add_assoc, List.getElem?_append_right (by rw [hlf]; omega), hlf,
      Nat.add_sub_cancel_left]
    exact hj j hj'
  rcases List.append_eq_append_iff.mp hW.symm with ⟨a', hW₁, hrest⟩ | ⟨c', hL, hW₂⟩
  · cases a' with
    | nil =>
      simp only [List.append_nil] at hW₁
      exact right [] (by rw [hW₁]; simp) (by simpa using hrest.symm)
    | cons b a'' =>
      simp only [List.cons_append, List.cons.injEq] at hrest
      obtain ⟨hbw, -⟩ := hrest
      subst hbw
      obtain ⟨a, ha, hj⟩ := hf' L w a'' hW₁
      refine ⟨a, by simp only [leavesFrom]; exact List.mem_append_left _ ha, fun j hj' => ?_⟩
      have hb : Cat.pLen ws L + j < (tgtL (Cat.plusProgram ws) f o).length := by
        have e : Cat.pLen ws (w :: a'') = Cat.plen ws w + Cat.pLen ws a'' := by simp [PlusCatalogue.pLen]
        rw [hlf, hW₁, pLen_append, e]
        omega
      rw [tgtL_tensor, List.getElem?_append_left hb]
      exact hj j hj'
  · exact right c' hL hW₂

/-- **A closing reads its surviving ports by identity leaves.** -/
theorem portsOut_close (x : CExpr P.R.signature) (A B : List (ℕ × Bool)) (y : ℕ × Bool) :
    PortsOut Cat ws (.comp x (.tensor (Cat.idPorts ws A) (.tensor (.cap y) (Cat.idPorts ws B)))) (A ++ B) := by
  have := (portsOut_idPorts (Cat := Cat) (ws := ws) A).tensor ((portsOut_cap (Cat := Cat) (ws := ws) y).tensor
    (portsOut_idPorts (Cat := Cat) (ws := ws) B))
  rw [List.nil_append] at this
  exact this.comp x

/-- **A box on the empty target** reads no port. -/
theorem portsOut_wrapOcc_nil (lg : ℕ → Letter → CExpr P.R.signature) (k : Fin P.R.signature.coupons) (u : Word) :
    PortsOut Cat ws (Cat.wrapOcc ws lg k u []) [] := by
  intro o
  refine ⟨?_, fun L w R hW => absurd hW.symm (by simp)⟩
  simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, tgtL, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr ws,
    PlusCatalogue.pLen]

/-! ## Nodes whose expansion ends in a closing -/

/-- **A node whose expansion ends in a closing**: a closing, a juxtaposition of two such nodes, a fixed scalar times
one, or a box without target. -/
inductive ClosedOut (es : List ENode) : ℕ → Prop
  | close {i a n p : ℕ} (h : es[i]? = some (.close a n p)) : ClosedOut es i
  | juxt {i a b : ℕ} (h : es[i]? = some (.juxt a b)) (ha : ClosedOut es a) (hb : ClosedOut es b) : ClosedOut es i
  | scalar {i c a : ℕ} (h : es[i]? = some (.scalar c a)) (ha : ClosedOut es a) : ClosedOut es i
  | box {i t : ℕ} {s : List ℕ} (h : es[i]? = some (.fixed t s [])) : ClosedOut es i

theorem ClosedOut.append {es : List ENode} {i : ℕ} (h : ClosedOut es i) (more : List ENode) :
    ClosedOut (es ++ more) i := by
  have key : ∀ {j : ℕ} {e : ENode}, es[j]? = some e → (es ++ more)[j]? = some e := fun hj =>
    by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1, hj]
  induction h with
  | close h => exact .close (key h)
  | juxt h _ _ iha ihb => exact .juxt (key h) iha ihb
  | scalar h _ iha => exact .scalar (key h) iha
  | box h => exact .box (key h)

theorem ClosedOut.ext {r r' : Record} (h : Extends r r') {i : ℕ} (hc : ClosedOut r.exprs i) :
    ClosedOut r'.exprs i := by
  obtain ⟨es, rfl⟩ := h
  rw [Record.pushExprs_exprs]
  exact hc.append es

theorem ite_lt_some {α : Type} {f : ℕ → Option α} {a i : ℕ} {x : α}
    (h : (if a < i then f a else none) = some x) : a < i ∧ f a = some x := by
  by_cases ha : a < i
  · rw [if_pos ha] at h; exact ⟨ha, h⟩
  · rw [if_neg ha] at h; cases h

variable (Cat K) in
/-- **The expansion of a node ending in a closing reads the ports of its target items by identity leaves.** -/
theorem ClosedOut.portsOut {r : Record} {i : ℕ} (h : ClosedOut r.exprs i) :
    ∀ c, EL Cat K (r.exprLegs K) r i = some c → ∀ s t, r.exprLegs K i = some (s, t) →
      PortsOut Cat r.program c (Cat.ports r.program t) := by
  induction h with
  | @close i a n p h =>
    intro c hc s t hl
    have hi := (List.getElem?_eq_some_iff.mp h).1
    have he : r.exprs[i] = .close a n p := by
      rw [List.getElem?_eq_some_iff] at h; exact h.2
    rw [EL_at (Cat := Cat) K _ r hi, he] at hc
    rw [exprLegs_at K r hi, he] at hl
    simp only [ENode.legs, Option.bind_eq_some_iff] at hl
    obtain ⟨la, hla, cc, hcc, dd, hdd, hl⟩ := hl
    obtain ⟨-, hla⟩ := ite_lt_some hla
    split_ifs at hl
    cases hl
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, hla, hcc, Option.some.injEq, exists_eq_left',
      Option.map_eq_some_iff, hdd] at hc
    obtain ⟨X, -, rfl⟩ := hc
    rw [show ∀ u v : List Item, Cat.ports r.program (u ++ v) = Cat.ports r.program u ++ Cat.ports r.program v from
      fun u v => by simp [PlusCatalogue.ports]]
    exact portsOut_close X _ _ _
  | @juxt i a b h _ _ iha ihb =>
    intro c hc s t hl
    have hi := (List.getElem?_eq_some_iff.mp h).1
    have he : r.exprs[i] = .juxt a b := by
      rw [List.getElem?_eq_some_iff] at h; exact h.2
    rw [EL_at (Cat := Cat) K _ r hi, he] at hc
    rw [exprLegs_at K r hi, he] at hl
    simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
    obtain ⟨la, hla, lb, hlb, hl⟩ := hl
    obtain ⟨-, hla⟩ := ite_lt_some hla
    obtain ⟨-, hlb⟩ := ite_lt_some hlb
    cases hl
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨X, hX, Y, hY, rfl⟩ := hc
    obtain ⟨-, hX⟩ := ite_lt_some hX
    obtain ⟨-, hY⟩ := ite_lt_some hY
    rw [show ∀ u v : List Item, Cat.ports r.program (u ++ v) = Cat.ports r.program u ++ Cat.ports r.program v from
      fun u v => by simp [PlusCatalogue.ports]]
    exact (iha X hX _ _ hla).tensor (ihb Y hY _ _ hlb)
  | @scalar i c₀ a h _ iha =>
    intro c hc s t hl
    have hi := (List.getElem?_eq_some_iff.mp h).1
    have he : r.exprs[i] = .scalar c₀ a := by
      rw [List.getElem?_eq_some_iff] at h; exact h.2
    rw [EL_at (Cat := Cat) K _ r hi, he] at hc
    rw [exprLegs_at K r hi, he] at hl
    simp only [ENode.legs] at hl
    simp only [PlusCatalogue.nodePlus] at hc
    obtain ⟨-, hc⟩ := ite_lt_some hc
    obtain ⟨-, hl⟩ := ite_lt_some hl
    exact iha c hc s t hl
  | @box i t₀ s₀ h =>
    intro c hc s t hl
    have hi := (List.getElem?_eq_some_iff.mp h).1
    have he : r.exprs[i] = .fixed t₀ s₀ [] := by
      rw [List.getElem?_eq_some_iff] at h; exact h.2
    rw [EL_at (Cat := Cat) K _ r hi, he] at hc
    rw [exprLegs_at K r hi, he] at hl
    simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hc
    obtain ⟨k, -, rfl⟩ := hc
    exact portsOut_wrapOcc_nil _ k _

/-! ## The occurrences at a face -/

variable {K : RecordKit}

/-- **The occurrences in the ports of the target of a content reading them by identity leaves** stand at the
occurrences of the diagram at the letters of the target. -/
theorem slotOcc_of_portsOut {r : Record} {f : ℕ} {W : List (ℕ × Bool)} (hf : f < r.faces.length)
    (hS : (Record.readingSlots Cat r f).length = Cat.pLen r.program W)
    (h : PortsOut Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r f)) W) :
    Record.SlotOcc Cat K r W (Record.readingSlots Cat r f)
      ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map
        (WPos.content f)) := by
  obtain ⟨hlen, hc⟩ := h 0
  refine ⟨hS, by rw [List.length_map, hlen, hS], fun q hq _ L w R hW kd hk => .inr ?_⟩
  obtain ⟨a, ha, hj⟩ := hc L w R hW
  refine ⟨f, ⟨a, 0, kd.1, kd.2⟩, ⟨hf, ⟨_, ha, rfl, (0, w), by simp [leafPorts], rfl, hk⟩⟩, fun p hp => ?_⟩
  rw [List.getElem?_map, hj _ (occPos_lt_plen hq hk hp)]
  simp only [Option.map_some, Record.wLetter, blockLetter, Option.some.injEq, WPos.content.injEq, true_and,
    Prod.mk.injEq, Nat.zero_add]
  rw [itemLen_eq_qLen hq]
  unfold occPos
  rfl

end SymPlGH.Paper.Section14Record
